#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
dsPIC_HexCopy.py - Copia aree di memoria da un file Intel HEX a un altro (o dentro lo stesso).

Uso:
    python dsPIC_HexCopy.py SORGENTE.hex DESTINAZIONE.hex --copy 0x4000-0x7FFE:0xC000
    python dsPIC_HexCopy.py SORGENTE.hex DESTINAZIONE.hex --copy 0x4000+0x4000:0xC000 -o out.hex
    python dsPIC_HexCopy.py FW.hex --copy 0x0000-0x07FE:0x20000            # dentro lo stesso file
    python dsPIC_HexCopy.py SORGENTE.hex DESTINAZIONE.hex --ops operazioni.json

Ogni --copy (ripetibile) ha la forma INIZIO-FINE:DESTINAZIONE oppure INIZIO+LUNGHEZZA:DESTINAZIONE.
FINE è l'ultimo indirizzo copiato (incluso). Numeri in esadecimale (0x...) o decimale.

Unità (--units):
    pc    (default) indirizzi PC del dsPIC, come nel .map e nel .gld. Un'istruzione occupa
          2 unità PC e 4 byte nel .hex (3 reali più il phantom byte): l'indirizzo nel file è
          il doppio. INIZIO, FINE e DESTINAZIONE devono essere pari; FINE è l'indirizzo
          dell'ultima parola, LUNGHEZZA è in unità PC (0x800 = una pagina di erase).
    byte  indirizzi del file .hex così come sono, per micro con memoria a byte.

Zone vuote: se nell'intervallo sorgente ci sono indirizzi senza dati, per default la
destinazione diventa una copia esatta e i dati che c'erano lì vengono tolti (--gaps clear);
con --gaps keep restano quelli della destinazione.

Ogni operazione legge dal file sorgente originale e scrive sul risultato delle operazioni
precedenti. Il file di uscita contiene solo record dati (16 byte, allineati), record 04 e,
se c'erano nella destinazione, i record 03/05 di indirizzo di partenza.

File di operazioni (--ops), lo stesso che salva l'interfaccia dsPIC_HexCopy.html:
    {"units": "pc",
     "operations": [
        {"src_start": "0x4000", "src_end": "0x7FFE", "dst_start": "0xC000", "gaps": "clear"},
        {"src_start": "0x0000", "length": "0x800",   "dst_start": "0x20000"}
     ]}

Solo libreria standard, nessuna dipendenza. Python 3.7+.
"""
import argparse
import json
import os
import re
import sys

VERSION = "1.0"
LANGS = ("it", "en", "de")
LANG = "it"
CHUNK = 0x1000          # dimensione dei blocchi della memoria sparsa (byte del file)
REC = 16                # byte di dati per record in uscita
PAGE_PC = 0x800         # pagina di erase dsPIC33: 1024 istruzioni = 0x800 unità PC

MSG = {
    "e_line": ("{path}: riga {ln} non valida", "{path}: invalid line {ln}", "{path}: ungültige Zeile {ln}"),
    "e_csum": ("{path}: checksum errato alla riga {ln}", "{path}: wrong checksum on line {ln}", "{path}: falsche Prüfsumme in Zeile {ln}"),
    "e_spec": ("Operazione '{spec}' non valida: usa INIZIO-FINE:DESTINAZIONE oppure INIZIO+LUNGHEZZA:DESTINAZIONE",
               "Invalid operation '{spec}': use START-END:DEST or START+LENGTH:DEST",
               "Ungültige Operation '{spec}': START-ENDE:ZIEL oder START+LÄNGE:ZIEL verwenden"),
    "e_num": ("Numero non valido: '{v}'", "Invalid number: '{v}'", "Ungültige Zahl: '{v}'"),
    "e_odd": ("Operazione {n}: in unità PC gli indirizzi e la lunghezza devono essere pari ({what} = {v})",
              "Operation {n}: in PC units addresses and length must be even ({what} = {v})",
              "Operation {n}: in PC-Einheiten müssen Adressen und Länge gerade sein ({what} = {v})"),
    "e_range": ("Operazione {n}: la fine viene prima dell'inizio", "Operation {n}: the end comes before the start",
                "Operation {n}: das Ende liegt vor dem Anfang"),
    "e_ops": ("File di operazioni {path}: {err}", "Operations file {path}: {err}", "Operationsdatei {path}: {err}"),
    "e_none": ("Nessuna operazione: usa --copy oppure --ops", "No operation: use --copy or --ops", "Keine Operation: --copy oder --ops verwenden"),
    "e_overwrite": ("Il file di uscita {path} è anche un file di ingresso: aggiungi --force per sovrascriverlo",
                    "The output file {path} is also an input file: add --force to overwrite it",
                    "Die Ausgabedatei {path} ist auch eine Eingabedatei: --force zum Überschreiben angeben"),
    "src": ("Sorgente", "Source", "Quelle"),
    "dst": ("Destinazione", "Destination", "Ziel"),
    "same": ("(stesso file della sorgente)", "(same file as the source)", "(dieselbe Datei wie die Quelle)"),
    "units_pc": ("unità PC dsPIC (indirizzo nel .hex = 2 x PC, 4 byte per istruzione)",
                 "dsPIC PC units (address in the .hex = 2 x PC, 4 bytes per instruction)",
                 "dsPIC-PC-Einheiten (Adresse im .hex = 2 x PC, 4 Byte pro Befehl)"),
    "units_byte": ("byte del file .hex", "bytes of the .hex file", "Bytes der .hex-Datei"),
    "op": ("Operazione {n}: {src} -> {dst}", "Operation {n}: {src} -> {dst}", "Operation {n}: {src} -> {dst}"),
    "op_size": ("  {words} parole ({pc} unità PC, {real} byte di flash reali, {hexb} byte nel .hex)",
                "  {words} words ({pc} PC units, {real} real flash bytes, {hexb} bytes in the .hex)",
                "  {words} Worte ({pc} PC-Einheiten, {real} echte Flash-Byte, {hexb} Byte im .hex)"),
    "op_size_b": ("  {hexb} byte", "  {hexb} bytes", "  {hexb} Byte"),
    "op_src": ("  sorgente: {data} {unit} con dati, {empty} vuote", "  source: {data} {unit} with data, {empty} empty",
               "  Quelle: {data} {unit} mit Daten, {empty} leer"),
    "op_dst": ("  destinazione prima: {data} {unit} con dati; dopo: {changed} {unit} cambiate, di cui {cleared} svuotate",
               "  destination before: {data} {unit} with data; after: {changed} {unit} changed, {cleared} of them cleared",
               "  Ziel vorher: {data} {unit} mit Daten; nachher: {changed} {unit} geändert, davon {cleared} geleert"),
    "u_words": ("parole", "words", "Worte"),
    "u_bytes": ("byte", "bytes", "Byte"),
    "gaps_clear": ("zone vuote: la destinazione diventa una copia esatta", "empty areas: the destination becomes an exact copy",
                   "leere Bereiche: das Ziel wird eine exakte Kopie"),
    "gaps_keep": ("zone vuote: resta il contenuto della destinazione", "empty areas: the destination keeps its content",
                  "leere Bereiche: das Ziel behält seinen Inhalt"),
    "w_empty_src": ("  ! l'intervallo sorgente non contiene dati", "  ! the source range holds no data",
                    "  ! der Quellbereich enthält keine Daten"),
    "w_page": ("  ! la destinazione non è allineata alle pagine di erase da 0x800: chi programma per pagine cancella anche il resto della pagina",
               "  ! the destination is not aligned to the 0x800 erase pages: page-wise programming also erases the rest of the page",
               "  ! das Ziel ist nicht an den 0x800-Löschseiten ausgerichtet: seitenweises Programmieren löscht auch den Rest der Seite"),
    "w_align4": ("  ! in byte l'intervallo non è multiplo di 4: su dsPIC spezzerebbe un'istruzione",
                 "  ! in bytes the range is not a multiple of 4: on a dsPIC it would split an instruction",
                 "  ! in Byte ist der Bereich kein Vielfaches von 4: auf einem dsPIC würde ein Befehl geteilt"),
    "w_overlap": ("  ! sorgente e destinazione si sovrappongono nello stesso file: si legge sempre dal file originale",
                  "  ! source and destination overlap in the same file: data is always read from the original file",
                  "  ! Quelle und Ziel überlappen in derselben Datei: gelesen wird immer aus der Originaldatei"),
    "written": ("Scritto {path}", "Written {path}", "Geschrieben: {path}"),
    "dry": ("Prova a secco: nessun file scritto.", "Dry run: no file written.", "Probelauf: keine Datei geschrieben."),
}


def tr(key, **kw):
    return MSG[key][LANGS.index(LANG)].format(**kw)


def die(key, **kw):
    sys.stderr.write(tr(key, **kw) + "\n")
    sys.exit(2)


def num(v):
    if isinstance(v, int):
        return v
    try:
        return int(str(v).strip(), 0)
    except ValueError:
        die("e_num", v=v)


# ----------------------------------------------------------------------------
# Memoria sparsa a blocchi: indirizzo del file .hex -> byte
# ----------------------------------------------------------------------------
class Image(object):
    def __init__(self):
        self.chunks = {}            # indice blocco -> [dati, maschera di presenza]
        self.extra = []             # record 03/05 da conservare
        self.newline = "\r\n"
        self.lower = False          # MPLAB scrive i record in minuscolo: si mantiene lo stile

    def get(self, a):
        c = self.chunks.get(a // CHUNK)
        if c is None or not c[1][a % CHUNK]:
            return None
        return c[0][a % CHUNK]

    def set(self, a, v):
        c = self.chunks.get(a // CHUNK)
        if c is None:
            c = self.chunks[a // CHUNK] = [bytearray(b"\xff" * CHUNK), bytearray(CHUNK)]
        c[0][a % CHUNK] = v
        c[1][a % CHUNK] = 1

    def clear(self, a):
        c = self.chunks.get(a // CHUNK)
        if c is not None:
            c[1][a % CHUNK] = 0
            c[0][a % CHUNK] = 0xFF

    def copy(self):
        o = Image()
        o.chunks = {k: [bytearray(d), bytearray(m)] for k, (d, m) in self.chunks.items()}
        o.extra = list(self.extra)
        o.newline = self.newline
        o.lower = self.lower
        return o

    def present(self):
        for k in sorted(self.chunks):
            d, m = self.chunks[k]
            base = k * CHUNK
            for i in range(CHUNK):
                if m[i]:
                    yield base + i, d[i]


def read_hex(path):
    img = Image()
    base = 0
    with open(path, "rb") as f:
        raw = f.read()
    text = raw.decode("latin-1")
    img.newline = "\r\n" if "\r\n" in text else "\n"
    img.lower = len(re.findall(r"[a-f]", text[:4000])) > len(re.findall(r"[A-F]", text[:4000]))
    for ln, line in enumerate(text.splitlines(), 1):
        line = line.strip()
        if not line:
            continue
        if not line.startswith(":"):
            die("e_line", path=path, ln=ln)
        try:
            rec = bytes.fromhex(line[1:])
        except ValueError:
            die("e_line", path=path, ln=ln)
        if len(rec) < 5 or len(rec) != rec[0] + 5:
            die("e_line", path=path, ln=ln)
        if sum(rec) & 0xFF:
            die("e_csum", path=path, ln=ln)
        n, off, typ, data = rec[0], (rec[1] << 8) | rec[2], rec[3], rec[4:4 + rec[0]]
        if typ == 0:
            a = base + off
            for i, b in enumerate(data):
                img.set(a + i, b)
        elif typ == 1:
            break
        elif typ == 2:
            base = int.from_bytes(data, "big") << 4
        elif typ == 4:
            base = int.from_bytes(data, "big") << 16
        elif typ in (3, 5):
            img.extra.append(line.upper())
    return img


def _record(addr16, typ, data):
    body = bytes([len(data), (addr16 >> 8) & 0xFF, addr16 & 0xFF, typ]) + bytes(data)
    return ":" + body.hex().upper() + "%02X" % ((-sum(body)) & 0xFF)


def hex_text(img):
    """Intel HEX canonico: record da 16 byte allineati a 16, record 04 a ogni cambio di 64 KB."""
    lines = []
    ela = None
    cur_addr, cur = None, bytearray()

    def flush():
        nonlocal ela
        if not cur:
            return
        hi = cur_addr >> 16
        if hi != ela:
            lines.append(_record(0, 4, [(hi >> 8) & 0xFF, hi & 0xFF]))
            ela = hi
        lines.append(_record(cur_addr & 0xFFFF, 0, cur))

    for a, v in img.present():
        if cur and (a != cur_addr + len(cur) or a % REC == 0):
            flush()
            cur = bytearray()
        if not cur:
            cur_addr = a
        cur.append(v)
    flush()
    lines.extend(img.extra)
    lines.append(":00000001FF")
    out = img.newline.join(lines) + img.newline
    return out.lower() if img.lower else out


# ----------------------------------------------------------------------------
# Operazioni
# ----------------------------------------------------------------------------
def ff_like(word):
    """Parola dsPIC (4 byte, little endian) che equivale a flash cancellata."""
    return word[0] == 0xFF and word[1] == 0xFF and word[2] == 0xFF


class Op(object):
    def __init__(self, n, units, src_start, dst_start, src_end=None, length=None, gaps="clear"):
        self.n, self.units, self.gaps = n, units, gaps
        s, t = num(src_start), num(dst_start)
        if length is not None:
            ln = num(length)
        else:
            e = num(src_end)
            if e < s:
                die("e_range", n=n)
            ln = e - s + (2 if units == "pc" else 1)
        if ln <= 0:
            die("e_range", n=n)
        if units == "pc":
            for what, v in (("start", s), ("dest", t), ("len", ln)):
                if v % 2:
                    die("e_odd", n=n, what=what, v="0x%X" % v)
            self.bs, self.bt, self.blen = 2 * s, 2 * t, 2 * ln
        else:
            self.bs, self.bt, self.blen = s, t, ln
        self.s, self.t, self.len = s, t, ln

    def label(self):
        last = self.s + self.len - (2 if self.units == "pc" else 1)
        dlast = self.t + self.len - (2 if self.units == "pc" else 1)
        return "0x%06X-0x%06X" % (self.s, last), "0x%06X-0x%06X" % (self.t, dlast)


def parse_spec(spec, n, units, gaps):
    m = re.match(r"^\s*(\w+)\s*([-+])\s*(\w+)\s*:\s*(\w+)\s*$", spec)
    if not m:
        die("e_spec", spec=spec)
    if m.group(2) == "-":
        return Op(n, units, m.group(1), m.group(4), src_end=m.group(3), gaps=gaps)
    return Op(n, units, m.group(1), m.group(4), length=m.group(3), gaps=gaps)


def load_ops(path, start_n):
    try:
        with open(path, encoding="utf-8") as f:
            data = json.load(f)
    except (OSError, ValueError) as e:
        die("e_ops", path=path, err=str(e))
    units = data.get("units", "pc") if isinstance(data, dict) else "pc"
    ops = data.get("operations") if isinstance(data, dict) else None
    if units not in ("pc", "byte") or not isinstance(ops, list):
        die("e_ops", path=path, err='{"units": "pc"|"byte", "operations": [...]}')
    out = []
    for i, o in enumerate(ops):
        if not isinstance(o, dict) or "src_start" not in o or "dst_start" not in o or ("src_end" not in o and "length" not in o):
            die("e_ops", path=path, err="#%d: src_start, src_end | length, dst_start" % (i + 1))
        gaps = o.get("gaps", "clear")
        if gaps not in ("clear", "keep"):
            die("e_ops", path=path, err="#%d: gaps = clear | keep" % (i + 1))
        out.append(Op(start_n + i, units, o["src_start"], o["dst_start"], src_end=o.get("src_end"),
                      length=o.get("length"), gaps=gaps))
    return out


def apply_op(src, dst, op, same_file):
    """Copia un intervallo e restituisce le statistiche (in parole per unità PC, in byte altrimenti)."""
    unit = 4 if op.units == "pc" else 1
    stats = dict(src_data=0, src_empty=0, dst_data=0, changed=0, cleared=0)
    for k in range(0, op.blen, unit):
        sv = [src.get(op.bs + k + i) for i in range(unit)]
        dv = [dst.get(op.bt + k + i) for i in range(unit)]
        has_src = any(x is not None for x in sv)
        src_word = [0xFF if x is None else x for x in sv]
        dst_word = [0xFF if x is None else x for x in dv]
        if has_src and not (unit == 4 and ff_like(src_word)):
            stats["src_data"] += 1
        else:
            stats["src_empty"] += 1
        dst_had = any(x is not None for x in dv) and not (unit == 4 and ff_like(dst_word))
        if dst_had:
            stats["dst_data"] += 1
        for i in range(unit):
            if sv[i] is not None:
                dst.set(op.bt + k + i, sv[i])
            elif op.gaps == "clear":
                dst.clear(op.bt + k + i)
        nv = [dst.get(op.bt + k + i) for i in range(unit)]
        if nv != dv:
            stats["changed"] += 1
            if dst_had and not any(x is not None for x in nv):
                stats["cleared"] += 1
    warns = []
    if not stats["src_data"]:
        warns.append(tr("w_empty_src"))
    if op.units == "pc" and (op.t % PAGE_PC or (op.t + op.len) % PAGE_PC):
        warns.append(tr("w_page"))
    if op.units == "byte" and (op.bs % 4 or op.bt % 4 or op.blen % 4):
        warns.append(tr("w_align4"))
    if same_file and op.bs < op.bt + op.blen and op.bt < op.bs + op.blen:
        warns.append(tr("w_overlap"))
    return stats, warns


def main(argv=None):
    global LANG
    ap = argparse.ArgumentParser(description="Copia aree di memoria da un file Intel HEX a un altro (dsPIC: indirizzi PC).")
    ap.add_argument("source", help="file .hex da cui leggere")
    ap.add_argument("dest", nargs="?", help="file .hex su cui scrivere (se manca: lo stesso della sorgente)")
    ap.add_argument("--copy", action="append", default=[], metavar="SPEC",
                    help="INIZIO-FINE:DESTINAZIONE oppure INIZIO+LUNGHEZZA:DESTINAZIONE (ripetibile)")
    ap.add_argument("--ops", metavar="FILE.json", help="operazioni da un file JSON (lo stesso formato salvato dall'interfaccia HTML)")
    ap.add_argument("--units", choices=("pc", "byte"), default="pc", help="unità degli indirizzi in --copy (default pc)")
    ap.add_argument("--gaps", choices=("clear", "keep"), default="clear",
                    help="zone vuote della sorgente in --copy: clear = copia esatta (default), keep = lascia la destinazione")
    ap.add_argument("-o", "--out", help="file di uscita (default: <destinazione>_patched.hex nella cartella corrente)")
    ap.add_argument("--force", action="store_true", help="consente di sovrascrivere un file di ingresso")
    ap.add_argument("--dry-run", action="store_true", help="mostra cosa cambierebbe senza scrivere nulla")
    ap.add_argument("--lang", choices=LANGS, default="it", help="lingua dei messaggi (it, en, de)")
    args = ap.parse_args(argv)
    LANG = args.lang

    ops = [parse_spec(sp, i + 1, args.units, args.gaps) for i, sp in enumerate(args.copy)]
    if args.ops:
        ops += load_ops(args.ops, len(ops) + 1)
    if not ops:
        die("e_none")

    dest_path = args.dest or args.source
    same = os.path.abspath(dest_path) == os.path.abspath(args.source)
    out = args.out or os.path.splitext(os.path.basename(dest_path))[0] + "_patched.hex"
    if not args.dry_run and os.path.abspath(out) in {os.path.abspath(args.source), os.path.abspath(dest_path)} and not args.force:
        die("e_overwrite", path=out)
    src = read_hex(args.source)
    dst = src.copy() if same else read_hex(dest_path)
    print("%s: %s" % (tr("src"), args.source))
    print("%s: %s %s" % (tr("dst"), dest_path, tr("same") if same else ""))
    for op in ops:
        a, b = op.label()
        print()
        print(tr("op", n=op.n, src=a, dst=b) + "   [" + tr("units_" + op.units) + "; " + tr("gaps_" + op.gaps) + "]")
        if op.units == "pc":
            print(tr("op_size", words=op.len // 2, pc="0x%X" % op.len, real=op.len // 2 * 3, hexb=op.blen))
        else:
            print(tr("op_size_b", hexb=op.blen))
        stats, warns = apply_op(src, dst, op, same)
        unit = tr("u_words" if op.units == "pc" else "u_bytes")
        print(tr("op_src", data=stats["src_data"], empty=stats["src_empty"], unit=unit))
        print(tr("op_dst", data=stats["dst_data"], changed=stats["changed"], cleared=stats["cleared"], unit=unit))
        for w in warns:
            print(w)
    print()
    if args.dry_run:
        print(tr("dry"))
        return 0
    with open(out, "w", encoding="latin-1", newline="") as f:
        f.write(hex_text(dst))
    print(tr("written", path=os.path.abspath(out)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
