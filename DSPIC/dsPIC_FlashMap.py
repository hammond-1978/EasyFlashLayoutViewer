#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
flashmap.py - Mappa dettagliata dell'occupazione flash per dsPIC33 / PIC24
              (toolchain Microchip XC16 / XC-DSC), a partire da .map + .elf + .hex.

Uso:
    python flashmap.py  MioProgetto.X                 # cerca da solo map/elf/hex più recenti
    python flashmap.py  fw.map fw.elf fw.hex          # file espliciti, in qualsiasi ordine
    python flashmap.py  fw.map fw.elf fw.hex -o mappa.html --json mappa.json --lang en

Il report HTML, se non si indica -o, prende il nome del .map usato (fw.map -> fw.html)
e viene scritto nella cartella corrente.

Raggruppamenti: il report raggruppa moduli e blocchi per macro-tipo (codice, dati di
programma, inizializzazione, vettori...), categoria, origine (applicazione, runtime
Microchip, librerie di terzi, linker), cartella sorgente, sezione di output, regione di
memoria, oppure secondo regole scritte in un file JSON (--groups regole.json):

    {"groups": [
        {"name": "MCAL",         "module":  ["*/mcal/*"]},
        {"name": "Calibrazione", "section": [".const.cal*"]},
        {"name": "x2cscope",     "library": ["libx2cscope*"]}
    ]}

Ogni regola ha un nome e una o più chiavi tra module (percorso dell'oggetto o
cartella/sorgente risolta), library (nome del file .a) e section (sezione di output o di
input); ogni chiave è una lista di pattern con * e ?, senza distinzione di maiuscole.
Una regola vale se tutte le sue chiavi trovano corrispondenza; vince la prima regola.
Per risolvere le cartelle _ext/<n> che MPLAB X usa per gli oggetti, lo script cerca
nbproject/configurations.xml risalendo dalla cartella del .map.

Confronto tra due build (versioni successive, oppure la stessa applicazione per un micro
con meno flash):

    python flashmap.py --diff vecchia/fw.map nuova/fw.map      # oppure le due cartelle .X

Produce una pagina HTML (VECCHIA_vs_NUOVA.html) che confronta le due build per macro-gruppo,
categoria, modulo, sezione, origine, cartella e regione: dimensioni, differenza, indirizzi e
stato della posizione (stesso indirizzo, traslato perché spinto da altri, riallocato), con le
due mappe affiancate. I moduli con nome di oggetto temporaneo (ccXXXXXX.o) o rinominati
vengono abbinati confrontando i loro simboli.

Cosa usa di ciascun file:
    .map  (obbligatorio)  regioni di memoria, sezioni di output, sezioni di input
                          con il modulo (.o / libreria) di provenienza, opzioni del linker
    .elf  (consigliato)   elenco autorevole delle sezioni caricate in flash, indirizzi di
                          caricamento (LMA) e tabella simboli: funzioni static comprese
    .hex  (consigliato)   ciò che finisce davvero sul micro: verifica incrociata e
                          contenuti non descritti dal .map (bootloader, fill, ...)

Unità: gli indirizzi sono indirizzi PC (come nel .map e nel .gld). Ogni istruzione
occupa 2 unità PC e 3 byte di flash; nel .hex occupa 4 byte a indirizzo doppio.
Tutte le dimensioni in "byte" di questo report sono byte reali di flash (3 per parola).

Lingua: il report HTML contiene italiano, inglese e tedesco e si cambia dalla pagina;
--lang sceglie la lingua iniziale del report e quella dei messaggi a terminale.
Unità: nel report si sceglie se vedere le dimensioni in byte reali di flash (3 per
istruzione) o in parole da 24 bit (1 per istruzione = 2 unità PC).

Solo libreria standard, nessuna dipendenza. Python 3.7+.
"""
import argparse
import fnmatch
import array
import collections
import datetime
import json
import os
import re
import struct
import sys
import xml.etree.ElementTree as ET

VERSION = "1.8"
LANGS = ("it", "en", "de")
LANG = "it"             # lingua dei messaggi a terminale (impostata da --lang)

# ----------------------------------------------------------------------------
# Categorie (l'ordine è anche l'ordine dei colori nel report)
# ----------------------------------------------------------------------------
CAT_IDS = ["code_app", "code_lib", "const", "dinit", "isr", "startup", "ivt", "config",
           "pad", "free", "reserved", "hexonly", "unmapped"]
CAT = {cid: i for i, cid in enumerate(CAT_IDS)}
USED_CATS = set(range(0, 9)) | {CAT["hexonly"]}

# codici negativi usati nell'array di proprietà delle parole
G_FREE, G_RESERVED, G_UNMAPPED, G_HEXONLY, G_HEX_IVT, G_HEX_CFG, G_HEX_RESET = -1, -2, -3, -4, -5, -6, -7
GAP_CAT = {
    G_FREE: CAT["free"], G_RESERVED: CAT["reserved"], G_UNMAPPED: CAT["unmapped"],
    G_HEXONLY: CAT["hexonly"], G_HEX_IVT: CAT["ivt"], G_HEX_CFG: CAT["config"],
    G_HEX_RESET: CAT["startup"],
}

RAM_REGION_NAMES = {"data", "ymemory", "xmemory", "eds", "dpsram", "auxdata", "sfrs", "ram"}
DEBUG_SECTION_RE = re.compile(
    r"^(\.debug|\.comment|\.stab|\.line|\.note|\.mdebug|\.gnu\.|__c30_signature|\.info\.|\.memory|\.symtab|\.strtab|\.shstrtab)")
LOCAL_LABEL_RE = re.compile(r"^(\.L|L\d+\^|\$)|\^")
PAGE = 0x800            # pagina di erase: 1024 istruzioni = 0x800 unità PC

# ----------------------------------------------------------------------------
# Testi in tre lingue: (italiano, inglese, tedesco)
# ----------------------------------------------------------------------------
MSG = {
    # categorie
    "cat_code_app": ("Codice applicazione", "Application code", "Anwendungscode"),
    "cat_code_lib": ("Librerie e runtime", "Libraries and runtime", "Bibliotheken und Laufzeit"),
    "cat_const": ("Costanti (.const / PSV)", "Constants (.const / PSV)", "Konstanten (.const / PSV)"),
    "cat_dinit": ("Init dati (.dinit)", "Data init (.dinit)", "Dateninitialisierung (.dinit)"),
    "cat_isr": ("ISR", "ISR", "ISR"),
    "cat_startup": ("Reset e startup", "Reset and startup", "Reset und Startup"),
    "cat_ivt": ("Vector table", "Vector table", "Vektortabelle"),
    "cat_config": ("Config word / altro", "Config words / other", "Config-Words / Sonstiges"),
    "cat_pad": ("Padding / fill", "Padding / fill", "Padding / Füllung"),
    "cat_free": ("Libero", "Free", "Frei"),
    "cat_reserved": ("Riservato non usato", "Reserved, unused", "Reserviert, ungenutzt"),
    "cat_hexonly": ("Solo nell'HEX (non nel .map)", "HEX only (not in the .map)", "Nur im HEX (nicht in der .map)"),
    "cat_unmapped": ("Fuori dalle regioni", "Outside the regions", "Außerhalb der Regionen"),

    # diagnostica
    "d_no_memcfg": (
        "Nel .map non ho trovato la tabella 'Memory Configuration': uso una sola regione fittizia.",
        "No 'Memory Configuration' table found in the .map: using a single dummy region.",
        "In der .map fehlt die Tabelle 'Memory Configuration': es wird eine einzige Ersatzregion verwendet."),
    "d_pc_bytes": (
        "Nel .map 1 unità PC = 1 byte (dsPIC33A / PIC32A?). Questo script assume parole da 24 bit (3 byte ogni 2 unità PC): le dimensioni in byte saranno sbagliate.",
        "In this .map 1 PC unit = 1 byte (dsPIC33A / PIC32A?). This script assumes 24-bit words (3 bytes per 2 PC units): byte sizes will be wrong.",
        "In dieser .map gilt 1 PC-Einheit = 1 Byte (dsPIC33A / PIC32A?). Das Skript geht von 24-Bit-Worten aus (3 Byte je 2 PC-Einheiten): die Byte-Größen stimmen dann nicht."),
    "d_elf_ratio": (
        "Rapporto inatteso tra dimensioni ELF e MAP ({ratio}): assumo 2 ottetti per unità PC.",
        "Unexpected ratio between ELF and MAP sizes ({ratio}): assuming 2 octets per PC unit.",
        "Unerwartetes Verhältnis zwischen ELF- und MAP-Größen ({ratio}): es werden 2 Oktette je PC-Einheit angenommen."),
    "d_elf_nomatch": (
        "Nessuna sezione dell'ELF coincide per nome e indirizzo con il .map: ELF e MAP sono della stessa build?",
        "No ELF section matches the .map by name and address: are ELF and MAP from the same build?",
        "Keine ELF-Sektion stimmt nach Name und Adresse mit der .map überein: stammen ELF und MAP aus demselben Build?"),
    "d_lma_diff": (
        "Sezione {name}: LMA da ELF {elf}, dal .map {map} (uso l'ELF).",
        "Section {name}: LMA from ELF {elf}, from the .map {map} (using the ELF).",
        "Sektion {name}: LMA laut ELF {elf}, laut .map {map} (ELF wird verwendet)."),
    "d_elf_missing": (
        "{n} sezioni del report 'program' del .map non sono nell'ELF (es. {name} @{addr}): ELF e MAP potrebbero essere di build diverse.",
        "{n} sections of the .map 'program' report are missing from the ELF (e.g. {name} @{addr}): ELF and MAP may come from different builds.",
        "{n} Sektionen aus dem 'program'-Report der .map fehlen im ELF (z. B. {name} @{addr}): ELF und MAP stammen möglicherweise aus verschiedenen Builds."),
    "d_no_elf": (
        "ELF non fornito: sezioni classificate dal solo .map; dei simboli vedo solo quelli globali e le loro dimensioni sono stime (distanza dal simbolo successivo, static incluse).",
        "No ELF given: sections are classified from the .map alone; only global symbols are visible and their sizes are estimates (distance to the next symbol, static functions included).",
        "Kein ELF angegeben: Sektionen werden nur anhand der .map klassifiziert; sichtbar sind nur globale Symbole, deren Größen geschätzt sind (Abstand zum nächsten Symbol, einschließlich static-Funktionen)."),
    "d_skipped": (
        "Sezioni del .map ignorate perché non riconducibili alla flash: {names}",
        "Sections of the .map ignored because they cannot be tied to flash: {names}",
        "Ignorierte Sektionen der .map, die sich nicht dem Flash zuordnen lassen: {names}"),
    "d_region_flash_hex": (
        "Regione '{name}' trattata come flash (contiene dati dell'HEX).",
        "Region '{name}' treated as flash (it contains HEX data).",
        "Region '{name}' wird als Flash behandelt (enthält HEX-Daten)."),
    "d_region_flash_sec": (
        "Regione '{name}' trattata come flash (contiene sezioni caricate).",
        "Region '{name}' treated as flash (it contains loaded sections).",
        "Region '{name}' wird als Flash behandelt (enthält geladene Sektionen)."),
    "d_region_unknown": (
        "Regione '{name}' ({org}, lunga {len}) non classificata: se è flash usa --flash-region {name}.",
        "Region '{name}' ({org}, length {len}) not classified: if it is flash use --flash-region {name}.",
        "Region '{name}' ({org}, Länge {len}) nicht klassifiziert: falls Flash, --flash-region {name} verwenden."),
    "d_overlap": (
        "{n} parole risultano assegnate a più di una sezione (tipico delle config word): conta la prima.",
        "{n} words are assigned to more than one section (typical of config words): the first one counts.",
        "{n} Worte sind mehr als einer Sektion zugeordnet (typisch für Config-Words): die erste zählt."),
    "d_ffpages": (
        "{pages} pagine sono presenti nell'HEX ma fuori dalle sezioni del .map contengono solo 0xFF ({bytes} byte, valore {val}): le considero vuote.",
        "{pages} pages are present in the HEX but hold only 0xFF outside the .map sections ({bytes} bytes, value {val}): treated as empty.",
        "{pages} Seiten sind im HEX vorhanden, enthalten außerhalb der .map-Sektionen aber nur 0xFF ({bytes} Byte, Wert {val}): sie gelten als leer."),
    "d_hexonly": (
        "{bytes} byte sono programmati nell'HEX ma non descritti dal .map (bootloader unito, fill della memoria, oppure HEX di un'altra build). Valori più frequenti: {vals}.",
        "{bytes} bytes are programmed in the HEX but not described by the .map (merged bootloader, memory fill, or a HEX from another build). Most frequent values: {vals}.",
        "{bytes} Byte sind im HEX programmiert, aber nicht in der .map beschrieben (eingebundener Bootloader, Speicher-Fill oder HEX eines anderen Builds). Häufigste Werte: {vals}."),
    "d_blank": (
        "{bytes} byte dentro sezioni del .map risultano 0xFFFFFF nell'HEX (dati a 0xFF o spazio riservato): vedi colonna 'vuoto nell'HEX' nel layout.",
        "{bytes} bytes inside .map sections read 0xFFFFFF in the HEX (0xFF data or reserved space): see the 'blank in HEX' column in the layout.",
        "{bytes} Byte innerhalb von .map-Sektionen sind im HEX 0xFFFFFF (0xFF-Daten oder reservierter Platz): siehe Spalte 'leer im HEX' im Layout."),
    "d_hex_outside": (
        "L'HEX contiene anche {n} parole oltre la flash principale ({a}-{b}): config/ID fuori mappa, non disegnate.",
        "The HEX also holds {n} words beyond the main flash ({a}-{b}): config/ID outside the map, not drawn.",
        "Das HEX enthält außerdem {n} Worte jenseits des Haupt-Flash ({a}-{b}): Config/ID außerhalb der Karte, nicht gezeichnet."),
    "d_no_hex": (
        "HEX non fornito: nessuna verifica su ciò che viene davvero programmato.",
        "No HEX given: no check against what is actually programmed.",
        "Kein HEX angegeben: keine Prüfung gegen das, was tatsächlich programmiert wird."),
    "d_outside_secs": (
        "Sezioni oltre la flash principale, non disegnate: {list}.",
        "Sections beyond the main flash, not drawn: {list}.",
        "Sektionen jenseits des Haupt-Flash, nicht gezeichnet: {list}."),
    "d_check_ok": (
        "Controllo: il linker dichiara {linker} byte usati nella regione program, io ne conto {mine}. Coincide.",
        "Check: the linker reports {linker} bytes used in the program region, this script counts {mine}. They match.",
        "Prüfung: der Linker meldet {linker} belegte Byte in der Region program, das Skript zählt {mine}. Stimmt überein."),
    "d_check_bad": (
        "Controllo: il linker dichiara {linker} byte usati nella regione program, io ne conto {mine} (differenza {diff}). Guarda le righe sopra per capire cosa manca.",
        "Check: the linker reports {linker} bytes used in the program region, this script counts {mine} (difference {diff}). See the lines above for what is missing.",
        "Prüfung: der Linker meldet {linker} belegte Byte in der Region program, das Skript zählt {mine} (Differenz {diff}). Die Zeilen oben zeigen, was fehlt."),
    "d_elf_ram": (
        "{n} sezioni risultano caricabili nell'ELF ma il .map le elenca nel report della RAM ({names}): escluse dal conteggio della flash.",
        "{n} sections look loadable in the ELF but the .map lists them in the RAM report ({names}): excluded from the flash count.",
        "{n} Sektionen wirken im ELF ladbar, stehen in der .map aber im RAM-Report ({names}): aus der Flash-Zählung ausgeschlossen."),
    "d_excluded": (
        "Non contati come flash: {nram} sezioni di RAM ({ram} byte di RAM) e {ndbg} sezioni di debug o non caricate. I valori iniziali delle variabili stanno in .dinit e sono attribuiti al modulo 'data_init' del linker, non ai singoli moduli.",
        "Not counted as flash: {nram} RAM sections ({ram} bytes of RAM) and {ndbg} debug or non-loaded sections. Initial values of variables live in .dinit and are attributed to the linker's 'data_init' module, not to the individual modules.",
        "Nicht als Flash gezählt: {nram} RAM-Sektionen ({ram} Byte RAM) und {ndbg} Debug- oder nicht geladene Sektionen. Die Initialwerte von Variablen liegen in .dinit und werden dem Linker-Modul 'data_init' zugerechnet, nicht den einzelnen Modulen."),
    "d_sym_dropped": (
        "{n} simboli dell'ELF hanno un indirizzo fuori dalla propria sezione: ignorati.",
        "{n} ELF symbols have an address outside their own section: ignored.",
        "{n} ELF-Symbole haben eine Adresse außerhalb ihrer Sektion: ignoriert."),
    "d_sym_none": (
        "L'ELF non contiene simboli utili (strippato?): uso i simboli globali del .map.",
        "The ELF holds no usable symbols (stripped?): using the global symbols from the .map.",
        "Das ELF enthält keine verwertbaren Symbole (gestrippt?): es werden die globalen Symbole der .map verwendet."),
    "d_sym_badsize": (
        "Le dimensioni dei simboli nell'ELF non tornano con gli indirizzi: uso le stime.",
        "Symbol sizes in the ELF do not agree with the addresses: using estimates.",
        "Die Symbolgrößen im ELF passen nicht zu den Adressen: es werden Schätzwerte verwendet."),
    "d_sym_octets": (
        "Le dimensioni dei simboli nell'ELF sono in ottetti (x{k}): convertite.",
        "Symbol sizes in the ELF are in octets (x{k}): converted.",
        "Die Symbolgrößen im ELF sind in Oktetten angegeben (x{k}): umgerechnet."),

    "bytes_word": ("byte", "bytes", "Byte"),

    # terminale
    "c_title": ("Mappa flash {dev}   ({tool})", "Flash map {dev}   ({tool})", "Flash-Belegung {dev}   ({tool})"),
    "c_total": ("Flash totale", "Total flash", "Flash gesamt"),
    "c_words": ("parole", "words", "Worte"),
    "c_used": ("Occupata", "Used", "Belegt"),
    "c_free": ("Libera", "Free", "Frei"),
    "c_free_d": ("buco più grande {max} byte, {pages} pagine da 0x{page} libere",
                 "largest hole {max} bytes, {pages} free pages of 0x{page}",
                 "größte Lücke {max} Byte, {pages} freie Seiten zu 0x{page}"),
    "c_reserved": ("Riservata vuota", "Reserved, empty", "Reserviert, leer"),
    "c_reserved_d": ("IVT / config non usate", "unused IVT / config", "ungenutzte IVT / Config"),
    "c_cat": ("Categoria", "Category", "Kategorie"),
    "c_pflash": ("% flash", "% flash", "% Flash"),
    "c_pused": ("% usato", "% used", "% belegt"),
    "c_ppage": ("% pag.", "% page", "% Seite"),
    "e_page": ("--page deve essere un numero pari maggiore di zero (unità PC)", "--page must be an even number greater than zero (PC units)",
               "--page muss eine gerade Zahl größer als null sein (PC-Einheiten)"),
    "c_mods": ("Moduli più pesanti", "Heaviest modules", "Schwerste Module"),
    "c_syms": ("Simboli più grossi", "Largest symbols", "Größte Symbole"),
    "c_addr": ("addr", "addr", "Adr."),
    "c_module": ("modulo", "module", "Modul"),
    "c_warn": ("Attenzione", "Warning", "Achtung"),
    "c_report": ("Report HTML: {path}", "HTML report: {path}", "HTML-Report: {path}"),
    "c_json": ("Dati JSON:   {path}", "JSON data:   {path}", "JSON-Daten:  {path}"),
    "c_notgiven": ("- (non fornito)", "- (not given)", "- (nicht angegeben)"),
    "c_unknown_dev": ("dispositivo sconosciuto", "unknown device", "unbekanntes Bauteil"),
    "c_unknown_tool": ("linker sconosciuto", "unknown linker", "unbekannter Linker"),

    # raggruppamenti
    "grp_m_code": ("Codice eseguibile", "Executable code", "Ausführbarer Code"),
    "grp_m_data": ("Dati di programma (costanti)", "Program data (constants)", "Programmdaten (Konstanten)"),
    "grp_m_init": ("Inizializzazione (.dinit, reset, startup)", "Initialisation (.dinit, reset, startup)",
                   "Initialisierung (.dinit, Reset, Startup)"),
    "grp_m_vec": ("Vettori e config word", "Vectors and config words", "Vektoren und Config-Words"),
    "grp_m_pad": ("Padding", "Padding", "Padding"),
    "grp_m_hex": ("Non descritto dal .map", "Not described by the .map", "Nicht in der .map beschrieben"),
    "grp_o_app": ("Applicazione", "Application", "Anwendung"),
    "grp_o_mchp": ("Runtime Microchip (librerie del compilatore)", "Microchip runtime (compiler libraries)",
                   "Microchip-Laufzeit (Compiler-Bibliotheken)"),
    "grp_o_3rd": ("Librerie di terze parti", "Third-party libraries", "Bibliotheken von Drittanbietern"),
    "grp_o_lnk": ("Generato dal linker", "Generated by the linker", "Vom Linker erzeugt"),
    "grp_root": ("(radice dei sorgenti)", "(source root)", "(Quellen-Wurzel)"),
    "grp_other": ("Altro (nessuna regola)", "Other (no rule)", "Sonstiges (keine Regel)"),
    "grp_cfg": ("config word", "config words", "Config-Words"),
    "d_ext_unresolved": (
        "{n} cartelle _ext/<n> di MPLAB X non risolte ({list}): per vedere i nomi veri nel raggruppamento per cartella, il .map deve stare dentro il progetto .X (serve nbproject/configurations.xml).",
        "{n} MPLAB X _ext/<n> folders could not be resolved ({list}): to see the real names when grouping by folder, the .map must sit inside the .X project (nbproject/configurations.xml is needed).",
        "{n} MPLAB-X-Ordner _ext/<n> nicht aufgelöst ({list}): für echte Namen bei der Gruppierung nach Ordner muss die .map im .X-Projekt liegen (nbproject/configurations.xml wird benötigt)."),
    "d_rules": (
        "Regole di raggruppamento da {path}: {n} regole, {hit} blocchi classificati, {miss} in 'Altro'.",
        "Grouping rules from {path}: {n} rules, {hit} blocks classified, {miss} in 'Other'.",
        "Gruppierungsregeln aus {path}: {n} Regeln, {hit} Blöcke zugeordnet, {miss} unter 'Sonstiges'."),
    "e_rules": ("File delle regole {path}: {err}", "Rules file {path}: {err}", "Regeldatei {path}: {err}"),
    "c_macro": ("Macro-gruppi", "Macro groups", "Makrogruppen"),

    # confronto
    "st_new": ("nuovo", "new", "neu"),
    "st_gone": ("rimosso", "removed", "entfernt"),
    "st_grow": ("cresciuto", "grown", "gewachsen"),
    "st_shrink": ("ridotto", "shrunk", "geschrumpft"),
    "st_same": ("invariato", "unchanged", "unverändert"),
    "pos_same": ("stesso indirizzo", "same address", "gleiche Adresse"),
    "pos_shift": ("traslato", "shifted", "verschoben"),
    "pos_moved": ("riallocato", "relocated", "umplatziert"),
    "c_cmp_title": ("Confronto  {a}  ->  {b}", "Comparison  {a}  ->  {b}", "Vergleich  {a}  ->  {b}"),
    "c_old": ("vecchia", "old", "alt"),
    "c_new": ("nuova", "new", "neu"),
    "c_maxfree": ("Buco più grande", "Largest hole", "Größte Lücke"),
    "c_cmp_mods": ("Moduli con le variazioni maggiori", "Modules with the largest changes", "Module mit den größten Änderungen"),
    "c_cmp_none": ("Nessun modulo è cambiato di dimensione o posizione.", "No module changed size or position.",
                   "Kein Modul hat Größe oder Position geändert."),
    "c_cmp_summary": (
        "Moduli: {new} nuovi, {gone} rimossi, {grow} cresciuti, {shrink} ridotti, {same} invariati. Posizione: {moved} riallocati, {shift} traslati, {psame} allo stesso indirizzo.",
        "Modules: {new} new, {gone} removed, {grow} grown, {shrink} shrunk, {same} unchanged. Position: {moved} relocated, {shift} shifted, {psame} at the same address.",
        "Module: {new} neu, {gone} entfernt, {grow} gewachsen, {shrink} geschrumpft, {same} unverändert. Position: {moved} umplatziert, {shift} verschoben, {psame} an gleicher Adresse."),
    "c_cmp_report": ("Confronto HTML: {path}", "HTML comparison: {path}", "HTML-Vergleich: {path}"),
    "d_cmp_sym": (
        "{n} moduli abbinati confrontando i simboli, perché il nome dell'oggetto è temporaneo o cambiato: {list}.",
        "{n} modules matched by comparing their symbols, because the object name is temporary or changed: {list}.",
        "{n} Module über ihre Symbole zugeordnet, weil der Objektname temporär ist oder sich geändert hat: {list}."),
    "d_cmp_unmatched": (
        "{a} moduli si trovano solo nella build vecchia e {b} solo nella nuova.",
        "{a} modules exist only in the old build and {b} only in the new one.",
        "{a} Module gibt es nur im alten Build und {b} nur im neuen."),
    "d_cmp_device": (
        "Le due build sono per micro diversi: {a} ({fa} byte di flash) e {b} ({fb} byte di flash).",
        "The two builds target different devices: {a} ({fa} bytes of flash) and {b} ({fb} bytes of flash).",
        "Die beiden Builds sind für verschiedene Bauteile: {a} ({fa} Byte Flash) und {b} ({fb} Byte Flash)."),
    "e_diff_map": ("In '{path}' non trovo un file .map.", "No .map file found in '{path}'.", "In '{path}' wurde keine .map-Datei gefunden."),

    # --explain
    "x_title": ("Dettaglio del modulo: {name}", "Module detail: {name}", "Moduldetail: {name}"),
    "x_none": ("Nessun modulo del .map contiene '{pat}'.", "No module in the .map contains '{pat}'.",
               "Kein Modul der .map enthält '{pat}'."),
    "x_hdr": ("{a:<9} {b:<26} {c:<30} {d:>10} {e:>10} {f:>10}  {g}", "{a:<9} {b:<26} {c:<30} {d:>10} {e:>10} {f:>10}  {g}",
              "{a:<9} {b:<26} {c:<30} {d:>10} {e:>10} {f:>10}  {g}"),
    "x_cols": ("indirizzo|sezione di output|sezione di input|unità PC|byte flash|byte RAM|esito",
               "address|output section|input section|PC units|flash bytes|RAM bytes|outcome",
               "Adresse|Output-Sektion|Input-Sektion|PC-Einh.|Flash-Byte|RAM-Byte|Ergebnis"),
    "x_flash": ("contato", "counted", "gezählt"),
    "x_ram": ("RAM, escluso", "RAM, excluded", "RAM, ausgeschlossen"),
    "x_debug": ("debug, escluso", "debug, excluded", "Debug, ausgeschlossen"),
    "x_other": ("non caricato, escluso", "not loaded, excluded", "nicht geladen, ausgeschlossen"),
    "x_total": ("Totale contato in flash: {flash} byte ({pc} unità PC x 1,5). Nel report: {rep} byte. Escluso: {ram} byte di RAM, {ndbg} sezioni di debug o non caricate.",
                "Total counted in flash: {flash} bytes ({pc} PC units x 1.5). In the report: {rep} bytes. Excluded: {ram} bytes of RAM, {ndbg} debug or non-loaded sections.",
                "In Flash gezählt: {flash} Byte ({pc} PC-Einheiten x 1,5). Im Report: {rep} Byte. Ausgeschlossen: {ram} Byte RAM, {ndbg} Debug- oder nicht geladene Sektionen."),

    # errori
    "e_hex_line": ("HEX: riga {ln} non valida in {path}", "HEX: invalid line {ln} in {path}", "HEX: ungültige Zeile {ln} in {path}"),
    "e_not_elf": ("ELF: {path} non è un file ELF", "ELF: {path} is not an ELF file", "ELF: {path} ist keine ELF-Datei"),
    "e_what": ("Non so cosa fare di '{path}': mi servono file .map, .elf, .hex o una cartella.",
               "Don't know what to do with '{path}': .map, .elf, .hex files or a folder are expected.",
               "Mit '{path}' kann ich nichts anfangen: erwartet werden .map-, .elf-, .hex-Dateien oder ein Ordner."),
    "e_missing": ("'{path}' non esiste.", "'{path}' does not exist.", "'{path}' existiert nicht."),
    "e_no_map": (
        "Mi serve il file .map del linker. In MPLAB X: proprietà del progetto -> linker (xc16-ld / xc-dsc-ld) -> 'Generate map file'; lo trovi poi in dist/<conf>/production/.",
        "The linker .map file is required. In MPLAB X: project properties -> linker (xc16-ld / xc-dsc-ld) -> 'Generate map file'; it then appears in dist/<conf>/production/.",
        "Die .map-Datei des Linkers wird benötigt. In MPLAB X: Projekteigenschaften -> Linker (xc16-ld / xc-dsc-ld) -> 'Generate map file'; sie liegt danach in dist/<conf>/production/."),
    "e_bad_map": (
        "Nel .map non trovo la parte 'Linker script and memory map': è un map di xc16-ld / xc-dsc-ld?",
        "The .map lacks the 'Linker script and memory map' part: is it a map from xc16-ld / xc-dsc-ld?",
        "In der .map fehlt der Teil 'Linker script and memory map': stammt sie von xc16-ld / xc-dsc-ld?"),
}


class Pct(object):
    """Percentuale da formattare secondo la lingua (virgola o punto decimale)."""
    def __init__(self, value, digits=1):
        self.value, self.digits = value, digits

    def fmt(self, lang):
        s = "%.*f%%" % (self.digits, self.value)
        return s if lang == "en" else s.replace(".", ",")


def fmt_int(n, lang=None):
    return "{:,}".format(int(n)).replace(",", "," if (lang or LANG) == "en" else ".")


def tr(key, **kw):
    """Testo nelle tre lingue: {'it': ..., 'en': ..., 'de': ...}. Gli interi vengono raggruppati per lingua."""
    out = {}
    for i, lang in enumerate(LANGS):
        args = {}
        for k, v in kw.items():
            if isinstance(v, Pct):
                args[k] = v.fmt(lang)
            elif isinstance(v, int) and not isinstance(v, bool):
                args[k] = fmt_int(v, lang)
            else:
                args[k] = v
        out[lang] = MSG[key][i].format(**args)
    return out


def loc(key, **kw):
    return tr(key, **kw)[LANG]


def die(key, **kw):
    raise SystemExit(loc(key, **kw))


def b3(pc_units):
    """Unità PC -> byte di flash (2 unità PC = 1 parola da 24 bit = 3 byte)."""
    return (pc_units * 3 + 1) // 2


def hx6(a):
    return "0x%06X" % a


def norm_path(p):
    return p.strip().replace("\\", "/")


# ----------------------------------------------------------------------------
# Intel HEX
# ----------------------------------------------------------------------------
def parse_hex(path):
    """Ritorna {indirizzo_PC_pari: valore_24_bit} per ogni parola presente nel file."""
    mem = {}
    base = 0
    with open(path, "r", encoding="latin-1") as f:
        for ln, line in enumerate(f, 1):
            line = line.strip()
            if not line.startswith(":"):
                continue
            try:
                raw = bytes.fromhex(line[1:])
            except ValueError:
                die("e_hex_line", ln=str(ln), path=path)
            if len(raw) < 5:
                continue
            n, off, typ = raw[0], (raw[1] << 8) | raw[2], raw[3]
            data = raw[4:4 + n]
            if typ == 0:
                a = base + off
                for i, byte in enumerate(data):
                    mem[a + i] = byte
            elif typ == 2:
                base = int.from_bytes(data, "big") << 4
            elif typ == 4:
                base = int.from_bytes(data, "big") << 16
            elif typ == 1:
                break
    words = {}
    for w in {a >> 2 for a in mem}:
        a = w << 2
        words[w * 2] = (mem.get(a, 0xFF) | (mem.get(a + 1, 0xFF) << 8) | (mem.get(a + 2, 0xFF) << 16))
    return words


def ff_like(v):
    """Parola che contiene solo 0xFF come dato: 0xFFFFFF (cancellata) oppure 0x00FFFF
    (0xFFFF con byte alto a zero, come lo scrivono i fill a 16 bit e --fill-upper=0)."""
    return (v & 0xFFFF) == 0xFFFF and (v >> 16) in (0x00, 0xFF)


# ----------------------------------------------------------------------------
# ELF (parser minimale: intestazioni di sezione, segmenti, tabella simboli)
# ----------------------------------------------------------------------------
class Elf:
    SHT_PROGBITS, SHT_SYMTAB, SHT_NOBITS = 1, 2, 8
    SHF_WRITE, SHF_ALLOC, SHF_EXEC = 1, 2, 4

    def __init__(self, path):
        with open(path, "rb") as f:
            d = f.read()
        if d[:4] != b"\x7fELF":
            die("e_not_elf", path=path)
        is64 = d[4] == 2
        e = "<" if d[5] == 1 else ">"
        if is64:
            (_t, self.machine, _v, self.entry, phoff, shoff, _fl, _eh, phentsize, phnum,
             shentsize, shnum, shstrndx) = struct.unpack_from(e + "HHIQQQIHHHHHH", d, 16)
        else:
            (_t, self.machine, _v, self.entry, phoff, shoff, _fl, _eh, phentsize, phnum,
             shentsize, shnum, shstrndx) = struct.unpack_from(e + "HHIIIIIHHHHHH", d, 16)

        self.sections = []
        for i in range(shnum):
            o = shoff + i * shentsize
            if is64:
                name, typ, flags, addr, off, size, link, _info, _al, entsize = struct.unpack_from(e + "IIQQQQIIQQ", d, o)
            else:
                name, typ, flags, addr, off, size, link, _info, _al, entsize = struct.unpack_from(e + "IIIIIIIIII", d, o)
            self.sections.append(dict(idx=i, name_off=name, type=typ, flags=flags, addr=addr,
                                      offset=off, size=size, link=link, entsize=entsize, name=""))

        def cstr(tab, off):
            if off >= len(tab):
                return ""
            end = tab.find(b"\0", off)
            return tab[off:end if end >= 0 else len(tab)].decode("latin-1")

        if 0 < shstrndx < len(self.sections):
            s = self.sections[shstrndx]
            tab = d[s["offset"]:s["offset"] + s["size"]]
            for s in self.sections:
                s["name"] = cstr(tab, s["name_off"])

        self.segments = []
        for i in range(phnum):
            o = phoff + i * phentsize
            if is64:
                typ, _fl, off, vaddr, paddr, filesz, memsz, _al = struct.unpack_from(e + "IIQQQQQQ", d, o)
            else:
                typ, off, vaddr, paddr, filesz, memsz, _fl, _al = struct.unpack_from(e + "IIIIIIII", d, o)
            self.segments.append(dict(type=typ, offset=off, vaddr=vaddr, paddr=paddr, filesz=filesz, memsz=memsz))

        self.symbols = []
        for s in self.sections:
            if s["type"] != self.SHT_SYMTAB:
                continue
            strs = self.sections[s["link"]] if s["link"] < len(self.sections) else None
            strtab = d[strs["offset"]:strs["offset"] + strs["size"]] if strs else b""
            ent = s["entsize"] or (24 if is64 else 16)
            for i in range(s["size"] // ent):
                o = s["offset"] + i * ent
                if is64:
                    name, info, _other, shndx, value, size = struct.unpack_from(e + "IBBHQQ", d, o)
                else:
                    name, value, size, info, _other, shndx = struct.unpack_from(e + "IIIBBH", d, o)
                self.symbols.append(dict(name=cstr(strtab, name), value=value, size=size,
                                         type=info & 0xF, bind=info >> 4, shndx=shndx))


# ----------------------------------------------------------------------------
# MAP del linker (xc16-ld / xc-dsc-ld)
# ----------------------------------------------------------------------------
HEXN = r"0x[0-9a-fA-F]+"
RE_REPORT = re.compile(r'^"([^"]+)" Memory\s+\[Origin = (%s), Length = (%s)\]' % (HEXN, HEXN))
RE_REPORT_ROW = re.compile(r"^(\S+)\s+(%s)\s+(%s|\d+)\s+(%s)\s+\((\d+)\)" % (HEXN, HEXN, HEXN))
RE_TOTAL = re.compile(r'Total "([^"]+)" memory used \(bytes\):\s+(%s)\s+\((\d+)\)' % HEXN)
RE_MEMCFG = re.compile(r"^(\S+)\s+(%s)\s+(%s)\s*(.*)$" % (HEXN, HEXN))
RE_OUT_FULL = re.compile(r"^(\S+)\s+(%s)\s+(%s)(?:\s+(.*))?$" % (HEXN, HEXN))
RE_CONT = re.compile(r"^\s+(%s)\s+(%s)(?:\s+(\S.*))?$" % (HEXN, HEXN))
RE_IN_FULL = re.compile(r"^ (\S+)\s+(%s)\s+(%s)\s+(\S.*)$" % (HEXN, HEXN))
RE_FILL = re.compile(r"^ \*fill\*\s+(%s)\s+(%s)" % (HEXN, HEXN))
RE_SYM = re.compile(r"^\s+(%s)\s+(\S+)$" % HEXN)
RE_EXT_SYM = re.compile(r"^\s+(%s)\s+(\S+)\s*$" % HEXN)
RE_LOADADDR = re.compile(r"load address (%s)" % HEXN)
RE_ARCH_MEMBER = re.compile(r"^(\S.*\.a\([^()]+\))\s*(.*)$")
RE_ARCH_WHY = re.compile(r"^(.*?)\s*\((\S+)\)\s*$")
DIRECTIVES = ("SHORT", "LONG", "BYTE", "QUAD", "SQUAD", "FILL")


def parse_map(path):
    mp = dict(tool="", command=[], device="", models={}, reports={}, totals={},
              ext_syms={}, regions=[], osecs=[], why={}, path=path)
    with open(path, "r", encoding="latin-1") as f:
        lines = [l.rstrip("\r\n") for l in f]

    mode = None
    report = None
    cur_member = None
    cur_osec = None
    cur_piece = None
    pending_out = None
    pending_in = None

    for i, line in enumerate(lines):
        s = line.strip()
        if i == 0:
            mp["tool"] = s

        # ---- parte finale: "Linker script and memory map" -------------------
        if mode == "memmap":
            if not s:
                pending_out = pending_in = None
                continue
            if line[0] != " " and line[0] != "\t":
                cur_piece = None
                pending_in = None
                if s.startswith(("LOAD ", "OUTPUT(", "START GROUP", "END GROUP")):
                    cur_osec = None
                    pending_out = None
                    continue
                m = RE_OUT_FULL.match(line)
                if m:
                    cur_osec = _new_osec(mp, m.group(1), m.group(2), m.group(3), m.group(4))
                    pending_out = None
                elif len(s.split()) == 1:
                    pending_out = s
                    cur_osec = None
                else:
                    cur_osec = None
                    pending_out = None
                continue
            if pending_out is not None:
                m = RE_CONT.match(line)
                if m and not (m.group(3) or "").startswith(DIRECTIVES):
                    cur_osec = _new_osec(mp, pending_out, m.group(1), m.group(2), m.group(3))
                    pending_out = None
                    continue
                pending_out = None
            if line.startswith(" ") and not line.startswith("  "):
                m = RE_FILL.match(line)
                if m:
                    if cur_osec is not None:
                        cur_osec["pieces"].append(dict(name="*fill*", addr=int(m.group(1), 16),
                                                       size=int(m.group(2), 16), module="", fill=True, syms=[]))
                    cur_piece = None
                    pending_in = None
                    continue
                m = RE_IN_FULL.match(line)
                if m and not m.group(1).startswith("*"):
                    cur_piece = _new_piece(cur_osec, m.group(1), m.group(2), m.group(3), m.group(4))
                    pending_in = None
                    continue
                toks = s.split()
                if len(toks) == 1 and not toks[0].startswith("*") and "(" not in toks[0]:
                    pending_in = toks[0]
                else:
                    pending_in = None
                cur_piece = None
                continue
            if pending_in is not None:
                m = RE_CONT.match(line)
                if m and m.group(3) and not m.group(3).startswith(DIRECTIVES):
                    cur_piece = _new_piece(cur_osec, pending_in, m.group(1), m.group(2), m.group(3))
                    pending_in = None
                    continue
                pending_in = None
            m = RE_SYM.match(line)
            if m and cur_piece is not None and not m.group(2).lower().startswith("0x"):
                name = m.group(2)
                if ".o:" in name or ".obj:" in name:        # forma "percorso.o:simbolo"
                    name = name.rsplit(":", 1)[1]
                if name and not LOCAL_LABEL_RE.search(name):
                    cur_piece["syms"].append((int(m.group(1), 16), name))
            continue

        # ---- intestazioni che cambiano modalità ------------------------------
        if s == "Command:":
            mode = "cmd"
            continue
        if s.startswith("Archive member included"):
            mode = "arch"
            cur_member = None
            continue
        if s.startswith("Linker script and memory map"):
            mode = "memmap"
            continue
        if s == "Memory Configuration":
            mode = "memcfg"
            continue
        if s.startswith("External Symbols in Program Memory (by address)"):
            mode = "psyms"
            continue
        if s.startswith(("External Symbols", "Dynamic Memory Usage", "Selected CodeGuard",
                         "CodeGuard ", "Memory Usage Report", "Allocating common symbols",
                         "Discarded input sections", "Cross Reference Table")):
            mode = None
            continue
        m = RE_REPORT.match(s)
        if m:
            report = dict(origin=int(m.group(2), 16), length=int(m.group(3), 16), kind=None, rows=[])
            mp["reports"][m.group(1)] = report
            mode = "report"
            continue
        m = re.match(r"^Default (Code|Data|Scalar) Model:\s*(\S+)", s)
        if m:
            mp["models"][m.group(1).lower()] = m.group(2)
            mode = None
            continue

        # ---- contenuto per modalità ------------------------------------------
        if mode == "cmd":
            if not s:
                mode = None
                continue
            opt = s[:-1].strip() if s.endswith("\\") else s
            mp["command"].append(opt)
            m = re.match(r"^-p(\w+)$", opt)
            if m:
                mp["device"] = m.group(1)
        elif mode == "arch":
            if not s:
                continue
            m = RE_ARCH_MEMBER.match(line) if line[0] not in " \t" else None
            if m:
                cur_member = norm_path(m.group(1)).lower()
                rest = m.group(2).strip()
            else:
                rest = s
            if rest and cur_member:
                w = RE_ARCH_WHY.match(rest)
                if w:
                    mp["why"].setdefault(cur_member, (norm_path(w.group(1)), w.group(2)))
        elif mode == "report":
            if "length (PC units)" in s:
                report["kind"] = "program"
            elif "alignment gaps" in s:
                report["kind"] = "data"
            else:
                t = RE_TOTAL.search(s)
                if t:
                    mp["totals"][t.group(1)] = int(t.group(3))
                    mode = None
                    continue
                m = RE_REPORT_ROW.match(s)
                if m:
                    report["rows"].append((m.group(1), int(m.group(2), 16), int(m.group(3), 0),
                                           int(m.group(5))))
        elif mode == "psyms":
            m = RE_EXT_SYM.match(line)
            if m:
                mp["ext_syms"][m.group(2)] = int(m.group(1), 16)
        elif mode == "memcfg":
            m = RE_MEMCFG.match(s)
            if m and m.group(1) != "*default*":
                mp["regions"].append(dict(name=m.group(1), org=int(m.group(2), 16),
                                          len=int(m.group(3), 16), attrs=m.group(4).strip()))
    return mp


def _new_osec(mp, name, addr, size, rest):
    o = dict(name=name, addr=int(addr, 16), size=int(size, 16), lma=None, pieces=[])
    m = RE_LOADADDR.search(rest or "")
    if m:
        o["lma"] = int(m.group(1), 16)
    mp["osecs"].append(o)
    return o


def _new_piece(osec, name, addr, size, module):
    if osec is None:
        return None
    p = dict(name=name, addr=int(addr, 16), size=int(size, 16), module=norm_path(module), fill=False, syms=[])
    osec["pieces"].append(p)
    return p


# ----------------------------------------------------------------------------
# Moduli (file oggetto / membri di libreria)
# ----------------------------------------------------------------------------
class Modules:
    LINKER = "(linker)"

    def __init__(self, why):
        self.by_key = {}
        self.list = []
        self.why = why

    def get(self, raw):
        raw = raw or self.LINKER
        key = raw.lower()
        if key in self.by_key:
            return self.by_key[key]
        m = re.match(r"^(.*\.a)\(([^()]+)\)$", raw)
        if m:
            lib = os.path.basename(m.group(1))
            name = "%s(%s)" % (lib, m.group(2))
            kind = "lib"
        elif "/" not in raw and not re.search(r"\.(o|obj)$", raw, re.I):
            lib, name, kind = "", raw, "linker"       # jump_table, default_isr, data_init, ...
        elif raw.startswith("/CW/"):
            lib, name, kind = "", raw, "linker"
        else:
            lib, name, kind = "", os.path.basename(raw), "app"
        why = self.why.get(key)
        mod = dict(idx=len(self.list), key=key, full=raw, name=name, lib=lib, kind=kind,
                   wsym=why[1] if why else "", wref=_short_ref(why[0]) if why else "",
                   bytes=0, bycat=collections.Counter())
        self.by_key[key] = mod
        self.list.append(mod)
        return mod

    def disambiguate(self):
        seen = collections.defaultdict(list)
        for m in self.list:
            seen[m["name"]].append(m)
        for name, mods in seen.items():
            if len(mods) > 1:
                for m in mods:
                    parts = m["full"].split("/")
                    if len(parts) >= 2 and m["kind"] == "app":
                        m["name"] = "/".join(parts[-2:])


def _short_ref(ref):
    if not ref:
        return ""                                   # radice del link
    m = re.match(r"^(.*\.a)\(([^()]+)\)$", ref)
    if m:
        return "%s(%s)" % (os.path.basename(m.group(1)), m.group(2))
    return os.path.basename(ref)


# ----------------------------------------------------------------------------
# Costruzione del modello
# ----------------------------------------------------------------------------
def classify_regions(mp, flash_force, ram_force):
    regs = []
    for r in mp["regions"]:
        name, low = r["name"], r["name"].lower()
        pos, neg, negate = set(), set(), False
        for ch in r["attrs"]:
            if ch == "!":
                negate = True
            elif ch.isspace():
                negate = False
            else:
                (neg if negate else pos).add(ch)
        rep = mp["reports"].get(name)
        if low in ram_force:
            kind = "ram"
        elif low in flash_force:
            kind = "program"
        elif rep and rep["kind"] == "program":
            kind = "program"
        elif rep and rep["kind"] == "data":
            kind = "ram"
        elif "x" in pos:
            kind = "program"
        elif "x" in neg:
            kind = "ram"
        elif low == "reset":
            kind = "reset"
        elif low in ("ivt", "aivt"):
            kind = "ivt"
        elif re.match(r"^F[A-Z0-9_]+$", name) and r["len"] <= 8:
            kind = "config"
        elif low in RAM_REGION_NAMES:
            kind = "ram"
        else:
            kind = "unknown"
        regs.append(dict(name=name, org=r["org"], len=r["len"], end=r["org"] + r["len"], kind=kind, attrs=r["attrs"]))
    return regs


def categorize(sec_name, piece_name, mod_kind, region_kind, is_exec, fill):
    n = piece_name or sec_name
    if fill:
        return CAT["pad"]
    if region_kind == "config" or n.startswith(("__F", ".config")) or sec_name.startswith(("__F", ".config")):
        return CAT["config"]
    if sec_name.startswith(".reset") or region_kind == "reset":
        return CAT["startup"]
    if n.startswith((".ivt", ".aivt")) or sec_name.startswith((".ivt", ".aivt")) or region_kind == "ivt":
        return CAT["ivt"]
    if n.startswith(".dinit") or sec_name == ".dinit":
        return CAT["dinit"]
    if n.startswith((".init", ".user_init")):
        return CAT["startup"]
    if n.startswith(".isr"):
        return CAT["isr"]
    if n.startswith((".const", ".rodata", ".boot_const", ".secure_const")) or sec_name.startswith(".const") \
            or "psv" in n.lower() or is_exec is False:
        return CAT["const"]
    if mod_kind in ("lib", "linker"):
        return CAT["code_lib"]
    return CAT["code_app"]


def build_model(mp, elf, hexw, args):
    diag = []           # (livello, testo nelle tre lingue)   livello: info | warn

    def note(lvl, key, **kw):
        diag.append((lvl, tr(key, **kw)))

    # ---- regioni ------------------------------------------------------------
    flash_force = {x.lower() for x in args.flash_region}
    ram_force = {x.lower() for x in args.ram_region}
    regions = classify_regions(mp, flash_force, ram_force)
    if not regions:
        note("warn", "d_no_memcfg")

    # ---- sezioni di output in flash ------------------------------------------
    prog_rows = [(n, a, l) for rep in mp["reports"].values() if rep["kind"] == "program" for (n, a, l, _b) in rep["rows"]]
    data_rows = {(n, a) for rep in mp["reports"].values() if rep["kind"] == "data" for (n, a, _l, _b) in rep["rows"]}
    prog_set = {(n, a) for (n, a, _l) in prog_rows}

    # controllo del rapporto byte / unità PC (1.5 su dsPIC33C/E/F e PIC24; 1 su dsPIC33A)
    for rep in mp["reports"].values():
        if rep["kind"] == "program":
            big = [(l, b) for (_n, _a, l, b) in rep["rows"] if l >= 16]
            if big and all(abs(b / l - 1.0) < 0.05 for l, b in big):
                note("warn", "d_pc_bytes")
            break

    sections = []       # dict(name, vma, lma, size, exec, osec, elf_idx)
    elf_ram = []
    elf_sec_to_sec = {}
    opb = 2
    if elf:
        osec_by_key = {}
        for o in mp["osecs"]:
            if o["size"] > 0:
                osec_by_key.setdefault((o["name"], o["addr"]), o)
        loads = [g for g in elf.segments if g["type"] == 1 and g["filesz"] > 0]
        # calibrazione: quanti ottetti nel file per unità PC (2 su pic30)
        votes = collections.Counter()
        for s in elf.sections:
            o = osec_by_key.get((s["name"], s["addr"]))
            if o and s["type"] == Elf.SHT_PROGBITS and s["flags"] & Elf.SHF_ALLOC and o["size"]:
                votes[round(s["size"] / o["size"], 2)] += 1
        if votes:
            ratio = votes.most_common(1)[0][0]
            if ratio in (1.0, 2.0):
                opb = int(ratio)
            else:
                note("warn", "d_elf_ratio", ratio="%.2f" % ratio)
        else:
            note("warn", "d_elf_nomatch")
        for s in elf.sections:
            if s["type"] != Elf.SHT_PROGBITS or not (s["flags"] & Elf.SHF_ALLOC) or (s["flags"] & Elf.SHF_WRITE) or s["size"] == 0:
                continue
            vma = s["addr"]
            if (s["name"], vma) in data_rows and (s["name"], vma) not in prog_set:
                elf_ram.append(s["name"])
                continue
            lma = vma
            for g in loads:
                if g["offset"] <= s["offset"] < g["offset"] + g["filesz"]:
                    d = (s["offset"] - g["offset"]) // opb
                    if g["vaddr"] + d == vma:
                        lma = g["paddr"] + d
                    break
            o = osec_by_key.get((s["name"], vma))
            if o and o["lma"] is not None and o["lma"] != lma:
                note("info", "d_lma_diff", name=s["name"], elf=hx6(lma), map=hx6(o["lma"]))
            sec = dict(name=s["name"], vma=vma, lma=lma, size=s["size"] // opb,
                       exec=bool(s["flags"] & Elf.SHF_EXEC), osec=o, elf_idx=s["idx"])
            elf_sec_to_sec[s["idx"]] = sec
            sections.append(sec)
        if elf_ram:
            uniq = sorted(set(elf_ram))
            note("warn", "d_elf_ram", n=len(elf_ram), names=", ".join(uniq[:6]) + (" ..." if len(uniq) > 6 else ""))
        elf_keys = {(x["name"], x["lma"]) for x in sections}
        missing = [(n, a) for (n, a, _l) in prog_rows if (n, a) not in elf_keys]
        if missing:
            note("warn", "d_elf_missing", n=len(missing), name=missing[0][0], addr="0x%X" % missing[0][1])
    else:
        note("info", "d_no_elf")
        small_regions = [r for r in regions if r["kind"] in ("reset", "ivt", "config")]
        skipped = []
        for o in mp["osecs"]:
            if o["size"] == 0:
                continue
            name, addr, size = o["name"], o["addr"], o["size"]
            lma = None
            if o["lma"] is not None:
                lma = o["lma"]
            elif (name, addr) in prog_set:
                lma = addr
            else:
                for (n, a, l) in prog_rows:      # .const mostrata all'indirizzo PSV (bit 15 a 1)
                    if n == name and l == size and addr >= 0x8000 and (a & 0x7FFF) == (addr & 0x7FFF):
                        lma = a
                        break
            if lma is None:
                if (name, addr) in data_rows or DEBUG_SECTION_RE.match(name):
                    continue
                if any(r["org"] <= addr and addr + size <= r["end"] for r in small_regions):
                    lma = addr
                else:
                    skipped.append(name)
                    continue
            sections.append(dict(name=name, vma=addr, lma=lma, size=size, exec=None, osec=o, elf_idx=None))
        if skipped:
            uniq = sorted(set(skipped))
            note("info", "d_skipped", names=", ".join(uniq[:8]) + (" ..." if len(uniq) > 8 else ""))

    # ---- regioni sconosciute: flash se contengono sezioni flash o parole dell'HEX ---
    for r in regions:
        if r["kind"] != "unknown":
            continue
        has_sec = any(r["org"] <= s["lma"] < r["end"] for s in sections)
        has_hex = False
        if hexw and r["len"] <= 0x100000:
            has_hex = any(r["org"] <= a < r["end"] and v != 0xFFFFFF for a, v in hexw.items())
        if has_hex:
            r["kind"] = "program"
            note("info", "d_region_flash_hex", name=r["name"])
        elif has_sec:
            r["kind"] = "program"
            note("info", "d_region_flash_sec", name=r["name"])
        else:
            note("warn", "d_region_unknown", name=r["name"], org="0x%X" % r["org"], len="0x%X" % r["len"])

    flash_regions = [r for r in regions if r["kind"] in ("program", "reset", "ivt", "config")]
    main_regions = [r for r in flash_regions if r["org"] < 0x800000]
    if args.flash_end:
        flash_end = args.flash_end
    elif main_regions:
        flash_end = max(r["end"] for r in main_regions)
        flash_end = (flash_end + PAGE - 1) // PAGE * PAGE
    else:
        flash_end = max([s["lma"] + s["size"] for s in sections if s["lma"] < 0x800000] or [0x2C000])
        flash_end = (flash_end + PAGE - 1) // PAGE * PAGE
        regions.append(dict(name="flash", org=0, len=flash_end, end=flash_end, kind="program", attrs=""))
    nwords = flash_end // 2

    outside = [s for s in sections if s["lma"] >= flash_end]
    sections = sorted([s for s in sections if s["lma"] < flash_end], key=lambda s: (s["lma"], -s["size"]))
    for i, s in enumerate(sections):
        s["idx"] = i

    # ---- esito di ogni sezione di output del .map: flash (contata), ram, debug, other
    for o in mp["osecs"]:
        if (o["name"], o["addr"]) in data_rows:
            o["cls"] = "ram"
        elif DEBUG_SECTION_RE.match(o["name"]):
            o["cls"] = "debug"
        else:
            o["cls"] = "other"
    for s in sections + outside:
        if s["osec"] is not None:
            s["osec"]["cls"] = "flash"
    live = [o for o in mp["osecs"] if o["size"] > 0]
    note("info", "d_excluded", nram=sum(1 for o in live if o["cls"] == "ram"),
         ram=sum(o["size"] for o in live if o["cls"] == "ram"),
         ndbg=sum(1 for o in live if o["cls"] in ("debug", "other")))

    # ---- mappa parola -> regione ---------------------------------------------
    KCODE = {"program": 1, "reset": 2, "ivt": 3, "config": 4}
    rk = bytearray(nwords)
    rix = array.array("h", [-1]) * nwords
    order = sorted(range(len(regions)), key=lambda i: -regions[i]["len"])      # le piccole sovrascrivono le grandi
    for i in order:
        r = regions[i]
        if r["kind"] not in KCODE:
            continue
        for w in range(max(0, r["org"] // 2), min(nwords, (r["end"] + 1) // 2)):
            rk[w] = KCODE[r["kind"]]
            rix[w] = i
    KNAME = {v: k for k, v in KCODE.items()}

    def region_kind_at(addr):
        w = addr // 2
        return KNAME.get(rk[w]) if 0 <= w < nwords else None

    # ---- foglie: (sezione, parte, modulo) e proprietà delle parole -------------
    mods = Modules(mp["why"])
    names = []
    name_idx = {}

    def nid(s):
        if s not in name_idx:
            name_idx[s] = len(names)
            names.append(s)
        return name_idx[s]

    # etichette locali tipo ".handle": danno un nome ai blocchi che il .map non elenca
    sec_labels = {}
    if elf:
        for y in elf.symbols:
            if y["type"] == 0 and y["bind"] == 0 and y["name"].startswith(".") and not LOCAL_LABEL_RE.search(y["name"]):
                sec_labels.setdefault((y["shndx"], y["value"]), y["name"])

    leaves = []         # dict(sec, mod, name, cat, addr, size)
    own = array.array("l", [G_FREE]) * nwords
    overlap_words = 0

    def add_leaf(sec, a0, a1, pname, module, fill=False):
        nonlocal overlap_words
        a0, a1 = max(a0, sec["lma"]), min(a1, sec["lma"] + sec["size"], flash_end)
        if a1 <= a0:
            return
        if not pname and sec["elf_idx"] is not None:
            pname = sec_labels.get((sec["elf_idx"], a0 - (sec["lma"] - sec["vma"])), "")
        mod = mods.get(module)
        cat = categorize(sec["name"], pname, mod["kind"], region_kind_at(a0), sec["exec"], fill)
        li = len(leaves)
        leaves.append(dict(sec=sec["idx"], mod=mod["idx"], name=nid(pname or sec["name"]), cat=cat, addr=a0, size=a1 - a0,
                           reg=rix[a0 // 2] if a0 // 2 < nwords else -1))
        for w in range(a0 // 2, (a1 + 1) // 2):
            if own[w] < 0:
                own[w] = li
            else:
                overlap_words += 1

    for sec in sections:
        o = sec["osec"]
        delta = sec["lma"] - sec["vma"]
        sec["delta"] = delta
        cur = sec["lma"]
        end = sec["lma"] + sec["size"]
        pieces = sorted((p for p in (o["pieces"] if o else []) if p["size"] > 0), key=lambda p: p["addr"])
        for p in pieces:
            a0, a1 = p["addr"] + delta, p["addr"] + delta + p["size"]
            if a1 <= sec["lma"] or a0 >= end:
                continue
            if a0 > cur:
                add_leaf(sec, cur, a0, "", "")
            add_leaf(sec, max(a0, cur), a1, p["name"], p["module"], p["fill"])
            cur = max(cur, a1)
        if cur < end:
            add_leaf(sec, cur, end, "", "")
    mods.disambiguate()
    if overlap_words:
        note("info", "d_overlap", n=overlap_words)

    # ---- HEX -------------------------------------------------------------------
    hp = bytearray(nwords)      # 1 = parola con contenuto (diversa da 0xFFFFFF)
    hex_outside = []
    if hexw is not None:
        for a, v in hexw.items():
            if v == 0xFFFFFF:
                continue
            w = a // 2
            if w < nwords:
                hp[w] = 1
            else:
                hex_outside.append(a)
        # Pagine "tutte a 0xFF": se, fuori dalle sezioni del .map, una pagina contiene solo
        # parole 0x00FFFF (0xFFFF di dato, byte alto a zero) è un riempimento, non contenuto:
        # va mostrata come vuota e non come "solo nell'HEX".
        ff_pages = ff_words = 0
        ff_vals = collections.Counter()
        for p0 in range(0, flash_end, PAGE):
            ws = [w for w in range(p0 // 2, min(nwords, (p0 + PAGE) // 2)) if own[w] == G_FREE and hp[w]]
            if ws and all(ff_like(hexw.get(w * 2, 0xFFFFFF)) for w in ws):
                for w in ws:
                    hp[w] = 0
                    ff_vals[hexw.get(w * 2, 0xFFFFFF)] += 1
                ff_pages += 1
                ff_words += len(ws)
        if ff_pages:
            note("info", "d_ffpages", pages=ff_pages, bytes=ff_words * 3, val=hx6(ff_vals.most_common(1)[0][0]))
        for w in range(nwords):
            if own[w] == G_FREE and hp[w]:
                own[w] = {3: G_HEX_IVT, 4: G_HEX_CFG, 2: G_HEX_RESET}.get(rk[w], G_HEXONLY)
    for w in range(nwords):
        if own[w] == G_FREE:
            k = rk[w]
            if k == 0:
                own[w] = G_UNMAPPED
            elif k != 1:
                own[w] = G_RESERVED

    # ---- run (intervalli omogenei) ------------------------------------------------
    runs = []           # [addr, len, cat, leaf]
    w = 0
    while w < nwords:
        v = own[w]
        e = w + 1
        while e < nwords and own[e] == v:
            e += 1
        cat = leaves[v]["cat"] if v >= 0 else GAP_CAT[v]
        runs.append([w * 2, (e - w) * 2, cat, v if v >= 0 else -1])
        w = e

    # ---- statistiche ------------------------------------------------------------
    cat_words = collections.Counter()
    for s in sections:
        s["used"] = 0
        s["blank"] = 0
    for a, l, c, lf in runs:
        cat_words[c] += l // 2
        if lf >= 0:
            m = mods.list[leaves[lf]["mod"]]
            m["bytes"] += b3(l)
            m["bycat"][c] += b3(l)
            s = sections[leaves[lf]["sec"]]
            s["used"] += l
            if hexw is not None:
                s["blank"] += sum(1 for ww in range(a // 2, (a + l) // 2) if not hp[ww]) * 2

    for r in regions:
        r["used"] = r["free"] = r["maxfree"] = 0
    for a, l, c, lf in runs:
        # un run può attraversare più regioni solo se è un buco: spezzalo
        ww, wend = a // 2, (a + l) // 2
        while ww < wend:
            ri = rix[ww]
            e = ww + 1
            while e < wend and rix[e] == ri:
                e += 1
            if ri >= 0:
                r = regions[ri]
                if c in USED_CATS:
                    r["used"] += (e - ww) * 2
                else:
                    r["free"] += (e - ww) * 2
                    r["maxfree"] = max(r["maxfree"], (e - ww) * 2)
            ww = e

    free_pages = 0
    for p0 in range(0, flash_end, PAGE):
        if all(own[ww] == G_FREE for ww in range(p0 // 2, min(nwords, (p0 + PAGE) // 2))):
            free_pages += 1

    holes = [(a, l) for a, l, c, lf in runs if c == CAT["free"]]

    # ---- simboli ------------------------------------------------------------------
    symbols, sym_notes = build_symbols(mp, elf, sections, elf_sec_to_sec, leaves, own)
    diag.extend(sym_notes)

    # ---- layout in ordine di indirizzo ----------------------------------------------
    layout = build_layout(sections, runs, regions, rix, leaves)

    # ---- verifica HEX ------------------------------------------------------------------
    if hexw is not None:
        hexonly_runs = [(a, l) for a, l, c, lf in runs if c == CAT["hexonly"]]
        vals = collections.Counter(hexw[a2] for a, l in hexonly_runs for a2 in range(a, a + l, 2) if a2 in hexw)
        blank_in_sec = sum(s["blank"] for s in sections)
        hexonly_bytes = sum(l for a, l in hexonly_runs) // 2 * 3
        if hexonly_bytes:
            top = ", ".join("%s x%d" % (hx6(v), n) for v, n in vals.most_common(3))
            note("warn", "d_hexonly", bytes=hexonly_bytes, vals=top)
        if blank_in_sec:
            note("info", "d_blank", bytes=b3(blank_in_sec))
        if hex_outside:
            note("info", "d_hex_outside", n=len(hex_outside), a=hx6(min(hex_outside)), b=hx6(max(hex_outside)))
    else:
        note("info", "d_no_hex")
    if outside:
        note("info", "d_outside_secs", list=", ".join("%s@0x%X" % (s["name"], s["lma"]) for s in outside[:6]))

    # ---- confronto con il totale del linker -------------------------------------------
    prog_used = sum(r["used"] for r in regions if r["kind"] == "program")
    prog_size = sum(r["len"] for r in regions if r["kind"] == "program" and r["org"] < flash_end)
    linker_total = mp["totals"].get("program")
    if linker_total is not None:
        mine = sum(b3(l) for a, l, c, lf in runs if lf >= 0 and rk[a // 2] == 1)
        if abs(mine - linker_total) <= max(8, linker_total * 0.002):
            note("info", "d_check_ok", linker=linker_total, mine=mine)
        else:
            note("warn", "d_check_bad", linker=linker_total, mine=mine, diff=mine - linker_total)

    totals = dict(
        flash=nwords * 3, flash_end=flash_end,
        used=sum(cat_words[c] for c in USED_CATS) * 3,
        free=cat_words[CAT["free"]] * 3,
        reserved=cat_words[CAT["reserved"]] * 3,
        unmapped=cat_words[CAT["unmapped"]] * 3,
        prog_size=b3(prog_size), prog_used=b3(prog_used),
        maxfree=b3(max([l for a, l in holes] or [0])),
        free_pages=free_pages, page=PAGE,
        linker_total=linker_total,
    )

    model = dict(
        mp=mp, regions=regions, sections=sections, leaves=leaves, runs=runs, names=names,
        mods=mods.list, symbols=symbols, layout=layout, totals=totals, cat_words=cat_words,
        hp=hp, diag=diag, has_elf=bool(elf), has_hex=hexw is not None,
    )
    return model


def build_symbols(mp, elf, sections, elf_sec_to_sec, leaves, own):
    notes = []
    cands = []          # (addr, name, st_size, type, bind, sec)
    if elf:
        dropped = 0
        for s in elf.symbols:
            sec = elf_sec_to_sec.get(s["shndx"])
            if sec is None or "idx" not in sec or not s["name"]:
                continue
            t, bind, name = s["type"], s["bind"], s["name"]
            if t not in (0, 1, 2):            # NOTYPE, OBJECT, FUNC
                continue
            if LOCAL_LABEL_RE.search(name):
                continue
            if t == 0 and bind == 0 and not name.startswith("_"):
                continue                      # etichette locali dell'assembler dentro le funzioni
            v = s["value"]
            if sec["vma"] <= v < sec["vma"] + sec["size"]:
                addr = v + sec["delta"]
            elif sec["lma"] <= v < sec["lma"] + sec["size"]:
                addr = v
            else:
                dropped += 1
                continue
            cands.append((addr, name, s["size"], {1: "O", 2: "F"}.get(t, "-"), bind, sec))
        if dropped:
            notes.append(("info", tr("d_sym_dropped", n=dropped)))
        if not cands:
            notes.append(("warn", tr("d_sym_none")))
    if not cands:
        for sec in sections:
            o = sec["osec"]
            if not o:
                continue
            for p in o["pieces"]:
                for a, name in p["syms"]:
                    cands.append((a + sec["delta"], name, 0, "-", 1, sec))

    # confini: indirizzi distinti dei simboli + fine di ogni foglia
    by_addr = collections.defaultdict(list)
    for c in cands:
        by_addr[c[0]].append(c)
    addrs = sorted(by_addr)

    def leaf_end(addr):
        w = addr // 2
        if 0 <= w < len(own) and own[w] >= 0:
            lf = leaves[own[w]]
            return lf["addr"] + lf["size"], own[w]
        return None, -1

    gaps = {}
    for i, a in enumerate(addrs):
        end, lf = leaf_end(a)
        if end is None:
            continue
        nxt = addrs[i + 1] if i + 1 < len(addrs) else end
        gaps[a] = (min(nxt, end) - a if nxt > a else end - a, lf)

    # calibrazione dell'unità di st_size (unità PC su XC16; per sicurezza si verifica)
    k = None
    sized = [(c[2], gaps[c[0]][0]) for c in cands if c[2] > 0 and c[0] in gaps and gaps[c[0]][0] > 0]
    if sized:
        for cand_k in (1, 2):
            ok = sum(1 for sz, g in sized if sz / cand_k <= g) / len(sized)
            if ok >= 0.9:
                k = cand_k
                break
        if k is None:
            notes.append(("warn", tr("d_sym_badsize")))
        elif k != 1:
            notes.append(("info", tr("d_sym_octets", k=str(k))))

    out = []
    for a in addrs:
        if a not in gaps:
            continue
        gap, lf = gaps[a]
        group = sorted(by_addr[a], key=lambda c: (c[2] == 0, {1: 0, 2: 1, 0: 2}.get(c[4], 3), len(c[1])))
        addr, name, st_size, typ, bind, sec = group[0]
        est = True
        size = gap
        if k and st_size > 0:
            decl = st_size // k
            decl += decl & 1
            if decl <= gap:
                size, est = decl, False
        if size <= 0:
            continue
        leaf = leaves[lf]
        aliases = [c[1] for c in group[1:] if c[1] != name]
        out.append(dict(addr=addr, size=size, name=name, type=typ, local=(bind == 0), est=est,
                        cat=leaf["cat"], mod=leaf["mod"], sec=leaf["sec"], aliases=aliases))
    return out, notes


def build_layout(sections, runs, regions, rix, leaves):
    """Righe in ordine di indirizzo: sezioni (con le famiglie di micro-sezioni raggruppate) e buchi."""
    def family(name):
        for pre in (".ivt.", ".aivt.", ".config_", "__F"):
            if name.startswith(pre):
                return pre
        return None

    blocks = []
    for s in sections:
        fam = family(s["name"])
        if fam and blocks and blocks[-1].get("fam") == fam and s["lma"] - blocks[-1]["end"] <= 0x100:
            b = blocks[-1]
            b["end"] = max(b["end"], s["lma"] + s["size"])
            b["used"] += s["used"]
            b["blank"] += s["blank"]
            b["n"] += 1
            b["secs"].append(s["idx"])
            continue
        blocks.append(dict(fam=fam, name=s["name"], start=s["lma"], end=s["lma"] + s["size"], used=s["used"],
                           blank=s["blank"], n=1, secs=[s["idx"]], cat=None))
    sec_cats = collections.defaultdict(collections.Counter)
    for lf in leaves:
        sec_cats[lf["sec"]][lf["cat"]] += lf["size"]
    for b in blocks:
        if b["n"] > 1:
            b["name"] = b["fam"] + "*"
        cats = collections.Counter()
        for si in b["secs"]:
            cats.update(sec_cats[si])
        b["cat"] = cats.most_common(1)[0][0] if cats else CAT["config"]

    def region_at(addr):
        ri = rix[addr // 2] if addr // 2 < len(rix) else -1
        if ri < 0:
            return "", False
        return regions[ri]["name"], regions[ri]["kind"] == "config"

    grouped = [b for b in blocks if b["n"] > 1]
    events = [(b["start"], 0, b) for b in blocks] + [(a, 1, (a, l, c)) for a, l, c, lf in runs if lf < 0]
    rows = []
    for start, kind, obj in sorted(events, key=lambda e: (e[0], e[1])):
        reg, rcfg = region_at(start)
        if kind == 0:
            rows.append(dict(t="sec", name=obj["name"], n=obj["n"], start=obj["start"], end=obj["end"],
                             bytes=b3(obj["used"]), blank=b3(obj["blank"]), cat=obj["cat"], region=reg, rcfg=rcfg))
        else:
            a, l, c = obj
            if c == CAT["unmapped"] and l < 0x20:
                continue
            if any(b["start"] <= a and a + l <= b["end"] for b in grouped):
                continue            # buchi interni a una famiglia raggruppata
            rows.append(dict(t="gap", name="", n=1, start=a, end=a + l, bytes=b3(l), blank=0, cat=c, region=reg, rcfg=rcfg))
    return rows


# ----------------------------------------------------------------------------
# Output: console
# ----------------------------------------------------------------------------
# ----------------------------------------------------------------------------
# Raggruppamenti
# ----------------------------------------------------------------------------
GROUP_MODES = ("macro", "cat", "origin", "folder", "section", "region")
MACRO_OF_CAT = {"code_app": "m_code", "code_lib": "m_code", "isr": "m_code", "const": "m_data",
                "dinit": "m_init", "startup": "m_init", "ivt": "m_vec", "config": "m_vec",
                "pad": "m_pad", "hexonly": "m_hex"}
GAP_USED_CATS = ("hexonly", "ivt", "config", "startup")     # categorie di blocchi presenti solo nell'HEX
RE_BUILD_OBJ = re.compile(r"(?:^|/)build/[^/]+/(?:production|debug)/(.*)$", re.I)
RE_EXT_OBJ = re.compile(r"^_ext/(-?\d+)/")
RE_MCHP_LIB = re.compile(r"^lib(?:c|c99|m|q|dsp|fx|pic30|dspic\w*|p\d\w*|pic24\w*)[-_.]", re.I)
RE_MCHP_PATH = re.compile(r"microchip|/xc16|/xc-dsc", re.I)


def java_hash(text):
    """String.hashCode() di Java: MPLAB X nomina _ext/<abs(hash)>/ la cartella degli oggetti
    dei sorgenti che stanno fuori dal progetto."""
    h = 0
    for ch in text:
        h = (31 * h + ord(ch)) & 0xFFFFFFFF
    return h - (1 << 32) if h >= 1 << 31 else h


def find_project_configs(start_dirs):
    found = []
    for d in start_dirs:
        d = os.path.abspath(d)
        for _ in range(7):
            c = os.path.join(d, "nbproject", "configurations.xml")
            if os.path.isfile(c) and c not in found:
                found.append(c)
                break
            parent = os.path.dirname(d)
            if parent == d:
                break
            d = parent
    return found


def load_project_dirs(config_files):
    """{'<abs(hash)>': cartella} dalle voci itemPath di nbproject/configurations.xml."""
    out = {}
    for cfg in config_files:
        try:
            tree = ET.parse(cfg)
        except Exception:
            continue
        for el in tree.iter("itemPath"):
            if el.text:
                d = os.path.dirname(el.text.strip().replace("\\", "/"))
                out[str(abs(java_hash(d)))] = d
    return out


def load_rules(path):
    try:
        with open(path, encoding="utf-8") as f:
            data = json.load(f)
    except (OSError, ValueError) as e:
        die("e_rules", path=path, err=str(e))
    groups = data.get("groups") if isinstance(data, dict) else data
    if not isinstance(groups, list):
        die("e_rules", path=path, err='{"groups": [...]}')
    rules = []
    for i, g in enumerate(groups):
        if not isinstance(g, dict) or not isinstance(g.get("name"), str):
            die("e_rules", path=path, err="#%d: name?" % (i + 1))
        conds = {}
        for k, v in g.items():
            if k == "name":
                continue
            if k not in ("module", "library", "section"):
                die("e_rules", path=path, err="#%d: %s? (module, library, section)" % (i + 1, k))
            pats = [v] if isinstance(v, str) else v
            if not isinstance(pats, list) or not all(isinstance(x, str) for x in pats):
                die("e_rules", path=path, err="#%d: %s" % (i + 1, k))
            conds[k] = [x.replace("\\", "/").lower() for x in pats]
        if not conds:
            die("e_rules", path=path, err="#%d: module / library / section?" % (i + 1))
        rules.append((g["name"], conds))
    return rules


def _folder_of(mod, projdirs, unresolved):
    """Cartella sorgente di un oggetto applicativo, dal percorso nel .map."""
    p = mod["full"].replace("\\", "/")
    m = RE_BUILD_OBJ.search(p)
    rest = m.group(1) if m else p
    e = RE_EXT_OBJ.match(rest)
    if e:
        n = e.group(1).lstrip("-")
        d = projdirs.get(n)
        if d is None:
            unresolved.add(n)
            return "_ext/" + n
    else:
        d = os.path.dirname(rest)
    d = re.sub(r"^(?:\.\./|\./)+", "", d + "/").rstrip("/") if d else ""
    return d


def _origin_of(mod):
    if mod["kind"] == "app":
        return "o_app"
    if mod["kind"] == "linker":
        return "o_lnk"
    if RE_MCHP_LIB.match(mod["lib"]) or RE_MCHP_PATH.search(mod["full"]):
        return "o_mchp"
    return "o_3rd"


def _section_family(name):
    for pre in (".ivt.", ".aivt."):
        if name.startswith(pre):
            return pre + "*"
    if name.startswith(("__F", ".config_")):
        return None                              # config word
    return name


def assign_groups(M, projdirs, rules, rules_path=""):
    """Per ogni modalità di raggruppamento: elenco dei gruppi e gruppo di ogni foglia."""
    unresolved = set()
    leaves, mods, secs, names, regions = M["leaves"], M["mods"], M["sections"], M["names"], M["regions"]
    folder_of_mod = {}
    for m in mods:
        if m["kind"] == "app":
            f = _folder_of(m, projdirs, unresolved)
            folder_of_mod[m["idx"]] = f
            m["src"] = (f + "/" if f else "") + os.path.basename(m["full"])
        else:
            m["src"] = m["name"]
    modes = list(GROUP_MODES) + (["rules"] if rules else [])
    out = {}
    rule_hits = rule_miss = 0
    for mode in modes:
        keys, labels, index = [], [], {}

        def gid(key, label):
            if key not in index:
                index[key] = len(keys)
                keys.append(key)
                labels.append(label)
            return index[key]

        def special(msg_key):
            return gid(mode + ":" + msg_key, tr("grp_" + msg_key))

        leaf_g = []
        for lf in leaves:
            mod = mods[lf["mod"]]
            cid = CAT_IDS[lf["cat"]]
            if mode == "macro":
                g = special(MACRO_OF_CAT.get(cid, "m_code"))
            elif mode == "cat":
                g = gid("cat:" + cid, tr("cat_" + cid))
            elif mode == "origin":
                g = special(_origin_of(mod))
            elif mode == "folder":
                if mod["kind"] == "lib":
                    g = gid("folder:lib:" + mod["lib"].lower(), mod["lib"])
                elif mod["kind"] == "linker":
                    g = special("o_lnk")
                else:
                    f = folder_of_mod[mod["idx"]]
                    g = gid("folder:" + f.lower(), f) if f else special("root")
            elif mode == "section":
                fam = _section_family(secs[lf["sec"]]["name"])
                g = gid("section:" + fam, fam) if fam else special("cfg")
            elif mode == "region":
                r = regions[lf["reg"]] if lf["reg"] >= 0 else None
                if r is None:
                    g = gid("region:-", "-")
                elif r["kind"] == "config":
                    g = special("cfg")
                else:
                    g = gid("region:" + r["name"], r["name"])
            else:                                # rules
                texts = {"module": [mod["full"].replace("\\", "/").lower(), mod["src"].lower()],
                         "library": [mod["lib"].lower()] if mod["lib"] else [],
                         "section": [secs[lf["sec"]]["name"].lower(), names[lf["name"]].lower()]}
                hit = None
                for rname, conds in rules:
                    if all(any(fnmatch.fnmatchcase(t, pat) for pat in pats for t in texts[k])
                           for k, pats in conds.items()):
                        hit = rname
                        break
                if hit is None:
                    rule_miss += 1
                    g = special("other")
                else:
                    rule_hits += 1
                    g = gid("rules:" + hit, hit)
            leaf_g.append(g)
        gap = {}
        for cid in GAP_USED_CATS:
            c = CAT[cid]
            if mode == "macro":
                gap[c] = special(MACRO_OF_CAT[cid])
            elif mode == "cat":
                gap[c] = gid("cat:" + cid, tr("cat_" + cid))
            else:
                gap[c] = special("m_hex")
        out[mode] = dict(keys=keys, labels=labels, leaf=leaf_g, gap=gap)
    notes = []
    if unresolved:
        u = sorted(unresolved)
        notes.append(("warn", tr("d_ext_unresolved", n=len(u), list=", ".join(u[:5]) + (" ..." if len(u) > 5 else ""))))
    if rules:
        notes.append(("info", tr("d_rules", path=os.path.basename(rules_path), n=len(rules), hit=rule_hits, miss=rule_miss)))
    return out, notes


def collect(M, leaf_id, gap_id=None):
    """Somma i run della flash per identificativo: {id: dict(pc, bytes, ranges, start, reg)}."""
    acc = collections.OrderedDict()
    regions = M["regions"]
    for a, l, c, lf in M["runs"]:
        if lf >= 0:
            k = leaf_id[lf]
        elif gap_id is not None and c in gap_id:
            k = gap_id[c]
        else:
            continue
        if k is None or k < 0:
            continue
        e = acc.get(k)
        if e is None:
            reg = ""
            if lf >= 0 and M["leaves"][lf]["reg"] >= 0:
                reg = regions[M["leaves"][lf]["reg"]]["name"]
            e = acc[k] = dict(pc=0, ranges=[], start=a, reg=reg)
        e["pc"] += l
        rg = e["ranges"]
        if rg and rg[-1][0] + rg[-1][1] == a:
            rg[-1][1] += l
        else:
            rg.append([a, l])
    for e in acc.values():
        e["bytes"] = b3(e["pc"])
    return acc


# ----------------------------------------------------------------------------
# Confronto tra due build
# ----------------------------------------------------------------------------
COMPARE_LEVELS = ("macro", "cat", "module", "section", "origin", "folder", "region")
RE_TEMP_OBJ = re.compile(r"^cc[0-9a-z]{6}(?:\.[0-9a-f]+)?\.o(?:bj)?$", re.I)
RE_SYM_SUFFIX = re.compile(r"\.\d+$")


def _module_keys(M):
    base_count = collections.Counter(os.path.basename(m["full"]).lower() for m in M["mods"] if m["kind"] == "app")
    keys = {}
    for m in M["mods"]:
        if m["kind"] == "lib":
            k = "lib:" + m["name"].lower()
        elif m["kind"] == "linker":
            k = "lnk:" + m["name"].lower()
        else:
            base = os.path.basename(m["full"]).lower()
            if RE_TEMP_OBJ.match(base):
                k = None                         # nome temporaneo: abbinamento per simboli
            elif base_count[base] > 1:
                k = "app:" + m.get("src", base).lower()
            else:
                k = "app:" + base
        keys[m["idx"]] = k
    return keys


def _module_symbols(M):
    out = collections.defaultdict(set)
    for sym in M["symbols"]:
        out[sym["mod"]].add(RE_SYM_SUFFIX.sub("", sym["name"]))
    return out


def match_modules(MA, MB, agg_a, agg_b):
    """Coppie (modulo vecchio, modulo nuovo, come): prima per nome, poi per somiglianza dei simboli."""
    ka, kb = _module_keys(MA), _module_keys(MB)
    by_key_b = {}
    for mi in agg_b:
        if kb[mi]:
            by_key_b.setdefault(kb[mi], mi)
    pairs, used_b, left_a = [], set(), []
    for mi in agg_a:
        b = by_key_b.get(ka[mi]) if ka[mi] else None
        if b is not None and b not in used_b:
            pairs.append((mi, b, "name"))
            used_b.add(b)
        else:
            left_a.append(mi)
    left_b = [mi for mi in agg_b if mi not in used_b]
    sa, sb = _module_symbols(MA), _module_symbols(MB)
    cand = []
    for a in left_a:
        for b in left_b:
            A, B = sa.get(a), sb.get(b)
            if not A or not B:
                continue
            inter = len(A & B)
            if inter and inter / len(A | B) >= 0.5:
                cand.append((inter / len(A | B), inter, a, b))
    cand.sort(reverse=True)
    ua, ub = set(), set()
    for _j, _n, a, b in cand:
        if a not in ua and b not in ub:
            pairs.append((a, b, "symbols"))
            ua.add(a)
            ub.add(b)
    pairs += [(a, None, "") for a in left_a if a not in ua]
    pairs += [(None, b, "") for b in left_b if b not in ub]
    return pairs


def _level_ids(M, level):
    if level == "module":
        return [lf["mod"] for lf in M["leaves"]], None
    G = M["groups"][level]
    return G["leaf"], G["gap"]


def _side(e):
    if e is None:
        return None
    return dict(bytes=e["bytes"], start=e["start"], reg=e["reg"], ranges=e["ranges"])


def compare_level(MA, MB, level):
    la, ga = _level_ids(MA, level)
    lb, gb = _level_ids(MB, level)
    agg_a, agg_b = collect(MA, la, ga), collect(MB, lb, gb)
    if level == "module":
        pairs = match_modules(MA, MB, agg_a, agg_b)
        name_a = lambda i: MA["mods"][i]["name"]
        name_b = lambda i: MB["mods"][i]["name"]
    else:
        keys_a, keys_b = MA["groups"][level]["keys"], MB["groups"][level]["keys"]
        by_key_b = {keys_b[g]: g for g in agg_b}
        pairs, used = [], set()
        for g in agg_a:
            b = by_key_b.get(keys_a[g])
            pairs.append((g, b, "name" if b is not None else ""))
            if b is not None:
                used.add(b)
        pairs += [(None, g, "") for g in agg_b if g not in used]
        name_a = lambda i: MA["groups"][level]["labels"][i]
        name_b = lambda i: MB["groups"][level]["labels"][i]
    items, item_a, item_b = [], {}, {}
    for a, b, how in pairs:
        la_ = name_a(a) if a is not None else None
        lb_ = name_b(b) if b is not None else None
        it = dict(label=lb_ if lb_ is not None else la_, alt=la_ if (how == "symbols" and la_ != lb_) else None,
                  a=_side(agg_a.get(a)) if a is not None else None, b=_side(agg_b.get(b)) if b is not None else None,
                  how=how)
        if a is not None:
            item_a[a] = len(items)
        if b is not None:
            item_b[b] = len(items)
        items.append(it)
    _compare_status(items)
    leaf_a = [item_a.get(x, -1) if x is not None else -1 for x in la]
    leaf_b = [item_b.get(x, -1) if x is not None else -1 for x in lb]
    gap_a = {str(c): item_a.get(g, -1) for c, g in (ga or {}).items()}
    gap_b = {str(c): item_b.get(g, -1) for c, g in (gb or {}).items()}
    return dict(items=items, leafA=leaf_a, leafB=leaf_b, gapA=gap_a, gapB=gap_b)


def _compare_status(items):
    for it in items:
        a, b = it["a"], it["b"]
        if a is None:
            it["st"] = "new"
        elif b is None:
            it["st"] = "gone"
        elif b["bytes"] > a["bytes"]:
            it["st"] = "grow"
        elif b["bytes"] < a["bytes"]:
            it["st"] = "shrink"
        else:
            it["st"] = "same"
    # posizione: "traslato" se nella nuova build ha lo stesso predecessore e la stessa regione
    # (cioè è stato solo spinto da chi lo precede), altrimenti "riallocato"
    common = [it for it in items if it["a"] and it["b"]]
    prev_a, prev_b = {}, {}
    for key, prev in (("a", prev_a), ("b", prev_b)):
        last = None
        for it in sorted(common, key=lambda x: x[key]["start"]):
            prev[id(it)] = id(last) if last is not None else None
            last = it
    for it in items:
        if not (it["a"] and it["b"]):
            it["pos"] = ""
        elif it["a"]["start"] == it["b"]["start"]:
            it["pos"] = "same"
        elif prev_a[id(it)] == prev_b[id(it)] and it["a"]["reg"] == it["b"]["reg"]:
            it["pos"] = "shift"
        else:
            it["pos"] = "moved"


def build_compare(MA, MB):
    levels = list(COMPARE_LEVELS) + (["rules"] if "rules" in MA["groups"] and "rules" in MB["groups"] else [])
    data = {lv: compare_level(MA, MB, lv) for lv in levels}
    notes = []
    mods = data["module"]["items"]
    by_sym = [it for it in mods if it["how"] == "symbols"]
    if by_sym:
        notes.append(("info", tr("d_cmp_sym", n=len(by_sym), list=", ".join(
            "%s -> %s" % (it["alt"], it["label"]) for it in by_sym[:4]) + (" ..." if len(by_sym) > 4 else ""))))
    only_a = sum(1 for it in mods if it["st"] == "gone")
    only_b = sum(1 for it in mods if it["st"] == "new")
    if only_a or only_b:
        notes.append(("info", tr("d_cmp_unmatched", a=only_a, b=only_b)))
    if MA["mp"]["device"] != MB["mp"]["device"] or MA["totals"]["flash"] != MB["totals"]["flash"]:
        notes.append(("info", tr("d_cmp_device", a=device_name(MA["mp"]["device"]) or "?", fa=MA["totals"]["flash"],
                                 b=device_name(MB["mp"]["device"]) or "?", fb=MB["totals"]["flash"])))
    return levels, data, notes


def _lbl(x):
    return x[LANG] if isinstance(x, dict) else x


def print_compare(MA, MB, name_a, name_b, data, top):
    L = loc
    bw = L("bytes_word")
    TA, TB = MA["totals"], MB["totals"]
    sg = lambda n: ("+" if n > 0 else "") + fmt_int(n)
    print()
    print(L("c_cmp_title", a=name_a, b=name_b))
    print("-" * 78)
    print("%-28s %12s %12s %12s" % ("", L("c_old"), L("c_new"), "delta"))
    for key, label in (("flash", "c_total"), ("used", "c_used"), ("free", "c_free"), ("maxfree", "c_maxfree")):
        print("%-28s %12s %12s %12s" % (L(label) + " (" + bw + ")", fmt_int(TA[key]), fmt_int(TB[key]), sg(TB[key] - TA[key])))
    print()
    print("%-44s %11s %11s %10s" % (L("c_macro"), L("c_old"), L("c_new"), "delta"))
    for it in sorted(data["macro"]["items"], key=lambda x: -((x["b"] or x["a"])["bytes"])):
        a = it["a"]["bytes"] if it["a"] else 0
        b = it["b"]["bytes"] if it["b"] else 0
        print("%-44s %11s %11s %10s" % (_lbl(it["label"])[:44], fmt_int(a), fmt_int(b), sg(b - a)))
    mods = data["module"]["items"]
    changed = [it for it in mods if it["st"] != "same" or it["pos"] == "moved"]
    changed.sort(key=lambda it: -abs((it["b"]["bytes"] if it["b"] else 0) - (it["a"]["bytes"] if it["a"] else 0)))
    print()
    print("%-40s %10s %10s %9s  %-11s %s" % (L("c_cmp_mods"), L("c_old"), L("c_new"), "delta", "", ""))
    if not changed:
        print("  " + L("c_cmp_none"))
    for it in changed[:top]:
        a = it["a"]["bytes"] if it["a"] else 0
        b = it["b"]["bytes"] if it["b"] else 0
        print("%-40s %10s %10s %9s  %-11s %s" % (_lbl(it["label"])[:40], fmt_int(a) if it["a"] else "-", fmt_int(b) if it["b"] else "-",
                                               sg(b - a), L("st_" + it["st"]), L("pos_" + it["pos"]) if it["pos"] else ""))
    cnt = collections.Counter(it["st"] for it in mods)
    pcnt = collections.Counter(it["pos"] for it in mods)
    print()
    print(L("c_cmp_summary", new=cnt["new"], gone=cnt["gone"], grow=cnt["grow"], shrink=cnt["shrink"], same=cnt["same"],
            moved=pcnt["moved"], shift=pcnt["shift"], psame=pcnt["same"]))
    print()


def export_compare(MA, MB, files_a, files_b, levels, data, notes):
    def side(M, files):
        T = M["totals"]
        return dict(device=device_name(M["mp"]["device"]), tool=M["mp"]["tool"], files=files, flashEnd=T["flash_end"],
                    totals=dict(flash=T["flash"], used=T["used"], free=T["free"], maxfree=T["maxfree"]),
                    runs=M["runs"], leafMod=[lf["mod"] for lf in M["leaves"]], leafSec=[lf["sec"] for lf in M["leaves"]],
                    modNames=[m["name"] for m in M["mods"]], secNames=[x["name"] for x in M["sections"]],
                    warn=[t for lvl, t in M["diag"] if lvl == "warn"])
    fe = max(MA["totals"]["flash_end"], MB["totals"]["flash_end"])
    rows = (fe + PAGE - 1) // PAGE
    return dict(meta=dict(version=VERSION, lang=LANG, generated=datetime.datetime.now().strftime("%Y-%m-%d %H:%M"),
                          rowSpan=0x800 if rows <= 180 else (0x1000 if rows <= 360 else 0x2000), page=PAGE),
                cats=[dict(id=cid, label=tr("cat_" + cid)) for cid in CAT_IDS],
                A=side(MA, files_a), B=side(MB, files_b), levelOrder=levels, levels=data,
                notes=[dict(level=l, text=t) for l, t in notes])


def write_compare_html(path, data):
    css = HTML_TEMPLATE.split("<style>", 1)[1].split("</style>", 1)[0]
    payload = json.dumps(data, separators=(",", ":"), ensure_ascii=False).replace("</", "<\\/")
    page = COMPARE_TEMPLATE.replace("/*__CSS__*/", css).replace("/*__DATA__*/null", payload) \
        .replace("__LANG__", data["meta"]["lang"])
    with open(path, "w", encoding="utf-8") as f:
        f.write(page)


def _console_mod(m):
    if m["kind"] == "lib":
        return "%s [%s]" % (re.sub(r"^.*\(|\)$", "", m["name"]), m["lib"])
    return m["name"]


def print_explain(M, pattern):
    """Elenca, per i moduli il cui nome contiene 'pattern', ogni sezione di input del .map
    e dice se e' stata contata come flash oppure esclusa (RAM, debug, non caricata)."""
    pat = pattern.replace("\\", "/").lower()
    by_mod = collections.OrderedDict()
    for o in M["mp"]["osecs"]:
        for p in o["pieces"]:
            if p["size"] and not p["fill"] and pat in p["module"].lower():
                by_mod.setdefault(p["module"], []).append((o, p))
    if not by_mod:
        print(loc("x_none", pat=pattern))
        return
    rep_bytes = {m["key"]: m["bytes"] for m in M["mods"]}
    cols = loc("x_cols").split("|")
    for module, items in by_mod.items():
        print()
        print(loc("x_title", name=module))
        print(MSG["x_hdr"][0].format(a=cols[0], b=cols[1], c=cols[2], d=cols[3], e=cols[4], f=cols[5], g=cols[6]))
        pc = ram = ndbg = 0
        for o, p in sorted(items, key=lambda x: ({"flash": 0, "ram": 1}.get(x[0]["cls"], 2), x[1]["addr"])):
            cls = o["cls"]
            fl = fmt_int(b3(p["size"])) if cls == "flash" else ""
            rm = fmt_int(p["size"]) if cls == "ram" else ""
            pcs = fmt_int(p["size"]) if cls == "flash" else ""
            if cls == "flash":
                pc += p["size"]
            elif cls == "ram":
                ram += p["size"]
            else:
                ndbg += 1
            print(MSG["x_hdr"][0].format(a="0x%06X" % p["addr"], b=o["name"][:26], c=p["name"][:30], d=pcs, e=fl, f=rm,
                                         g=loc("x_" + (cls if cls in ("flash", "ram", "debug") else "other"))))
        print(loc("x_total", flash=b3(pc), pc=pc, rep=rep_bytes.get(module.lower(), 0), ram=ram, ndbg=ndbg))
    print()


def device_name(p):
    if not p:
        return ""
    if p.startswith("33") or p.startswith("30"):
        return "dsPIC" + p
    if p.startswith("24"):
        return "PIC" + p
    return p


def page_pct(nbytes, lang=None):
    """Dimensione come percentuale di una pagina di erase (100% = una pagina intera)."""
    v = 100.0 * nbytes / b3(PAGE)
    return (Pct(v).fmt(lang or LANG) if v < 100 else fmt_int(round(v), lang) + "%")


def print_summary(M, top):
    T = M["totals"]
    mp = M["mp"]
    L = loc
    pc = lambda n, d: Pct(100.0 * n / d if d else 0).fmt(LANG)
    bw = L("bytes_word")
    print()
    print(L("c_title", dev=device_name(mp["device"]) or L("c_unknown_dev"), tool=mp["tool"] or L("c_unknown_tool")))
    print("-" * 78)
    print("%-17s %10s %s   (0x000000-0x%06X, %s %s)" % (L("c_total"), fmt_int(T["flash"]), bw, T["flash_end"],
                                                      fmt_int(T["flash"] // 3), L("c_words")))
    print("%-17s %10s %s   %6s" % (L("c_used"), fmt_int(T["used"]), bw, pc(T["used"], T["flash"])))
    print("%-17s %10s %s   %6s   (%s)" % (L("c_free"), fmt_int(T["free"]), bw, pc(T["free"], T["flash"]),
                                         L("c_free_d", max=T["maxfree"], pages=T["free_pages"], page="%X" % T["page"])))
    print("%-17s %10s %s   (%s)" % (L("c_reserved"), fmt_int(T["reserved"]), bw, L("c_reserved_d")))
    print()
    print("%-32s %12s %9s %9s" % (L("c_cat"), bw, L("c_pflash"), L("c_ppage")))
    for i, cid in enumerate(CAT_IDS):
        n = M["cat_words"][i] * 3
        if n and cid != "unmapped":
            print("%-32s %12s %9s %9s" % (L("cat_" + cid), fmt_int(n), pc(n, T["flash"]), page_pct(n)))
    print()
    print("%-54s %12s %9s %9s" % (L("c_mods"), bw, L("c_pused"), L("c_ppage")))
    for m in sorted(M["mods"], key=lambda m: -m["bytes"])[:top]:
        if m["bytes"]:
            print("%-54s %12s %9s %9s" % (_console_mod(m)[:54], fmt_int(m["bytes"]), pc(m["bytes"], max(1, T["used"])),
                                          page_pct(m["bytes"])))
    print()
    print("%-36s %-8s %12s %9s  %s" % (L("c_syms"), L("c_addr"), bw, L("c_ppage"), L("c_module")))
    for s in sorted(M["symbols"], key=lambda s: -s["size"])[:top]:
        print("%-36s 0x%06X %11s%s %9s  %s" % (s["name"][:36], s["addr"], fmt_int(b3(s["size"])), "~" if s["est"] else " ",
                                               page_pct(b3(s["size"])), _console_mod(M["mods"][s["mod"]])[:40]))
    if M.get("groups"):
        G = M["groups"]["macro"]
        agg = collect(M, G["leaf"], G["gap"])
        print()
        print("%-44s %12s %9s %9s" % (L("c_macro"), bw, L("c_pused"), L("c_ppage")))
        for gi, e in sorted(agg.items(), key=lambda kv: -kv[1]["bytes"]):
            print("%-44s %12s %9s %9s" % (G["labels"][gi][LANG][:44], fmt_int(e["bytes"]), pc(e["bytes"], max(1, T["used"])),
                                          page_pct(e["bytes"])))
    warns = [t for lvl, t in M["diag"] if lvl == "warn"]
    if warns:
        print()
        print(L("c_warn"))
        for t in warns:
            print("  ! " + t[LANG])
    print()


# ----------------------------------------------------------------------------
# Output: HTML
# ----------------------------------------------------------------------------
def export_data(M, files):
    T = M["totals"]
    mp = M["mp"]
    hp = M["hp"]
    hex_runs = []
    if M["has_hex"]:
        w, n = 0, len(hp)
        while w < n:
            if hp[w]:
                e = w + 1
                while e < n and hp[e]:
                    e += 1
                hex_runs.append([w * 2, (e - w) * 2])
                w = e
            else:
                w += 1
    rows = (T["flash_end"] + PAGE - 1) // PAGE
    row_span = 0x800 if rows <= 180 else (0x1000 if rows <= 360 else 0x2000)
    code_cats = [CAT[c] for c in ("code_app", "code_lib", "isr", "startup")]
    return dict(
        meta=dict(device=device_name(mp["device"]), tool=mp["tool"], files=files, version=VERSION, lang=LANG,
                  generated=datetime.datetime.now().strftime("%Y-%m-%d %H:%M"),
                  flashEnd=T["flash_end"], rowSpan=row_span, page=T["page"],
                  hasElf=M["has_elf"], hasHex=M["has_hex"], models=mp["models"],
                  options=[o for o in mp["command"]
                           if (o.startswith("--") and "=" not in o) or o.startswith(("--heap", "--stack", "--fill"))]),
        totals=T,
        cats=[dict(id=cid, label=tr("cat_" + cid), bytes=M["cat_words"][i] * 3) for i, cid in enumerate(CAT_IDS)],
        regions=[dict(name=r["name"], org=r["org"], len=r["len"], kind=r["kind"], used=b3(r.get("used", 0)),
                      free=b3(r.get("free", 0)), maxfree=b3(r.get("maxfree", 0)), size=b3(r["len"]))
                 for r in M["regions"] if r["kind"] in ("program", "reset", "ivt", "config") and r["org"] < T["flash_end"]],
        secs=[[s["name"], s["lma"], s["size"]] for s in M["sections"]],
        names=M["names"],
        leaves=[[l["sec"], l["mod"], l["name"], l["addr"], l["size"]] for l in M["leaves"]],
        runs=M["runs"],
        mods=[dict(i=m["idx"], name=m["name"], full=m["full"], lib=m["lib"], kind=m["kind"],
                   wsym=m["wsym"], wref=m["wref"], bytes=m["bytes"],
                   code=sum(m["bycat"][c] for c in code_cats), const=m["bycat"][CAT["const"]],
                   other=m["bytes"] - sum(m["bycat"][c] for c in code_cats) - m["bycat"][CAT["const"]])
              for m in M["mods"] if m["bytes"]],
        syms=[[s["addr"], s["size"], s["name"], s["cat"], s["mod"], 1 if s["est"] else 0, s["type"],
               1 if s["local"] else 0, ", ".join(s["aliases"])] for s in M["symbols"]],
        layout=M["layout"],
        hexRuns=hex_runs,
        diag=[dict(level=l, text=t) for l, t in M["diag"]],
        groups=dict(modes=list(M["groups"].keys()),
                    data={k: dict(labels=g["labels"], leaf=g["leaf"], gap={str(c): v for c, v in g["gap"].items()})
                          for k, g in M["groups"].items()}) if M.get("groups") else None,
    )


def write_html(path, data):
    payload = json.dumps(data, separators=(",", ":"), ensure_ascii=False).replace("</", "<\\/")
    page = HTML_TEMPLATE.replace("/*__DATA__*/null", payload) \
        .replace("__TITLE__", "Flash map " + (data["meta"]["device"] or "")) \
        .replace("__LANG__", data["meta"]["lang"])
    with open(path, "w", encoding="utf-8") as f:
        f.write(page)


HTML_TEMPLATE = r"""<!doctype html>
<html lang="__LANG__">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>__TITLE__</title>
<style>
:root{
  color-scheme: light;
  --page:#f9f9f9; --surface:#ffffff; --ink:#191919; --ink2:#666666; --line:#e7e7e7; --axis:#c2c2c2;
  --ring:rgba(11,11,11,.10); --wash:rgba(11,11,11,.04);
  --c0:#257de0; --c1:#f47230; --c2:#00b894; --c3:#f2a600; --c4:#ee7fac; --c5:#008a17; --c6:#6a4ce2; --c7:#ec4647;
  --c8:#9a9a9a; --c9:#eeeeee; --c10:#d4d4d4; --c11:#4a4a4a; --c12:#f9f9f9;
  --warn:#b45309;
}
@media (prefers-color-scheme: dark){
  :root{
    color-scheme: dark;
    --page:#0b0b0b; --surface:#191919; --ink:#efefef; --ink2:#9c9c9c; --line:#303030; --axis:#474747;
    --ring:rgba(255,255,255,.10); --wash:rgba(255,255,255,.05);
    --c0:#338ced; --c1:#e76624; --c2:#00a888; --c3:#d28e05; --c4:#e24d8b; --c5:#0aac23; --c6:#9887ef; --c7:#eb6263;
    --c8:#777777; --c9:#262626; --c10:#3a3a3a; --c11:#c9c9c9; --c12:#0b0b0b;
    --warn:#fbb315;
  }
}
*{box-sizing:border-box}
body{margin:0;background:var(--page);color:var(--ink);font:14px/1.45 system-ui,-apple-system,"Segoe UI",sans-serif}
.wrap{max-width:1240px;margin:0 auto;padding:20px 16px 60px}
.top{display:flex;justify-content:space-between;align-items:flex-start;gap:16px;flex-wrap:wrap}
h1{font-size:22px;margin:0 0 2px}
h2{font-size:16px;margin:0 0 10px}
.sub{color:var(--ink2);font-size:13px}
.mono,td.a,td.n,th.n{font-family:ui-monospace,SFMono-Regular,Consolas,"Liberation Mono",monospace}
.ctrls{display:flex;gap:8px;flex:none;flex-wrap:wrap}
.langs{display:flex;border:1px solid var(--axis);border-radius:6px;overflow:hidden;flex:none}
.langs button{border:0;border-radius:0;background:var(--surface);color:var(--ink2);padding:4px 10px;font-size:12px;font-weight:600;letter-spacing:.03em}
.langs button+button{border-left:1px solid var(--axis)}
.langs button[aria-pressed=true]{background:var(--ink);color:var(--surface)}
nav{display:flex;flex-wrap:wrap;gap:6px 14px;margin:12px 0 16px;font-size:13px}
nav a{color:var(--ink2);text-decoration:none;border-bottom:1px solid var(--axis)}
nav a:hover{color:var(--ink)}
section{background:var(--surface);border:1px solid var(--ring);border-radius:10px;padding:16px;margin:0 0 16px}
.kpis{display:grid;grid-template-columns:repeat(auto-fit,minmax(180px,1fr));gap:12px;margin:0 0 16px}
.kpi{background:var(--surface);border:1px solid var(--ring);border-radius:10px;padding:12px 14px}
.kpi .l{color:var(--ink2);font-size:12px}
.kpi .v{font-size:24px;font-weight:600;margin:2px 0}
.kpi .d{color:var(--ink2);font-size:12px}
.bar{display:flex;gap:2px;height:26px;border-radius:4px;overflow:hidden;margin:4px 0 12px}
.bar div{min-width:2px;height:100%}
.sw{display:inline-block;width:11px;height:11px;border-radius:3px;margin-right:7px;vertical-align:-1px;border:1px solid var(--ring)}
.hx{background-image:repeating-linear-gradient(45deg,var(--c11) 0 2px,var(--c9) 2px 5px)}
table{border-collapse:collapse;width:100%;font-size:13px}
th,td{text-align:left;padding:5px 8px;border-bottom:1px solid var(--line);vertical-align:top}
th{color:var(--ink2);font-weight:500;font-size:12px;white-space:nowrap;position:sticky;top:0;background:var(--surface)}
th.s{cursor:pointer;user-select:none}
th.s:hover{color:var(--ink)}
td.n,th.n{text-align:right;white-space:nowrap;font-variant-numeric:tabular-nums}
td.a{white-space:nowrap}
td.w{word-break:break-all}
tr.click{cursor:pointer}
tr.click:hover td{background:var(--wash)}
tr.gap td{color:var(--ink2)}
tr.member td{font-size:12px;color:var(--ink2)}
tr.member td:first-child{padding-left:30px}
.tw{display:inline-block;width:14px;color:var(--ink2)}
.scroll{max-height:560px;overflow:auto;border:1px solid var(--line);border-radius:6px}
.scroll table th{box-shadow:0 1px 0 var(--line)}
.tools{display:flex;flex-wrap:wrap;gap:10px;align-items:center;margin:0 0 10px;font-size:13px;color:var(--ink2)}
input[type=search],select,button{font:inherit;color:var(--ink);background:var(--surface);border:1px solid var(--axis);border-radius:6px;padding:4px 8px}
button{cursor:pointer}
input[type=search]{min-width:240px}
.legend{display:flex;flex-wrap:wrap;gap:4px 16px;font-size:12px;color:var(--ink2);margin:0 0 10px}
#mapbox{position:relative;overflow-x:auto}
#map{display:block;cursor:crosshair}
#tip{position:fixed;z-index:10;pointer-events:none;display:none;max-width:420px;background:var(--surface);color:var(--ink);
  border:1px solid var(--axis);border-radius:8px;padding:8px 10px;font-size:12px;box-shadow:0 6px 24px rgba(0,0,0,.18)}
#tip b{font-weight:600}
#tip .k{color:var(--ink2)}
#selbar{display:none;align-items:center;gap:10px;margin:0 0 10px;padding:6px 10px;border:1px solid var(--axis);border-radius:6px;font-size:13px}
.diag li{margin:0 0 4px}
.diag li.warn{color:var(--warn)}
.small{font-size:12px;color:var(--ink2);font-weight:400}
.note{font-size:12px;color:var(--ink2);margin:-4px 0 10px}
.pill{display:inline-block;font-size:11px;color:var(--ink2);border:1px solid var(--line);border-radius:10px;padding:0 6px;margin-left:6px}
</style>
</head>
<body>
<div class="wrap">
  <div class="top">
    <div><h1 id="title"></h1><div class="sub" id="subtitle"></div></div>
    <div class="ctrls">
      <div class="langs" id="units" role="group" aria-label="Unit">
        <button data-u="b" data-t="bytes" data-tt="u_tb"></button><button data-u="w" data-t="u_words" data-tt="u_tw"></button>
      </div>
      <div class="langs" id="langs" role="group" aria-label="Language">
        <button data-l="it" title="Italiano">IT</button><button data-l="en" title="English">EN</button><button data-l="de" title="Deutsch">DE</button>
      </div>
    </div>
  </div>
  <nav>
    <a href="#s-over" data-t="nav_over"></a><a href="#s-groups" data-t="nav_groups"></a><a href="#s-map" data-t="nav_map"></a>
    <a href="#s-layout" data-t="nav_layout"></a><a href="#s-mods" data-t="nav_mods"></a><a href="#s-syms" data-t="nav_syms"></a>
    <a href="#s-regs" data-t="nav_regs"></a><a href="#s-diag" data-t="nav_diag"></a>
  </nav>
  <div class="kpis" id="kpis"></div>

  <section id="s-over">
    <h2 data-t="h_over"></h2>
    <div class="bar" id="obar"></div>
    <table id="cattab"></table>
  </section>

  <section id="s-groups">
    <h2 data-t="h_groups"></h2>
    <div class="tools">
      <label><span data-t="group_by"></span> <select id="gmode"></select></label>
      <label><input type="checkbox" id="gcolor"> <span data-t="group_color"></span></label>
      <span id="gcount"></span>
    </div>
    <div class="note" data-t="groups_note"></div>
    <div class="scroll"><table id="grptab"></table></div>
  </section>

  <section id="s-map">
    <h2 data-t="h_map"></h2>
    <div class="tools">
      <label><span data-t="row_a"></span> <select id="rowspan"></select> <span data-t="row_b"></span></label>
      <span data-t="map_help"></span>
    </div>
    <div class="legend" id="legend"></div>
    <div id="selbar"><span id="seltxt"></span><button id="selclr" data-t="sel_clear"></button></div>
    <div id="mapbox"><canvas id="map"></canvas></div>
  </section>

  <section id="s-layout">
    <h2 data-t="h_layout"></h2>
    <div class="note" data-t="layout_note"></div>
    <div class="scroll"><table id="laytab"></table></div>
  </section>

  <section id="s-mods">
    <h2><span data-t="h_mods"></span> <span class="small" data-t="mods_sub"></span></h2>
    <div class="tools"><input type="search" id="modq" data-tp="mod_ph"><span id="modn"></span></div>
    <div class="scroll"><table id="modtab"></table></div>
  </section>

  <section id="s-syms">
    <h2><span data-t="h_syms"></span> <span class="small" data-t="syms_sub"></span></h2>
    <div class="tools"><input type="search" id="symq" data-tp="sym_ph">
      <label><input type="checkbox" id="symapp"> <span data-t="only_app"></span></label><span id="symn"></span></div>
    <div class="scroll"><table id="symtab"></table></div>
    <div class="small" style="margin-top:8px" data-t="est_note"></div>
  </section>

  <section id="s-regs">
    <h2 data-t="h_regs"></h2>
    <table id="regtab"></table>
  </section>

  <section id="s-diag">
    <h2 data-t="h_diag"></h2>
    <ul class="diag" id="diag"></ul>
    <div class="small" id="opts"></div>
  </section>
</div>
<div id="tip"></div>

<script>
const D = /*__DATA__*/null;

/* ---------- testi dell'interfaccia: italiano, inglese, tedesco ---------- */
const UI = {
it: {
  title: "Mappa flash {0}", generated: "generato il {0}", bytes: "byte",
  nav_groups: "Gruppi", h_groups: "Raggruppamenti", group_by: "Raggruppa per", group_color: "colora la mappa per gruppo",
  groups_note: "Clic su un gruppo per evidenziarlo nella mappa e vedere i moduli che contiene; clic su un modulo per evidenziare solo la sua parte.",
  gm_macro: "Macro (tipo di contenuto)", gm_cat: "Categoria", gm_origin: "Origine", gm_folder: "Cartella sorgente",
  gm_section: "Sezione di output", gm_region: "Regione di memoria", gm_rules: "Regole da file",
  c_group: "Gruppo", c_nmods: "moduli", groups_count: "{0} gruppi", other_groups: "Altri gruppi", sel_group: "Gruppo {0}",
  nav_over: "Occupazione", nav_map: "Mappa", nav_layout: "Layout", nav_mods: "Moduli", nav_syms: "Simboli", nav_regs: "Regioni", nav_diag: "Diagnostica",
  k_total: "Flash totale", k_total_d: "{0} · fino a {1}", u_words: "parole",
  u_tb: "Byte reali di flash: 3 per istruzione", u_tw: "Parole da 24 bit: 1 per istruzione (2 unità PC)", k_used: "Occupata", k_free: "Libera",
  k_maxfree: "Buco libero più grande", k_maxfree_d: "{0} pagine da {1} istruzioni del tutto libere",
  k_hex: "Programmato nell'HEX", k_hex_d: "parole con contenuto diverso da 0xFF",
  h_over: "Occupazione dell'intera flash", c_cat: "Categoria", c_bytes: "byte", c_pflash: "% flash", c_pused: "% occupato",
  c_ppage: "% pagina", c_npages: "pagine", sel_pages: "{0} di una pagina · {1} pagine toccate",
  tt_ppage: "Dimensione rispetto a una pagina di erase ({0} unità PC = {1} parole = {2} byte): 100% è una pagina intera",
  tt_npages: "Pagine di erase in cui l'elemento ha almeno una parola",
  h_map: "Mappa della flash", row_a: "Una riga =", row_b: "indirizzi PC", one_page: "(una pagina)",
  map_help: "Passa il mouse per il dettaglio, clic per evidenziare un simbolo o un blocco.",
  sel_clear: "Togli evidenziazione", sel_blocks: "in {0} blocchi", sel_from: "da {0}", sel_block: "Blocco {0}", sel_module: "Modulo {0}",
  tip_section: "Sezione", tip_block: "Blocco", tip_module: "Modulo", tip_symbol: "Simbolo", tip_range: "da {0} a {1}",
  tip_hex: "HEX:", tip_prog: "programmata", tip_blank: "vuota (0xFF)",
  h_layout: "Layout in ordine di indirizzo", layout_note: "Sezioni di output e buchi tra una e l'altra. Clic su una riga per evidenziarla nella mappa.",
  c_start: "Inizio", c_end: "Fine", c_section: "Sezione", c_region: "Regione", c_blank: "vuoto nell'HEX", n_sections: "{0} sezioni", reg_config: "config word",
  h_mods: "Moduli", mods_sub: "(file oggetto e membri di libreria)", mod_ph: "Filtra per nome o libreria", mods_count: "{0} moduli · {1} {2}",
  c_module: "Modulo", c_origin: "Origine", c_code: "codice", c_const: "costanti", c_other: "altro", c_why: "Richiamato da (simbolo ← chi lo usa)",
  kind_app: "applicazione", kind_lib: "libreria", kind_linker: "linker", link_root: "(radice del link)",
  h_syms: "Simboli", syms_sub: "(funzioni e tabelle)", sym_ph: "Filtra per nome o modulo", only_app: "solo applicazione", syms_count: "{0} simboli · {1} {2}",
  c_symbol: "Simbolo", c_addr: "Indirizzo", c_type: "Tipo", ty_F: "funzione", ty_O: "dato", ty_static: "static", alias: "alias",
  est_note: "~ = dimensione stimata dalla distanza dal simbolo successivo (il simbolo non dichiara la propria dimensione).",
  show_all: "Mostra tutte le {0} righe",
  h_regs: "Regioni di memoria flash", c_kind: "Tipo", c_usedb: "occupati", c_freeb: "liberi", c_maxfree: "buco più grande",
  rk_program: "programma", rk_reset: "reset", rk_ivt: "vector table", rk_config: "config word", cfg_group: "{0} config word ({1} … {2})",
  h_diag: "Diagnostica", warn_p: "Attenzione: ", opts: "Opzioni del linker rilevate: {0}", none: "nessuna", models: "modello codice {0}, dati {1}"
},
en: {
  title: "Flash map {0}", generated: "generated {0}", bytes: "bytes",
  nav_groups: "Groups", h_groups: "Grouping", group_by: "Group by", group_color: "colour the map by group",
  groups_note: "Click a group to highlight it in the map and list its modules; click a module to highlight only its share.",
  gm_macro: "Macro (content type)", gm_cat: "Category", gm_origin: "Origin", gm_folder: "Source folder",
  gm_section: "Output section", gm_region: "Memory region", gm_rules: "Rules from file",
  c_group: "Group", c_nmods: "modules", groups_count: "{0} groups", other_groups: "Other groups", sel_group: "Group {0}",
  nav_over: "Usage", nav_map: "Map", nav_layout: "Layout", nav_mods: "Modules", nav_syms: "Symbols", nav_regs: "Regions", nav_diag: "Diagnostics",
  k_total: "Total flash", k_total_d: "{0} · up to {1}", u_words: "words",
  u_tb: "Real flash bytes: 3 per instruction", u_tw: "24-bit words: 1 per instruction (2 PC units)", k_used: "Used", k_free: "Free",
  k_maxfree: "Largest free hole", k_maxfree_d: "{0} pages of {1} instructions completely free",
  k_hex: "Programmed in the HEX", k_hex_d: "words holding something other than 0xFF",
  h_over: "Usage of the whole flash", c_cat: "Category", c_bytes: "bytes", c_pflash: "% flash", c_pused: "% of used",
  c_ppage: "% page", c_npages: "pages", sel_pages: "{0} of a page · {1} pages touched",
  tt_ppage: "Size relative to one erase page ({0} PC units = {1} words = {2} bytes): 100% is a full page",
  tt_npages: "Erase pages in which the item has at least one word",
  h_map: "Flash map", row_a: "One row =", row_b: "PC addresses", one_page: "(one page)",
  map_help: "Hover for details, click to highlight a symbol or a block.",
  sel_clear: "Clear highlight", sel_blocks: "in {0} blocks", sel_from: "from {0}", sel_block: "Block {0}", sel_module: "Module {0}",
  tip_section: "Section", tip_block: "Block", tip_module: "Module", tip_symbol: "Symbol", tip_range: "from {0} to {1}",
  tip_hex: "HEX:", tip_prog: "programmed", tip_blank: "empty (0xFF)",
  h_layout: "Layout by address", layout_note: "Output sections and the holes between them. Click a row to highlight it in the map.",
  c_start: "Start", c_end: "End", c_section: "Section", c_region: "Region", c_blank: "blank in HEX", n_sections: "{0} sections", reg_config: "config words",
  h_mods: "Modules", mods_sub: "(object files and library members)", mod_ph: "Filter by name or library", mods_count: "{0} modules · {1} {2}",
  c_module: "Module", c_origin: "Origin", c_code: "code", c_const: "constants", c_other: "other", c_why: "Pulled in by (symbol ← user)",
  kind_app: "application", kind_lib: "library", kind_linker: "linker", link_root: "(link root)",
  h_syms: "Symbols", syms_sub: "(functions and tables)", sym_ph: "Filter by name or module", only_app: "application only", syms_count: "{0} symbols · {1} {2}",
  c_symbol: "Symbol", c_addr: "Address", c_type: "Type", ty_F: "function", ty_O: "data", ty_static: "static", alias: "alias",
  est_note: "~ = size estimated from the distance to the next symbol (the symbol does not declare its own size).",
  show_all: "Show all {0} rows",
  h_regs: "Flash memory regions", c_kind: "Type", c_usedb: "used", c_freeb: "free", c_maxfree: "largest hole",
  rk_program: "program", rk_reset: "reset", rk_ivt: "vector table", rk_config: "config words", cfg_group: "{0} config words ({1} … {2})",
  h_diag: "Diagnostics", warn_p: "Warning: ", opts: "Linker options detected: {0}", none: "none", models: "code model {0}, data {1}"
},
de: {
  title: "Flash-Belegung {0}", generated: "erstellt am {0}", bytes: "Byte",
  nav_groups: "Gruppen", h_groups: "Gruppierung", group_by: "Gruppieren nach", group_color: "Karte nach Gruppe färben",
  groups_note: "Klick auf eine Gruppe hebt sie in der Karte hervor und zeigt ihre Module; Klick auf ein Modul hebt nur seinen Anteil hervor.",
  gm_macro: "Makro (Inhaltstyp)", gm_cat: "Kategorie", gm_origin: "Herkunft", gm_folder: "Quellordner",
  gm_section: "Output-Sektion", gm_region: "Speicherregion", gm_rules: "Regeln aus Datei",
  c_group: "Gruppe", c_nmods: "Module", groups_count: "{0} Gruppen", other_groups: "Andere Gruppen", sel_group: "Gruppe {0}",
  nav_over: "Belegung", nav_map: "Karte", nav_layout: "Layout", nav_mods: "Module", nav_syms: "Symbole", nav_regs: "Regionen", nav_diag: "Diagnose",
  k_total: "Flash gesamt", k_total_d: "{0} · bis {1}", u_words: "Worte",
  u_tb: "Echte Flash-Bytes: 3 pro Befehl", u_tw: "24-Bit-Worte: 1 pro Befehl (2 PC-Einheiten)", k_used: "Belegt", k_free: "Frei",
  k_maxfree: "Größte freie Lücke", k_maxfree_d: "{0} Seiten zu {1} Befehlen vollständig frei",
  k_hex: "Im HEX programmiert", k_hex_d: "Worte mit anderem Inhalt als 0xFF",
  h_over: "Belegung des gesamten Flash", c_cat: "Kategorie", c_bytes: "Byte", c_pflash: "% Flash", c_pused: "% vom Belegten",
  c_ppage: "% Seite", c_npages: "Seiten", sel_pages: "{0} einer Seite · {1} Seiten berührt",
  tt_ppage: "Größe im Verhältnis zu einer Löschseite ({0} PC-Einheiten = {1} Worte = {2} Byte): 100 % ist eine ganze Seite",
  tt_npages: "Löschseiten, in denen das Element mindestens ein Wort hat",
  h_map: "Flash-Karte", row_a: "Eine Zeile =", row_b: "PC-Adressen", one_page: "(eine Seite)",
  map_help: "Maus darüber für Details, Klick hebt ein Symbol oder einen Block hervor.",
  sel_clear: "Hervorhebung aufheben", sel_blocks: "in {0} Blöcken", sel_from: "ab {0}", sel_block: "Block {0}", sel_module: "Modul {0}",
  tip_section: "Sektion", tip_block: "Block", tip_module: "Modul", tip_symbol: "Symbol", tip_range: "von {0} bis {1}",
  tip_hex: "HEX:", tip_prog: "programmiert", tip_blank: "leer (0xFF)",
  h_layout: "Layout nach Adresse", layout_note: "Output-Sektionen und die Lücken dazwischen. Klick auf eine Zeile hebt sie in der Karte hervor.",
  c_start: "Anfang", c_end: "Ende", c_section: "Sektion", c_region: "Region", c_blank: "leer im HEX", n_sections: "{0} Sektionen", reg_config: "Config-Words",
  h_mods: "Module", mods_sub: "(Objektdateien und Bibliotheksmitglieder)", mod_ph: "Nach Name oder Bibliothek filtern", mods_count: "{0} Module · {1} {2}",
  c_module: "Modul", c_origin: "Herkunft", c_code: "Code", c_const: "Konstanten", c_other: "Sonstiges", c_why: "Eingebunden durch (Symbol ← Nutzer)",
  kind_app: "Anwendung", kind_lib: "Bibliothek", kind_linker: "Linker", link_root: "(Link-Wurzel)",
  h_syms: "Symbole", syms_sub: "(Funktionen und Tabellen)", sym_ph: "Nach Name oder Modul filtern", only_app: "nur Anwendung", syms_count: "{0} Symbole · {1} {2}",
  c_symbol: "Symbol", c_addr: "Adresse", c_type: "Typ", ty_F: "Funktion", ty_O: "Daten", ty_static: "static", alias: "Alias",
  est_note: "~ = Größe aus dem Abstand zum nächsten Symbol geschätzt (das Symbol gibt seine Größe nicht an).",
  show_all: "Alle {0} Zeilen anzeigen",
  h_regs: "Flash-Speicherregionen", c_kind: "Typ", c_usedb: "belegt", c_freeb: "frei", c_maxfree: "größte Lücke",
  rk_program: "Programm", rk_reset: "Reset", rk_ivt: "Vektortabelle", rk_config: "Config-Words", cfg_group: "{0} Config-Words ({1} … {2})",
  h_diag: "Diagnose", warn_p: "Achtung: ", opts: "Erkannte Linker-Optionen: {0}", none: "keine", models: "Code-Modell {0}, Daten {1}"
}};
const LS_KEY = 'flashmap.lang';
let L = UI[D.meta.lang] ? D.meta.lang : 'it';
try { const saved = localStorage.getItem(LS_KEY); if (UI[saved]) L = saved; } catch (e) {}
const t = (k, ...a) => { let s = UI[L][k]; if (s === undefined) s = UI.it[k] !== undefined ? UI.it[k] : k; a.forEach((v, i) => { s = s.split('{' + i + '}').join(v); }); return s; };
const tx = o => (o && typeof o === 'object') ? (o[L] !== undefined ? o[L] : o.it) : (o || '');
const LS_UNIT = 'flashmap.unit';
let U = 'b';                       /* 'b' = byte reali di flash, 'w' = parole da 24 bit */
try { const su = localStorage.getItem(LS_UNIT); if (su === 'b' || su === 'w') U = su; } catch (e) {}

const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/[&<>"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const fi = n => String(Math.round(n)).replace(/\B(?=(\d{3})+(?!\d))/g, L === 'en' ? ',' : '.');
/* tutte le dimensioni arrivano in byte reali di flash: in parole si divide per 3 */
const sz = bytes => fi(U === 'w' ? bytes / 3 : bytes);
const un = () => t(U === 'w' ? 'u_words' : 'bytes');
const hx = a => '0x' + a.toString(16).toUpperCase().padStart(6, '0');
const b3 = pc => Math.floor((pc * 3 + 1) / 2);
const pct = (n, d) => d ? (100 * n / d).toFixed(1).replace('.', L === 'en' ? '.' : ',') + '%' : '-';
const T = D.totals, CATS = D.cats, FREE = 9, RESERVED = 10, HEXONLY = 11, UNMAPPED = 12;
const catLabel = i => tx(CATS[i].label);
const css = () => { const s = getComputedStyle(document.documentElement); const o = {};
  ['surface','ink','ink2','line','axis','page'].forEach(k => o[k] = s.getPropertyValue('--' + k).trim());
  o.c = []; for (let i = 0; i <= 12; i++) o.c.push(s.getPropertyValue('--c' + i).trim()); return o; };
const swatch = i => `<span class="sw${i === HEXONLY ? ' hx' : ''}" style="${i === HEXONLY ? '' : 'background:var(--c' + i + ')'}"></span>`;

/* ---------- ricerca ---------- */
const runs = D.runs, syms = D.syms.slice().sort((a, b) => a[0] - b[0]);
function findRun(addr) { let lo = 0, hi = runs.length - 1; while (lo <= hi) { const m = (lo + hi) >> 1, r = runs[m];
  if (addr < r[0]) hi = m - 1; else if (addr >= r[0] + r[1]) lo = m + 1; else return m; } return -1; }
function findSym(addr) { let lo = 0, hi = syms.length - 1, best = -1; while (lo <= hi) { const m = (lo + hi) >> 1;
  if (syms[m][0] <= addr) { best = m; lo = m + 1; } else hi = m - 1; }
  for (let i = best; i >= 0 && i > best - 4; i--) if (addr < syms[i][0] + syms[i][1]) return syms[i]; return null; }
function inHex(addr) { const h = D.hexRuns; let lo = 0, hi = h.length - 1; while (lo <= hi) { const m = (lo + hi) >> 1;
  if (addr < h[m][0]) hi = m - 1; else if (addr >= h[m][0] + h[m][1]) lo = m + 1; else return true; } return false; }
const modById = {}; D.mods.forEach(m => modById[m.i] = m);
/* pagine di erase: dimensione in % di una pagina e numero di pagine toccate */
const PG = D.meta.page, PG_BYTES = b3(PG);
const ppg = bytes => { const v = 100 * bytes / PG_BYTES; return (v < 100 ? v.toFixed(1).replace('.', L === 'en' ? '.' : ',') : fi(v)) + '%'; };
function pagesTouched(ranges) { const s = new Set();
  for (const [a0, a1] of ranges) { if (a1 <= a0) continue; for (let p = Math.floor(a0 / PG); p <= Math.floor((a1 - 1) / PG); p++) s.add(p); }
  return s.size; }
const MOD_RANGES = new Map(), CAT_RANGES = new Map();
for (const r of runs) { const push = (m, k) => { let a = m.get(k); if (!a) m.set(k, a = []); const l = a[a.length - 1];
    if (l && l[1] === r[0]) l[1] = r[0] + r[1]; else a.push([r[0], r[0] + r[1]]); };
  if (r[3] >= 0) push(MOD_RANGES, D.leaves[r[3]][1]); push(CAT_RANGES, r[2]); }
const tipOf = k => k === 'tt_ppage' ? t('tt_ppage', '0x' + PG.toString(16).toUpperCase(), fi(PG / 2), fi(PG_BYTES)) : t(k);
const thPages = () => `<th class="n" title="${esc(tipOf('tt_ppage'))}">${t('c_ppage')}</th><th class="n" title="${esc(tipOf('tt_npages'))}">${t('c_npages')}</th>`;
const tdPages = (bytes, ranges) => `<td class="n">${ppg(bytes)}</td><td class="n">${fi(pagesTouched(ranges))}</td>`;

/* ---------- intestazione, KPI, barra, categorie ---------- */
function renderHead() {
  const title = t('title', D.meta.device || '').trim();
  document.title = title; $('title').textContent = title;
  $('subtitle').innerHTML = [D.meta.files.map, D.meta.files.elf, D.meta.files.hex].filter(Boolean).map(esc).join(' · ')
    + '<br>' + esc(D.meta.tool || '') + ' · ' + esc(t('generated', D.meta.generated));
  const kpi = (l, v, d) => `<div class="kpi"><div class="l">${esc(l)}</div><div class="v">${esc(v)}</div><div class="d">${esc(d)}</div></div>`;
  const B = ' ' + un();
  $('kpis').innerHTML =
    kpi(t('k_total'), sz(T.flash) + B, t('k_total_d', U === 'w' ? fi(T.flash) + ' ' + t('bytes') : fi(T.flash / 3) + ' ' + t('u_words'), hx(T.flash_end))) +
    kpi(t('k_used'), pct(T.used, T.flash), sz(T.used) + B) +
    kpi(t('k_free'), pct(T.free, T.flash), sz(T.free) + B) +
    kpi(t('k_maxfree'), sz(T.maxfree) + B, t('k_maxfree_d', T.free_pages, fi(T.page / 2))) +
    (D.meta.hasHex ? kpi(t('k_hex'), sz(D.hexRuns.reduce((s, r) => s + r[1], 0) / 2 * 3) + B, t('k_hex_d')) : '');
}
function renderOver() {
  const shown = CATS.map((c, i) => ({...c, i})).filter(c => c.bytes > 0 && c.i !== UNMAPPED);
  $('obar').innerHTML = shown.map(c => `<div title="${esc(catLabel(c.i))}: ${sz(c.bytes)} ${un()}" class="${c.i === HEXONLY ? 'hx' : ''}"
     style="flex:${c.bytes} 0 0;${c.i === HEXONLY ? '' : 'background:var(--c' + c.i + ')'}"></div>`).join('');
  $('cattab').innerHTML = `<tr><th>${t('c_cat')}</th><th class="n">${un()}</th><th class="n">${t('c_pflash')}</th><th class="n">${t('c_pused')}</th>${thPages()}</tr>` +
    shown.map(c => `<tr><td>${swatch(c.i)}${esc(catLabel(c.i))}</td><td class="n">${sz(c.bytes)}</td><td class="n">${pct(c.bytes, T.flash)}</td>
      <td class="n">${(c.i <= 8 || c.i === HEXONLY) ? pct(c.bytes, T.used) : ''}</td>${tdPages(c.bytes, CAT_RANGES.get(c.i) || [])}</tr>`).join('');
  renderLegend();
}

/* ---------- mappa su canvas ---------- */
const cv = $('map'), ctx = cv.getContext('2d');
let rowSpan = D.meta.rowSpan, G = {}, sel = null, hatch = null;
function renderRowspan() { const s = $('rowspan'); s.innerHTML = '';
  [0x400, 0x800, 0x1000, 0x2000, 0x4000].forEach(v => { const o = document.createElement('option');
    o.value = v; o.textContent = '0x' + v.toString(16).toUpperCase() + (v === D.meta.page ? ' ' + t('one_page') : ''); if (v === rowSpan) o.selected = true; s.appendChild(o); }); }
$('rowspan').onchange = ev => { rowSpan = +ev.target.value; draw(); };

function geom() { const W = Math.max(640, $('mapbox').clientWidth), gut = 70, rowH = 11, gap = 2, top = 4;
  const rows = Math.ceil(T.flash_end / rowSpan); return {W, gut, rowH, gap, top, rows, plotW: W - gut - 4, H: top * 2 + rows * (rowH + gap)}; }
function span(a0, a1, fill) { ctx.fillStyle = fill; let a = a0;
  while (a < a1) { const r = Math.floor(a / rowSpan), e = Math.min(a1, (r + 1) * rowSpan);
    const x0 = G.gut + (a - r * rowSpan) / rowSpan * G.plotW, x1 = G.gut + (e - r * rowSpan) / rowSpan * G.plotW;
    ctx.fillRect(x0, G.top + r * (G.rowH + G.gap), Math.max(x1 - x0, 1), G.rowH); a = e; } }
function tick(a, color) { const r = Math.floor(a / rowSpan); if (a === r * rowSpan) return;
  ctx.fillStyle = color; ctx.fillRect(G.gut + (a - r * rowSpan) / rowSpan * G.plotW - 0.5, G.top + r * (G.rowH + G.gap), 1, G.rowH); }
function makeHatch(C) { const p = document.createElement('canvas'); p.width = p.height = 6; const c = p.getContext('2d');
  c.fillStyle = C.c[9]; c.fillRect(0, 0, 6, 6); c.strokeStyle = C.c[11]; c.lineWidth = 1.6; c.beginPath();
  c.moveTo(-1, 7); c.lineTo(7, -1); c.moveTo(-4, 4); c.lineTo(4, -4); c.moveTo(2, 10); c.lineTo(10, 2); c.stroke(); return ctx.createPattern(p, 'repeat'); }
function fillOf(C, cat) { return cat === HEXONLY ? hatch : C.c[cat]; }
function draw() { const C = css(); G = geom(); const dpr = window.devicePixelRatio || 1;
  cv.width = G.W * dpr; cv.height = G.H * dpr; cv.style.width = G.W + 'px'; cv.style.height = G.H + 'px';
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0); ctx.clearRect(0, 0, G.W, G.H); hatch = makeHatch(C);
  ctx.font = '10px ui-monospace,Consolas,monospace'; ctx.textBaseline = 'middle'; ctx.fillStyle = C.ink2;
  const step = G.rows > 120 ? 4 : 2;
  for (let r = 0; r < G.rows; r += step) ctx.fillText(hx(r * rowSpan), 4, G.top + r * (G.rowH + G.gap) + G.rowH / 2 + 0.5);
  ctx.globalAlpha = sel ? 0.22 : 1;
  for (const r of runs) { if (r[2] === UNMAPPED) continue; span(r[0], r[0] + r[1], runFill(C, r)); }
  if (!sel) { ctx.globalAlpha = 0.55; let prev = null;
    for (const r of runs) { if (prev && r[3] >= 0 && prev[3] >= 0 && r[3] !== prev[3] && r[1] / rowSpan * G.plotW >= 5) tick(r[0], C.surface); prev = r; }
    ctx.globalAlpha = 0.4; for (const s of syms) if (s[1] / rowSpan * G.plotW >= 5) tick(s[0], C.surface); }
  ctx.globalAlpha = 1;
  if (sel) for (const [a0, a1] of sel.ranges) { let i = Math.max(0, findRun(a0));
    for (; i < runs.length && runs[i][0] < a1; i++) { const r = runs[i], s0 = Math.max(a0, r[0]), s1 = Math.min(a1, r[0] + r[1]);
      if (s1 > s0 && r[2] !== UNMAPPED) span(s0, s1, r[2] === FREE || r[2] === RESERVED ? C.ink2 : runFill(C, r)); } }
}
function addrAt(ev) { const b = cv.getBoundingClientRect(), x = ev.clientX - b.left, y = ev.clientY - b.top;
  const r = Math.floor((y - G.top) / (G.rowH + G.gap)); if (r < 0 || r >= G.rows || x < G.gut || x > G.gut + G.plotW) return -1;
  const a = r * rowSpan + Math.floor((x - G.gut) / G.plotW * rowSpan / 2) * 2; return a < T.flash_end ? a : -1; }
const tip = $('tip');
cv.addEventListener('mousemove', ev => { const a = addrAt(ev); if (a < 0) { tip.style.display = 'none'; return; }
  const i = findRun(a); if (i < 0) { tip.style.display = 'none'; return; } const r = runs[i], B = ' ' + un();
  let h = `<b>${hx(a)}</b> <span class="k">· ${esc(catLabel(r[2]))}</span>`;
  if (r[3] >= 0) { const lf = D.leaves[r[3]], sec = D.secs[lf[0]], m = modById[lf[1]];
    h += `<br><span class="k">${t('tip_section')}</span> ${esc(sec[0])} <span class="k">@${hx(sec[1])}, ${sz(b3(sec[2]))}${B}</span>`;
    h += `<br><span class="k">${t('tip_block')}</span> ${esc(D.names[lf[2]])} <span class="k">@${hx(lf[3])}, ${sz(b3(lf[4]))}${B}</span>`;
    if (m) h += `<br><span class="k">${t('tip_module')}</span> ${esc(m.name)}`;
    const s = findSym(a); if (s) h += `<br><span class="k">${t('tip_symbol')}</span> <b>${esc(s[2])}</b> <span class="k">+0x${(a - s[0]).toString(16)}, ${s[5] ? '~' : ''}${sz(b3(s[1]))}${B}</span>`;
  } else h += `<br><span class="k">${t('tip_range', hx(r[0]), hx(r[0] + r[1] - 2))}, ${sz(b3(r[1]))}${B}</span>`;
  if (D.meta.hasHex) h += `<br><span class="k">${t('tip_hex')}</span> ${inHex(a) ? t('tip_prog') : t('tip_blank')}`;
  tip.innerHTML = h; tip.style.display = 'block';
  const tw = tip.offsetWidth, th = tip.offsetHeight; let x = ev.clientX + 14, y = ev.clientY + 14;
  if (x + tw > innerWidth - 8) x = ev.clientX - tw - 14; if (y + th > innerHeight - 8) y = ev.clientY - th - 14;
  tip.style.left = Math.max(4, x) + 'px'; tip.style.top = Math.max(4, y) + 'px'; });
cv.addEventListener('mouseleave', () => tip.style.display = 'none');
cv.addEventListener('click', ev => { const a = addrAt(ev); const i = a < 0 ? -1 : findRun(a);
  if (i < 0 || runs[i][3] < 0) { select(null); return; } const s = findSym(a);
  if (s) selectSym(s, false); else { const lf = D.leaves[runs[i][3]];
    select({label: () => t('sel_block', D.names[lf[2]] + ' @' + hx(lf[3])), ranges: [[lf[3], lf[3] + lf[4]]]}, false); } });
function renderSel() { const bar = $('selbar'); if (!sel) { bar.style.display = 'none'; return; }
  const tot = sel.ranges.reduce((n, r) => n + r[1] - r[0], 0); bar.style.display = 'flex';
  $('seltxt').innerHTML = '<b>' + esc(sel.label()) + '</b> · ' + sz(b3(tot)) + ' ' + un() +
    (sel.ranges.length > 1 ? ' ' + t('sel_blocks', sel.ranges.length) : '') + ' · ' + t('sel_from', hx(sel.ranges[0][0])) +
    ' · ' + t('sel_pages', ppg(b3(tot)), fi(pagesTouched(sel.ranges))); }
function select(s, scroll) { sel = s; renderSel();
  if (s && scroll) { const r = Math.floor(s.ranges[0][0] / rowSpan), y = cv.getBoundingClientRect().top + scrollY + G.top + r * (G.rowH + G.gap);
    scrollTo({top: Math.max(0, y - innerHeight / 3), behavior: 'smooth'}); }
  draw(); }
function selectSym(s, scroll) { select({label: () => s[2], ranges: [[s[0], s[0] + s[1]]]}, scroll); }
function selectMod(m) { const rs = []; for (const r of runs) if (r[3] >= 0 && D.leaves[r[3]][1] === m.i) rs.push([r[0], r[0] + r[1]]);
  if (rs.length) select({label: () => t('sel_module', m.name), ranges: rs}, true); }
$('selclr').onclick = () => select(null);
addEventListener('resize', draw);
matchMedia('(prefers-color-scheme: dark)').addEventListener('change', draw);

/* ---------- diagnostica ---------- */
function renderDiag() {
  $('diag').innerHTML = D.diag.map(d => `<li class="${d.level}">${d.level === 'warn' ? esc(t('warn_p')) : ''}${esc(tx(d.text))}</li>`).join('');
  $('opts').textContent = t('opts', D.meta.options.join(' ') || t('none'))
    + (D.meta.models.code ? ' · ' + t('models', D.meta.models.code, D.meta.models.data || '?') : '');
}

/* ---------- layout ---------- */
const layName = r => r.t === 'gap' ? catLabel(r.cat) : (r.n > 1 ? r.name + ' (' + t('n_sections', r.n) + ')' : r.name);
function renderLayout() {
  $('laytab').innerHTML = `<tr><th>${t('c_start')}</th><th>${t('c_end')}</th><th>${t('c_section')}</th><th>${t('c_region')}</th><th class="n">${un()}</th><th class="n">${t('c_pflash')}</th>${thPages()}` +
    (D.meta.hasHex ? `<th class="n">${t('c_blank')}</th>` : '') + '</tr>' +
    D.layout.map((r, i) => `<tr class="click ${r.t === 'gap' ? 'gap' : ''}" data-i="${i}"><td class="a">${hx(r.start)}</td><td class="a">${hx(r.end - 2)}</td>
      <td>${swatch(r.cat)}${esc(layName(r))}</td><td>${esc(r.rcfg ? t('reg_config') : r.region)}</td><td class="n">${sz(r.bytes)}</td><td class="n">${pct(r.bytes, T.flash)}</td>${tdPages(r.bytes, [[r.start, r.end]])}
      ${D.meta.hasHex ? `<td class="n">${r.blank ? sz(r.blank) : ''}</td>` : ''}</tr>`).join('');
}
$('laytab').addEventListener('click', ev => { const tr = ev.target.closest('tr[data-i]'); if (!tr) return; const r = D.layout[+tr.dataset.i];
  select({label: () => layName(r), ranges: [[r.start, r.end]]}, true); });

/* ---------- tabelle ordinabili ---------- */
function sortable(tab, cols, getRows, onRow, limit) { let key = cols.find(c => c.def).k, dir = -1, all = false;
  function render() { let rows = getRows().slice(); const col = cols.find(c => c.k === key);
    rows.sort((a, b) => { const x = a[key], y = b[key]; return (col.num ? x - y : String(x).localeCompare(String(y))) * dir; });
    const total = rows.length; if (!all && limit && rows.length > limit) rows = rows.slice(0, limit);
    tab.innerHTML = '<tr>' + cols.map(c => `<th class="s ${c.num ? 'n' : ''}" data-k="${c.k}"${c.tip ? ` title="${esc(tipOf(c.tip))}"` : ''}>${esc(c.label === 'UNIT' ? un() : t(c.label))}${c.k === key ? (dir < 0 ? ' ▾' : ' ▴') : ''}</th>`).join('') + '</tr>' +
      rows.map((r, i) => `<tr class="click" data-i="${i}">` + cols.map(c => `<td class="${c.cls || (c.num ? 'n' : '')}">${c.fmt ? c.fmt(r[c.k], r) : esc(r[c.k])}</td>`).join('') + '</tr>').join('') +
      (total > rows.length ? `<tr><td colspan="${cols.length}"><button data-all="1">${esc(t('show_all', fi(total)))}</button></td></tr>` : '');
    tab._rows = rows; }
  tab.addEventListener('click', ev => { const th = ev.target.closest('th[data-k]'); if (th) { const k = th.dataset.k; if (k === key) dir = -dir; else { key = k; dir = cols.find(c => c.k === k).num ? -1 : 1; } render(); return; }
    if (ev.target.dataset.all) { all = true; render(); return; } const tr = ev.target.closest('tr[data-i]'); if (tr && onRow) onRow(tab._rows[+tr.dataset.i]); });
  return render; }

let modRows = [], symRows = [];
function buildRows() {
  modRows = D.mods.map(m => ({...m, kindl: t('kind_' + m.kind) + (m.lib ? ' · ' + m.lib : ''), share: m.bytes / T.used,
    why: m.wsym ? m.wsym + ' ← ' + (m.wref || t('link_root')) : '', pp: m.bytes, pn: pagesTouched(MOD_RANGES.get(m.i) || [])}));
  symRows = D.syms.map(s => ({addr: s[0], pc: s[1], bytes: b3(s[1]), name: s[2], cat: s[3], catl: catLabel(s[3]), mod: (modById[s[4]] || {}).name || '',
    kind: (modById[s[4]] || {}).kind, est: s[5], type: [s[6] === '-' ? '' : t('ty_' + s[6]), s[7] ? t('ty_static') : ''].filter(Boolean).join(' '), aliases: s[8], raw: s, pp: b3(s[1]), pn: pagesTouched([[s[0], s[0] + s[1]]])}));
}
const renderMods = sortable($('modtab'), [
  {k: 'name', label: 'c_module', cls: 'w', fmt: (v, r) => `<span title="${esc(r.full)}">${esc(v)}</span>`},
  {k: 'kindl', label: 'c_origin'},
  {k: 'bytes', label: 'UNIT', num: 1, def: 1, fmt: sz}, {k: 'share', label: 'c_pused', num: 1, fmt: v => pct(v, 1)},
  {k: 'pp', label: 'c_ppage', tip: 'tt_ppage', num: 1, fmt: ppg}, {k: 'pn', label: 'c_npages', tip: 'tt_npages', num: 1, fmt: fi},
  {k: 'code', label: 'c_code', num: 1, fmt: v => v ? sz(v) : ''}, {k: 'const', label: 'c_const', num: 1, fmt: v => v ? sz(v) : ''},
  {k: 'other', label: 'c_other', num: 1, fmt: v => v ? sz(v) : ''},
  {k: 'why', label: 'c_why', cls: 'w small'}],
  () => { const q = $('modq').value.toLowerCase(); const rows = q ? modRows.filter(m => (m.name + ' ' + m.kindl + ' ' + m.why).toLowerCase().includes(q)) : modRows;
    $('modn').textContent = t('mods_count', fi(rows.length), sz(rows.reduce((s, m) => s + m.bytes, 0)), un()); return rows; }, selectMod, 150);
$('modq').oninput = () => renderMods();
const renderSyms = sortable($('symtab'), [
  {k: 'name', label: 'c_symbol', cls: 'w', fmt: (v, r) => esc(v) + (r.aliases ? `<span class="pill" title="${esc(r.aliases)}">${esc(t('alias'))}</span>` : '')},
  {k: 'addr', label: 'c_addr', num: 1, cls: 'a', fmt: hx},
  {k: 'bytes', label: 'UNIT', num: 1, def: 1, fmt: (v, r) => (r.est ? '~' : '') + sz(v)},
  {k: 'pp', label: 'c_ppage', tip: 'tt_ppage', num: 1, fmt: (v, r) => (r.est ? '~' : '') + ppg(v)}, {k: 'pn', label: 'c_npages', tip: 'tt_npages', num: 1, fmt: fi},
  {k: 'catl', label: 'c_cat', fmt: (v, r) => swatch(r.cat) + esc(v)},
  {k: 'type', label: 'c_type'}, {k: 'mod', label: 'c_module', cls: 'w'}],
  () => { const q = $('symq').value.toLowerCase(), app = $('symapp').checked;
    const rows = symRows.filter(s => (!app || s.kind === 'app') && (!q || (s.name + ' ' + s.mod + ' ' + s.aliases).toLowerCase().includes(q)));
    $('symn').textContent = t('syms_count', fi(rows.length), sz(rows.reduce((s, r) => s + r.bytes, 0)), un()); return rows; },
  r => selectSym(r.raw, true), 200);
$('symq').oninput = () => renderSyms(); $('symapp').onchange = () => renderSyms();

function renderRegs() { const big = D.regions.filter(r => r.kind !== 'config'), cfg = D.regions.filter(r => r.kind === 'config');
  const rows = big.map(r => ({...r, label: r.name}));
  if (cfg.length) rows.push({label: t('cfg_group', cfg.length, cfg[0].name, cfg[cfg.length - 1].name), kind: 'config',
    org: Math.min(...cfg.map(r => r.org)), len: Math.max(...cfg.map(r => r.org + r.len)) - Math.min(...cfg.map(r => r.org)),
    size: cfg.reduce((s, r) => s + r.size, 0), used: cfg.reduce((s, r) => s + r.used, 0), free: cfg.reduce((s, r) => s + r.free, 0), maxfree: 0});
  rows.sort((a, b) => a.org - b.org);
  $('regtab').innerHTML = `<tr><th>${t('c_region')}</th><th>${t('c_kind')}</th><th>${t('c_start')}</th><th>${t('c_end')}</th><th class="n">${un()}</th><th class="n">${t('c_usedb')}</th><th class="n">%</th><th class="n">${t('c_freeb')}</th><th class="n">${t('c_maxfree')}</th></tr>` +
    rows.map(r => `<tr><td>${esc(r.label)}</td><td>${esc(t('rk_' + r.kind))}</td><td class="a">${hx(r.org)}</td><td class="a">${hx(r.org + r.len - 2)}</td><td class="n">${sz(r.size)}</td>
      <td class="n">${sz(r.used)}</td><td class="n">${pct(r.used, r.size)}</td><td class="n">${sz(r.free)}</td><td class="n">${r.maxfree ? sz(r.maxfree) : ''}</td></tr>`).join(''); }

/* ---------- gruppi ---------- */
const GR = D.groups || {modes: [], data: {}};
const LS_GROUP = 'flashmap.group', LS_GCOLOR = 'flashmap.gcolor';
let GM = GR.modes[0] || null, gColor = false, gOpen = new Set(), gAgg = [], gRank = {};
try { const g = localStorage.getItem(LS_GROUP); if (GR.modes.includes(g)) GM = g; gColor = localStorage.getItem(LS_GCOLOR) === '1'; } catch (e) {}
const groupOfRun = r => { const G = GR.data[GM]; if (!G) return -1; if (r[3] >= 0) return G.leaf[r[3]];
  const g = G.gap[r[2]]; return g === undefined ? -1 : g; };
const swc = i => `<span class="sw" style="background:var(--c${i})"></span>`;
const groupColoring = () => gColor && GM && GM !== 'cat';
function computeGroups() {
  const by = new Map();
  for (const r of runs) { const g = groupOfRun(r); if (g < 0) continue;
    let e = by.get(g); if (!e) { e = {g, bytes: 0, ranges: [], mods: new Map()}; by.set(g, e); }
    const b = b3(r[1]); e.bytes += b; const rg = e.ranges, last = rg[rg.length - 1];
    if (last && last[1] === r[0]) last[1] = r[0] + r[1]; else rg.push([r[0], r[0] + r[1]]);
    if (r[3] >= 0) { const mi = D.leaves[r[3]][1]; const me = e.mods.get(mi) || {bytes: 0, ranges: []};
      me.bytes += b; me.ranges.push([r[0], r[0] + r[1]]); e.mods.set(mi, me); } }
  gAgg = [...by.values()].sort((a, b) => b.bytes - a.bytes);
  gRank = {}; gAgg.forEach((e, i) => gRank[e.g] = i < 8 ? i : 8);
}
function runFill(C, r) { if (groupColoring() && r[2] !== FREE && r[2] !== RESERVED) { const g = groupOfRun(r);
    if (g >= 0 && gRank[g] !== undefined) return C.c[gRank[g]]; }
  return fillOf(C, r[2]); }
function renderLegend() {
  const cats = CATS.map((c, i) => ({...c, i})).filter(c => c.bytes > 0 && c.i !== UNMAPPED);
  if (groupColoring()) { const G = GR.data[GM];
    const top = gAgg.slice(0, 8).map((e, i) => `<span>${swc(i)}${esc(tx(G.labels[e.g]))}</span>`);
    if (gAgg.length > 8) top.push(`<span>${swc(8)}${esc(t('other_groups'))}</span>`);
    const rest = cats.filter(c => c.i === FREE || c.i === RESERVED).map(c => `<span>${swatch(c.i)}${esc(catLabel(c.i))}</span>`);
    $('legend').innerHTML = top.concat(rest).join('');
  } else $('legend').innerHTML = cats.map(c => `<span>${swatch(c.i)}${esc(catLabel(c.i))}</span>`).join('');
}
function renderGroups() {
  const sec = $('s-groups'); if (!GM) { sec.style.display = 'none'; return; }
  const s = $('gmode'); s.innerHTML = GR.modes.map(m => `<option value="${m}"${m === GM ? ' selected' : ''}>${esc(t('gm_' + m))}</option>`).join('');
  $('gcolor').checked = gColor; $('gcolor').disabled = GM === 'cat';
  const G = GR.data[GM]; $('gcount').textContent = t('groups_count', fi(gAgg.length));
  let h = `<tr><th>${t('c_group')}</th><th class="n">${un()}</th><th class="n">${t('c_pflash')}</th><th class="n">${t('c_pused')}</th>${thPages()}<th class="n">${t('c_nmods')}</th></tr>`;
  gAgg.forEach((e, i) => { const open = gOpen.has(e.g), sw = groupColoring() ? swc(Math.min(i, 8)) : '';
    h += `<tr class="click" data-g="${e.g}"><td><span class="tw">${e.mods.size ? (open ? '▾' : '▸') : ''}</span>${sw}${esc(tx(G.labels[e.g]))}</td>
      <td class="n">${sz(e.bytes)}</td><td class="n">${pct(e.bytes, T.flash)}</td><td class="n">${pct(e.bytes, T.used)}</td>${tdPages(e.bytes, e.ranges)}<td class="n">${e.mods.size || ''}</td></tr>`;
    if (open) [...e.mods.entries()].sort((a, b) => b[1].bytes - a[1].bytes).forEach(([mi, me]) => {
      h += `<tr class="click member" data-g="${e.g}" data-m="${mi}"><td class="w">${esc((modById[mi] || {}).name || '?')}</td>
        <td class="n">${sz(me.bytes)}</td><td class="n">${pct(me.bytes, T.flash)}</td><td class="n">${pct(me.bytes, T.used)}</td>${tdPages(me.bytes, me.ranges)}<td></td></tr>`; });
  });
  $('grptab').innerHTML = h;
}
$('grptab').addEventListener('click', ev => { const tr = ev.target.closest('tr[data-g]'); if (!tr) return;
  const g = +tr.dataset.g, e = gAgg.find(x => x.g === g); if (!e) return; const G = GR.data[GM];
  if (tr.dataset.m !== undefined) { const mi = +tr.dataset.m, me = e.mods.get(mi);
    select({label: () => tx(G.labels[g]) + ' · ' + ((modById[mi] || {}).name || ''), ranges: me.ranges}, true); return; }
  if (gOpen.has(g)) gOpen.delete(g); else gOpen.add(g);
  renderGroups(); select({label: () => t('sel_group', tx(G.labels[g])), ranges: e.ranges}, false); });
$('gmode').onchange = ev => { GM = ev.target.value; gOpen.clear(); try { localStorage.setItem(LS_GROUP, GM); } catch (e) {}
  computeGroups(); renderGroups(); renderLegend(); select(null); };
$('gcolor').onchange = ev => { gColor = ev.target.checked; try { localStorage.setItem(LS_GCOLOR, gColor ? '1' : '0'); } catch (e) {}
  renderGroups(); renderLegend(); draw(); };
computeGroups();

/* ---------- lingua e unità ---------- */
function renderAll() {
  document.querySelectorAll('#units button').forEach(b => b.setAttribute('aria-pressed', b.dataset.u === U ? 'true' : 'false'));
  renderHead(); renderOver(); renderRowspan(); renderDiag(); renderLayout(); buildRows(); renderMods(); renderSyms(); renderRegs(); renderGroups(); renderSel(); }
function applyUnit(u, save) { if (u !== 'b' && u !== 'w') return; U = u;
  if (save) { try { localStorage.setItem(LS_UNIT, u); } catch (e) {} }
  renderAll(); }
function applyLang(l, save) { if (!UI[l]) return; L = l;
  if (save) { try { localStorage.setItem(LS_KEY, l); } catch (e) {} }
  document.documentElement.lang = l;
  document.querySelectorAll('#langs button').forEach(b => b.setAttribute('aria-pressed', b.dataset.l === l ? 'true' : 'false'));
  document.querySelectorAll('[data-t]').forEach(el => { el.textContent = t(el.dataset.t); });
  document.querySelectorAll('[data-tp]').forEach(el => { el.placeholder = t(el.dataset.tp); });
  document.querySelectorAll('[data-tt]').forEach(el => { el.title = t(el.dataset.tt); });
  renderAll(); }
$('langs').addEventListener('click', ev => { const b = ev.target.closest('button[data-l]'); if (b) applyLang(b.dataset.l, true); });
$('units').addEventListener('click', ev => { const b = ev.target.closest('button[data-u]'); if (b) applyUnit(b.dataset.u, true); });

applyLang(L, false);
draw();
</script>
</body>
</html>
"""


COMPARE_TEMPLATE = r"""<!doctype html>
<html lang="__LANG__">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Flash compare</title>
<style>
/*__CSS__*/
.maps{display:grid;grid-template-columns:1fr 1fr;gap:16px}
@media (max-width:820px){.maps{grid-template-columns:1fr}}
.maps h3{font-size:13px;font-weight:600;margin:0 0 6px}
.maps h3 span{color:var(--ink2);font-weight:400}
.mapbox{overflow-x:auto}
.mapbox canvas{display:block;cursor:crosshair}
.sub b{color:var(--ink);font-weight:600}
tr.sel td{background:var(--wash)}
td.dpos{color:var(--ink)}
.tag{font-size:11px;color:var(--ink2)}
</style>
</head>
<body>
<div class="wrap">
  <div class="top">
    <div><h1 data-t="title"></h1><div class="sub" id="subtitle"></div></div>
    <div class="ctrls">
      <div class="langs" id="units" role="group" aria-label="Unit">
        <button data-u="b" data-t="bytes" data-tt="u_tb"></button><button data-u="w" data-t="u_words" data-tt="u_tw"></button>
      </div>
      <div class="langs" id="langs" role="group" aria-label="Language">
        <button data-l="it" title="Italiano">IT</button><button data-l="en" title="English">EN</button><button data-l="de" title="Deutsch">DE</button>
      </div>
    </div>
  </div>
  <nav><a href="#s-cmp" data-t="nav_cmp"></a><a href="#s-maps" data-t="nav_maps"></a><a href="#s-notes" data-t="nav_notes"></a></nav>
  <div class="kpis" id="kpis"></div>

  <section id="s-cmp">
    <h2 data-t="h_cmp"></h2>
    <div class="tools">
      <label><span data-t="level"></span> <select id="level"></select></label>
      <label><span data-t="show"></span> <select id="show"></select></label>
      <input type="search" id="q" data-tp="q_ph"><span id="count"></span>
    </div>
    <div class="note" data-t="cmp_note"></div>
    <div class="scroll"><table id="cmptab"></table></div>
  </section>

  <section id="s-maps">
    <h2 data-t="h_maps"></h2>
    <div class="tools">
      <label><span data-t="row_a"></span> <select id="rowspan"></select> <span data-t="row_b"></span></label>
      <span data-t="map_help"></span>
    </div>
    <div class="legend" id="legend"></div>
    <div id="selbar"><span id="seltxt"></span><button id="selclr" data-t="sel_clear"></button></div>
    <div class="maps">
      <div><h3 id="hA"></h3><div class="mapbox"><canvas id="mapA"></canvas></div></div>
      <div><h3 id="hB"></h3><div class="mapbox"><canvas id="mapB"></canvas></div></div>
    </div>
  </section>

  <section id="s-notes">
    <h2 data-t="h_notes"></h2>
    <ul class="diag" id="notes"></ul>
  </section>
</div>
<div id="tip"></div>

<script>
const D = /*__DATA__*/null;
const UI = {
it: {
  title: "Confronto tra build", bytes: "byte", u_words: "parole",
  u_tb: "Byte reali di flash: 3 per istruzione", u_tw: "Parole da 24 bit: 1 per istruzione (2 unità PC)",
  nav_cmp: "Confronto", nav_maps: "Mappe", nav_notes: "Note", old: "Vecchia", new: "Nuova",
  k_flash: "Flash totale", k_used: "Occupata", k_free: "Libera", k_maxfree: "Buco libero più grande", k_delta: "differenza {0}",
  h_cmp: "Confronto", level: "Livello", show: "Mostra", q_ph: "Filtra per nome",
  lv_macro: "Macro-gruppo", lv_cat: "Categoria", lv_module: "Modulo", lv_section: "Sezione di output", lv_origin: "Origine",
  lv_folder: "Cartella sorgente", lv_region: "Regione di memoria", lv_rules: "Regole da file",
  sh_changed: "modifiche (dimensione o riallocazione)", sh_moves: "modifiche e traslazioni", sh_all: "tutto",
  cmp_note: "Traslato: stesso ordine e stessa regione, spinto da ciò che lo precede. Riallocato: cambiato ordine o regione. Clic su una riga per vederla nelle due mappe.",
  count: "{0} righe su {1}",
  c_item: "Elemento", c_st: "Stato", c_old: "Vecchia", c_new: "Nuova", c_d: "Δ", c_dp: "Δ %", c_sa: "Inizio vecchia", c_sb: "Inizio nuova", c_pos: "Posizione",
  st_new: "nuovo", st_gone: "rimosso", st_grow: "cresciuto", st_shrink: "ridotto", st_same: "invariato",
  pos_same: "stesso indirizzo", pos_shift: "traslato", pos_moved: "riallocato",
  by_sym: "abbinato per simboli: era {0}",
  h_maps: "Le due flash", row_a: "Una riga =", row_b: "indirizzi PC", one_page: "(una pagina)",
  map_help: "Le due mappe usano la stessa scala: allo stesso indirizzo corrisponde la stessa riga. Clic su un blocco per selezionarne l'elemento.",
  sel_clear: "Togli evidenziazione", absent: "assente", tip_section: "Sezione", tip_module: "Modulo", tip_item: "Elemento",
  h_notes: "Note", warn_p: "Attenzione: "
},
en: {
  title: "Build comparison", bytes: "bytes", u_words: "words",
  u_tb: "Real flash bytes: 3 per instruction", u_tw: "24-bit words: 1 per instruction (2 PC units)",
  nav_cmp: "Comparison", nav_maps: "Maps", nav_notes: "Notes", old: "Old", new: "New",
  k_flash: "Total flash", k_used: "Used", k_free: "Free", k_maxfree: "Largest free hole", k_delta: "difference {0}",
  h_cmp: "Comparison", level: "Level", show: "Show", q_ph: "Filter by name",
  lv_macro: "Macro group", lv_cat: "Category", lv_module: "Module", lv_section: "Output section", lv_origin: "Origin",
  lv_folder: "Source folder", lv_region: "Memory region", lv_rules: "Rules from file",
  sh_changed: "changes (size or relocation)", sh_moves: "changes and shifts", sh_all: "everything",
  cmp_note: "Shifted: same order and region, pushed by what precedes it. Relocated: order or region changed. Click a row to see it in both maps.",
  count: "{0} of {1} rows",
  c_item: "Item", c_st: "Status", c_old: "Old", c_new: "New", c_d: "Δ", c_dp: "Δ %", c_sa: "Old start", c_sb: "New start", c_pos: "Position",
  st_new: "new", st_gone: "removed", st_grow: "grown", st_shrink: "shrunk", st_same: "unchanged",
  pos_same: "same address", pos_shift: "shifted", pos_moved: "relocated",
  by_sym: "matched by symbols: was {0}",
  h_maps: "The two flashes", row_a: "One row =", row_b: "PC addresses", one_page: "(one page)",
  map_help: "Both maps use the same scale: the same address is on the same row. Click a block to select its item.",
  sel_clear: "Clear highlight", absent: "absent", tip_section: "Section", tip_module: "Module", tip_item: "Item",
  h_notes: "Notes", warn_p: "Warning: "
},
de: {
  title: "Build-Vergleich", bytes: "Byte", u_words: "Worte",
  u_tb: "Echte Flash-Bytes: 3 pro Befehl", u_tw: "24-Bit-Worte: 1 pro Befehl (2 PC-Einheiten)",
  nav_cmp: "Vergleich", nav_maps: "Karten", nav_notes: "Hinweise", old: "Alt", new: "Neu",
  k_flash: "Flash gesamt", k_used: "Belegt", k_free: "Frei", k_maxfree: "Größte freie Lücke", k_delta: "Differenz {0}",
  h_cmp: "Vergleich", level: "Ebene", show: "Anzeigen", q_ph: "Nach Name filtern",
  lv_macro: "Makrogruppe", lv_cat: "Kategorie", lv_module: "Modul", lv_section: "Output-Sektion", lv_origin: "Herkunft",
  lv_folder: "Quellordner", lv_region: "Speicherregion", lv_rules: "Regeln aus Datei",
  sh_changed: "Änderungen (Größe oder Umplatzierung)", sh_moves: "Änderungen und Verschiebungen", sh_all: "alles",
  cmp_note: "Verschoben: gleiche Reihenfolge und Region, nur vom Vorgänger verdrängt. Umplatziert: Reihenfolge oder Region geändert. Klick auf eine Zeile zeigt sie in beiden Karten.",
  count: "{0} von {1} Zeilen",
  c_item: "Element", c_st: "Status", c_old: "Alt", c_new: "Neu", c_d: "Δ", c_dp: "Δ %", c_sa: "Anfang alt", c_sb: "Anfang neu", c_pos: "Position",
  st_new: "neu", st_gone: "entfernt", st_grow: "gewachsen", st_shrink: "geschrumpft", st_same: "unverändert",
  pos_same: "gleiche Adresse", pos_shift: "verschoben", pos_moved: "umplatziert",
  by_sym: "über Symbole zugeordnet: war {0}",
  h_maps: "Die beiden Flash-Speicher", row_a: "Eine Zeile =", row_b: "PC-Adressen", one_page: "(eine Seite)",
  map_help: "Beide Karten haben denselben Maßstab: gleiche Adresse, gleiche Zeile. Klick auf einen Block wählt sein Element.",
  sel_clear: "Hervorhebung aufheben", absent: "nicht vorhanden", tip_section: "Sektion", tip_module: "Modul", tip_item: "Element",
  h_notes: "Hinweise", warn_p: "Achtung: "
}};
const LS = {lang: 'flashmap.lang', unit: 'flashmap.unit', level: 'flashmap.cmplevel', show: 'flashmap.cmpshow'};
const ls = k => { try { return localStorage.getItem(LS[k]); } catch (e) { return null; } };
const lsSet = (k, v) => { try { localStorage.setItem(LS[k], v); } catch (e) {} };
let L = UI[ls('lang')] ? ls('lang') : (UI[D.meta.lang] ? D.meta.lang : 'it');
let U = ls('unit') === 'w' ? 'w' : 'b';
let LV = D.levelOrder.includes(ls('level')) ? ls('level') : 'module';
let SHOW = ['changed', 'moves', 'all'].includes(ls('show')) ? ls('show') : 'changed';
let sortKey = 'absd', sortDir = -1, sel = null, rowSpan = D.meta.rowSpan;
const t = (k, ...a) => { let s = UI[L][k]; if (s === undefined) s = UI.it[k] !== undefined ? UI.it[k] : k; a.forEach((v, i) => { s = s.split('{' + i + '}').join(v); }); return s; };
const tx = o => (o && typeof o === 'object') ? (o[L] !== undefined ? o[L] : o.it) : (o || '');
const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/[&<>"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const fi = n => String(Math.round(n)).replace(/\B(?=(\d{3})+(?!\d))/g, L === 'en' ? ',' : '.');
const sz = bytes => fi(U === 'w' ? bytes / 3 : bytes);
const un = () => t(U === 'w' ? 'u_words' : 'bytes');
const sgn = n => (n > 0 ? '+' : n < 0 ? '−' : '±') + sz(Math.abs(n));
const hx = a => '0x' + a.toString(16).toUpperCase().padStart(6, '0');
const b3 = pc => Math.floor((pc * 3 + 1) / 2);
const pctv = v => (v * 100).toFixed(1).replace('.', L === 'en' ? '.' : ',') + '%';
const FREE = 9, RESERVED = 10, HEXONLY = 11, UNMAPPED = 12;
const catLabel = i => tx(D.cats[i].label);
const swatch = i => `<span class="sw${i === HEXONLY ? ' hx' : ''}" style="${i === HEXONLY ? '' : 'background:var(--c' + i + ')'}"></span>`;
const css = () => { const s = getComputedStyle(document.documentElement); const o = {};
  ['surface','ink','ink2'].forEach(k => o[k] = s.getPropertyValue('--' + k).trim());
  o.c = []; for (let i = 0; i <= 12; i++) o.c.push(s.getPropertyValue('--c' + i).trim()); return o; };
const SIDE = {A: D.A, B: D.B};

/* ---------- testata e KPI ---------- */
function renderHead() {
  document.title = t('title');
  const line = (k, S) => `<b>${esc(t(k))}</b>: ${esc([S.files.map, S.files.elf, S.files.hex].filter(Boolean).join(' · '))} · ${esc(S.device || '')} · ${sz(S.totals.flash)} ${un()}`;
  $('subtitle').innerHTML = line('old', D.A) + '<br>' + line('new', D.B);
  const kpi = (l, k) => { const a = D.A.totals[k], b = D.B.totals[k];
    return `<div class="kpi"><div class="l">${esc(l)}</div><div class="v">${sz(a)} → ${sz(b)}</div><div class="d">${esc(un())} · ${esc(t('k_delta', sgn(b - a)))}</div></div>`; };
  $('kpis').innerHTML = kpi(t('k_flash'), 'flash') + kpi(t('k_used'), 'used') + kpi(t('k_free'), 'free') + kpi(t('k_maxfree'), 'maxfree');
  $('hA').innerHTML = `${esc(t('old'))} <span>${esc(D.A.device || '')} · ${esc(D.A.files.map)}</span>`;
  $('hB').innerHTML = `${esc(t('new'))} <span>${esc(D.B.device || '')} · ${esc(D.B.files.map)}</span>`;
}

/* ---------- tabella ---------- */
function rowsFor() {
  return D.levels[LV].items.map((it, i) => { const a = it.a ? it.a.bytes : 0, b = it.b ? it.b.bytes : 0, d = b - a;
    return {i, it, label: tx(it.label), alt: it.alt ? tx(it.alt) : '', st: it.st, pos: it.pos, a, b, d, absd: Math.abs(d),
      dp: it.a && a ? d / a : (it.b ? Infinity : 0), sa: it.a ? it.a.start : Infinity, sb: it.b ? it.b.start : Infinity,
      stl: t('st_' + it.st), posl: it.pos ? t('pos_' + it.pos) : ''}; });
}
const visible = r => SHOW === 'all' || r.st !== 'same' || r.pos === 'moved' || (SHOW === 'moves' && r.pos === 'shift');
const COLS = [
  {k: 'label', h: 'c_item', cls: 'w', f: r => esc(r.label) + (r.it.how === 'symbols' ? ` <span class="pill" title="${esc(t('by_sym', r.alt))}">${esc(t('by_sym', r.alt))}</span>` : '')},
  {k: 'stl', h: 'c_st', f: r => esc(r.stl)},
  {k: 'a', h: 'c_old', n: 1, f: r => r.it.a ? sz(r.a) : '–'},
  {k: 'b', h: 'c_new', n: 1, f: r => r.it.b ? sz(r.b) : '–'},
  {k: 'absd', h: 'c_d', n: 1, f: r => r.d ? sgn(r.d) : ''},
  {k: 'dp', h: 'c_dp', n: 1, f: r => r.d && isFinite(r.dp) ? (r.dp > 0 ? '+' : '−') + pctv(Math.abs(r.dp)) : ''},
  {k: 'sa', h: 'c_sa', n: 1, asc: 1, cls: 'a', f: r => r.it.a ? hx(r.sa) : ''},
  {k: 'sb', h: 'c_sb', n: 1, asc: 1, cls: 'a', f: r => r.it.b ? hx(r.sb) : ''},
  {k: 'posl', h: 'c_pos', f: r => esc(r.posl)}];
function renderTable() {
  const q = $('q').value.toLowerCase(), all = rowsFor();
  const rows = all.filter(r => visible(r) && (!q || (r.label + ' ' + r.alt).toLowerCase().includes(q)));
  const col = COLS.find(c => c.k === sortKey);
  rows.sort((x, y) => (col.n ? x[sortKey] - y[sortKey] : String(x[sortKey]).localeCompare(String(y[sortKey]))) * sortDir || y.absd - x.absd);
  $('count').textContent = t('count', fi(rows.length), fi(all.length));
  $('cmptab').innerHTML = '<tr>' + COLS.map(c => `<th class="s ${c.n ? 'n' : ''}" data-k="${c.k}">${esc(t(c.h))}${c.k === sortKey ? (sortDir < 0 ? ' ▾' : ' ▴') : ''}</th>`).join('') + '</tr>' +
    rows.map(r => `<tr class="click${r.i === sel ? ' sel' : ''}" data-i="${r.i}">` + COLS.map(c => `<td class="${c.cls || (c.n ? 'n' : '')}">${c.f(r)}</td>`).join('') + '</tr>').join('');
}
$('cmptab').addEventListener('click', ev => {
  const th = ev.target.closest('th[data-k]');
  if (th) { const k = th.dataset.k; if (k === sortKey) sortDir = -sortDir; else { const c = COLS.find(x => x.k === k); sortKey = k; sortDir = c.asc ? 1 : (c.n ? -1 : 1); } renderTable(); return; }
  const tr = ev.target.closest('tr[data-i]'); if (tr) { select(+tr.dataset.i, true); } });
$('q').oninput = renderTable;
$('level').onchange = ev => { LV = ev.target.value; lsSet('level', LV); sel = null; renderTable(); renderSel(); drawMaps(); };
$('show').onchange = ev => { SHOW = ev.target.value; lsSet('show', SHOW); renderTable(); };
function renderSelects() {
  $('level').innerHTML = D.levelOrder.map(l => `<option value="${l}"${l === LV ? ' selected' : ''}>${esc(t('lv_' + l))}</option>`).join('');
  $('show').innerHTML = ['changed', 'moves', 'all'].map(s => `<option value="${s}"${s === SHOW ? ' selected' : ''}>${esc(t('sh_' + s))}</option>`).join('');
  $('rowspan').innerHTML = [0x400, 0x800, 0x1000, 0x2000, 0x4000].map(v => `<option value="${v}"${v === rowSpan ? ' selected' : ''}>0x${v.toString(16).toUpperCase()}${v === D.meta.page ? ' ' + esc(t('one_page')) : ''}</option>`).join('');
}
$('rowspan').onchange = ev => { rowSpan = +ev.target.value; drawMaps(); };

/* ---------- mappe ---------- */
function makeMap(cv, S, side) {
  const ctx = cv.getContext('2d'); let G = {}, hatch = null;
  const runs = S.runs;
  const findRun = a => { let lo = 0, hi = runs.length - 1; while (lo <= hi) { const m = (lo + hi) >> 1, r = runs[m];
    if (a < r[0]) hi = m - 1; else if (a >= r[0] + r[1]) lo = m + 1; else return m; } return -1; };
  function geom() { const W = Math.max(300, cv.parentElement.clientWidth), gut = 62, rowH = 10, gap = 2, top = 4;
    const rows = Math.ceil(S.flashEnd / rowSpan); return {W, gut, rowH, gap, top, rows, plotW: W - gut - 4, H: top * 2 + rows * (rowH + gap)}; }
  function span(a0, a1, fill) { ctx.fillStyle = fill; let a = a0;
    while (a < a1) { const r = Math.floor(a / rowSpan), e = Math.min(a1, (r + 1) * rowSpan);
      const x0 = G.gut + (a - r * rowSpan) / rowSpan * G.plotW, x1 = G.gut + (e - r * rowSpan) / rowSpan * G.plotW;
      ctx.fillRect(x0, G.top + r * (G.rowH + G.gap), Math.max(x1 - x0, 1), G.rowH); a = e; } }
  function makeHatch(C) { const p = document.createElement('canvas'); p.width = p.height = 6; const c = p.getContext('2d');
    c.fillStyle = C.c[9]; c.fillRect(0, 0, 6, 6); c.strokeStyle = C.c[11]; c.lineWidth = 1.6; c.beginPath();
    c.moveTo(-1, 7); c.lineTo(7, -1); c.moveTo(-4, 4); c.lineTo(4, -4); c.moveTo(2, 10); c.lineTo(10, 2); c.stroke(); return ctx.createPattern(p, 'repeat'); }
  const fillOf = (C, cat) => cat === HEXONLY ? hatch : C.c[cat];
  function draw(ranges) { const C = css(); G = geom(); const dpr = window.devicePixelRatio || 1;
    cv.width = G.W * dpr; cv.height = G.H * dpr; cv.style.width = G.W + 'px'; cv.style.height = G.H + 'px';
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0); ctx.clearRect(0, 0, G.W, G.H); hatch = makeHatch(C);
    ctx.font = '10px ui-monospace,Consolas,monospace'; ctx.textBaseline = 'middle'; ctx.fillStyle = C.ink2;
    const step = G.rows > 120 ? 4 : 2;
    for (let r = 0; r < G.rows; r += step) ctx.fillText(hx(r * rowSpan), 4, G.top + r * (G.rowH + G.gap) + G.rowH / 2 + 0.5);
    ctx.globalAlpha = ranges ? 0.22 : 1;
    for (const r of runs) if (r[2] !== UNMAPPED) span(r[0], r[0] + r[1], fillOf(C, r[2]));
    ctx.globalAlpha = 1;
    if (ranges) for (const [a0, len] of ranges) { const a1 = a0 + len; let i = Math.max(0, findRun(a0));
      for (; i < runs.length && runs[i][0] < a1; i++) { const r = runs[i], s0 = Math.max(a0, r[0]), s1 = Math.min(a1, r[0] + r[1]);
        if (s1 > s0 && r[2] !== UNMAPPED) span(s0, s1, r[2] === FREE || r[2] === RESERVED ? C.ink2 : fillOf(C, r[2])); } }
  }
  function addrAt(ev) { const b = cv.getBoundingClientRect(), x = ev.clientX - b.left, y = ev.clientY - b.top;
    const r = Math.floor((y - G.top) / (G.rowH + G.gap)); if (r < 0 || r >= G.rows || x < G.gut || x > G.gut + G.plotW) return -1;
    const a = r * rowSpan + Math.floor((x - G.gut) / G.plotW * rowSpan / 2) * 2; return a < S.flashEnd ? a : -1; }
  function itemAt(r) { const lv = D.levels[LV]; if (r[3] >= 0) return lv['leaf' + side][r[3]];
    const g = lv['gap' + side][r[2]]; return g === undefined ? -1 : g; }
  const tip = $('tip');
  cv.addEventListener('mousemove', ev => { const a = addrAt(ev), i = a < 0 ? -1 : findRun(a); if (i < 0) { tip.style.display = 'none'; return; }
    const r = runs[i]; let h = `<b>${hx(a)}</b> <span class="k">· ${esc(catLabel(r[2]))}</span>`;
    if (r[3] >= 0) { h += `<br><span class="k">${esc(t('tip_section'))}</span> ${esc(S.secNames[S.leafSec[r[3]]])}`;
      h += `<br><span class="k">${esc(t('tip_module'))}</span> ${esc(S.modNames[S.leafMod[r[3]]])}`; }
    const it = itemAt(r); if (it >= 0) h += `<br><span class="k">${esc(t('tip_item'))}</span> <b>${esc(tx(D.levels[LV].items[it].label))}</b>`;
    tip.innerHTML = h; tip.style.display = 'block';
    const tw = tip.offsetWidth, th = tip.offsetHeight; let x = ev.clientX + 14, y = ev.clientY + 14;
    if (x + tw > innerWidth - 8) x = ev.clientX - tw - 14; if (y + th > innerHeight - 8) y = ev.clientY - th - 14;
    tip.style.left = Math.max(4, x) + 'px'; tip.style.top = Math.max(4, y) + 'px'; });
  cv.addEventListener('mouseleave', () => tip.style.display = 'none');
  cv.addEventListener('click', ev => { const a = addrAt(ev), i = a < 0 ? -1 : findRun(a); const it = i < 0 ? -1 : itemAt(runs[i]);
    select(it >= 0 ? it : null, false); });
  return {draw};
}
const MAP_A = makeMap($('mapA'), D.A, 'A'), MAP_B = makeMap($('mapB'), D.B, 'B');
function drawMaps() { const it = sel === null ? null : D.levels[LV].items[sel];
  MAP_A.draw(it ? (it.a ? it.a.ranges : []) : null); MAP_B.draw(it ? (it.b ? it.b.ranges : []) : null); }
function renderSel() { const bar = $('selbar'); if (sel === null) { bar.style.display = 'none'; return; }
  const it = D.levels[LV].items[sel], a = it.a ? it.a.bytes : 0, b = it.b ? it.b.bytes : 0;
  bar.style.display = 'flex';
  $('seltxt').innerHTML = `<b>${esc(tx(it.label))}</b> · ${esc(t('old'))} ${it.a ? sz(a) + ' @' + hx(it.a.start) : esc(t('absent'))} → ${esc(t('new'))} ${it.b ? sz(b) + ' @' + hx(it.b.start) : esc(t('absent'))} · ${esc(un())} ${b - a ? sgn(b - a) : ''}`; }
function select(i, scroll) { sel = i; renderSel(); renderTable(); drawMaps();
  if (scroll && i !== null) { const it = D.levels[LV].items[i], a = it.a ? it.a.start : (it.b ? it.b.start : 0);
    const cv = $('mapA'), y = cv.getBoundingClientRect().top + scrollY + 4 + Math.floor(a / rowSpan) * 12;
    scrollTo({top: Math.max(0, y - innerHeight / 3), behavior: 'smooth'}); } }
$('selclr').onclick = () => select(null, false);
function renderLegend() { $('legend').innerHTML = D.cats.map((c, i) => i).filter(i => i !== UNMAPPED).map(i => `<span>${swatch(i)}${esc(catLabel(i))}</span>`).join(''); }
function renderNotes() {
  const li = (lvl, txt) => `<li class="${lvl}">${lvl === 'warn' ? esc(t('warn_p')) : ''}${esc(txt)}</li>`;
  $('notes').innerHTML = D.notes.map(n => li(n.level, tx(n.text))).join('') +
    D.A.warn.map(w => li('warn', t('old') + ': ' + tx(w))).join('') + D.B.warn.map(w => li('warn', t('new') + ': ' + tx(w))).join('');
}

/* ---------- lingua e unità ---------- */
function renderAll() {
  document.documentElement.lang = L;
  document.querySelectorAll('#langs button').forEach(b => b.setAttribute('aria-pressed', b.dataset.l === L ? 'true' : 'false'));
  document.querySelectorAll('#units button').forEach(b => b.setAttribute('aria-pressed', b.dataset.u === U ? 'true' : 'false'));
  document.querySelectorAll('[data-t]').forEach(el => { el.textContent = t(el.dataset.t); });
  document.querySelectorAll('[data-tp]').forEach(el => { el.placeholder = t(el.dataset.tp); });
  document.querySelectorAll('[data-tt]').forEach(el => { el.title = t(el.dataset.tt); });
  renderHead(); renderSelects(); renderTable(); renderSel(); renderLegend(); renderNotes(); }
$('langs').addEventListener('click', ev => { const b = ev.target.closest('button[data-l]'); if (b) { L = b.dataset.l; lsSet('lang', L); renderAll(); } });
$('units').addEventListener('click', ev => { const b = ev.target.closest('button[data-u]'); if (b) { U = b.dataset.u; lsSet('unit', U); renderAll(); } });
addEventListener('resize', drawMaps);
matchMedia('(prefers-color-scheme: dark)').addEventListener('change', drawMaps);
renderAll();
drawMaps();
</script>
</body>
</html>
"""


# ----------------------------------------------------------------------------
# Riga di comando
# ----------------------------------------------------------------------------
def discover(inputs):
    found = {"map": None, "elf": None, "hex": None}
    pool = {"map": [], "elf": [], "hex": []}
    for p in inputs:
        if os.path.isdir(p):
            for root, dirs, files in os.walk(p):
                dirs[:] = [d for d in dirs if d not in (".git", "node_modules")]
                for fn in files:
                    ext = fn.rsplit(".", 1)[-1].lower() if "." in fn else ""
                    if ext in pool:
                        pool[ext].append(os.path.join(root, fn))
        elif os.path.isfile(p):
            ext = p.rsplit(".", 1)[-1].lower() if "." in p else ""
            if ext in found:
                found[ext] = p
            else:
                die("e_what", path=p)
        else:
            die("e_missing", path=p)

    def rank(path):
        low = path.replace("\\", "/").lower()
        return ("production" in low, "debug" not in low, os.path.getmtime(path))

    if not found["map"] and pool["map"]:
        found["map"] = max(pool["map"], key=rank)
    if found["map"]:
        stem = found["map"][:-4]
        for ext in ("elf", "hex"):
            if not found[ext]:
                same = [p for p in pool[ext] if p[:-4] == stem]
                if same:
                    found[ext] = same[0]
                elif pool[ext]:
                    found[ext] = max(pool[ext], key=rank)
        for ext in ("elf", "hex"):
            if not found[ext] and os.path.isfile(stem + "." + ext):
                found[ext] = stem + "." + ext
    return found


def analyze(files, args, rules, extra_dirs=()):
    """Legge map/elf/hex e restituisce il modello completo, gruppi compresi."""
    print("MAP: %s" % files["map"])
    print("ELF: %s" % (files["elf"] or loc("c_notgiven")))
    print("HEX: %s" % (files["hex"] or loc("c_notgiven")))
    mp = parse_map(files["map"])
    if not mp["osecs"]:
        die("e_bad_map")
    elf = Elf(files["elf"]) if files["elf"] else None
    hexw = parse_hex(files["hex"]) if files["hex"] else None
    M = build_model(mp, elf, hexw, args)
    starts = [os.path.dirname(os.path.abspath(files["map"]))] + list(extra_dirs)
    M["groups"], gnotes = assign_groups(M, load_project_dirs(find_project_configs(starts)), rules, args.groups or "")
    M["diag"].extend(gnotes)
    return M


def _build_label(path):
    path = os.path.abspath(path)
    return os.path.basename(os.path.dirname(path)) + "/" + os.path.basename(path)


def run_diff(args, rules):
    models, files_all = [], []
    for path in args.diff:
        files = discover([path])
        if not files["map"]:
            die("e_diff_map", path=path)
        dirs = [path] if os.path.isdir(path) else []
        models.append(analyze(files, args, rules, dirs))
        files_all.append(files)
    MA, MB = models
    fa, fb = files_all
    levels, data, notes = build_compare(MA, MB)
    print_compare(MA, MB, _build_label(fa["map"]), _build_label(fb["map"]), data, args.top)
    for lvl, txt in notes:
        print(("  ! " if lvl == "warn" else "  - ") + txt[LANG])
    print()
    out = args.out
    if not out:
        sa = os.path.splitext(os.path.basename(fa["map"]))[0]
        sb = os.path.splitext(os.path.basename(fb["map"]))[0]
        if sa == sb:
            pa = os.path.basename(os.path.dirname(os.path.abspath(fa["map"])))
            pb = os.path.basename(os.path.dirname(os.path.abspath(fb["map"])))
            out = "%s_%s_vs_%s.html" % (sa, pa, pb)
        else:
            out = "%s_vs_%s.html" % (sa, sb)
    data_out = export_compare(MA, MB, {k: os.path.basename(v) if v else "" for k, v in fa.items()},
                              {k: os.path.basename(v) if v else "" for k, v in fb.items()}, levels, data, notes)
    write_compare_html(out, data_out)
    print(loc("c_cmp_report", path=os.path.abspath(out)))
    if args.json:
        with open(args.json, "w", encoding="utf-8") as f:
            json.dump(data_out, f, ensure_ascii=False)
        print(loc("c_json", path=os.path.abspath(args.json)))
    return 0


def main(argv=None):
    global LANG, PAGE
    ap = argparse.ArgumentParser(
        description="Mappa dettagliata dell'occupazione flash per dsPIC33/PIC24 da .map + .elf + .hex (XC16 / XC-DSC).")
    ap.add_argument("inputs", nargs="*", help="file .map, .elf, .hex in qualsiasi ordine, oppure la cartella del progetto")
    ap.add_argument("--diff", nargs=2, metavar=("VECCHIA", "NUOVA"),
                    help="confronta due build: per ciascuna il .map (con .elf e .hex accanto) o la cartella del progetto")
    ap.add_argument("-o", "--out", help="report HTML da scrivere (default: nome del .map con estensione .html, "
                                         "nella cartella corrente)")
    ap.add_argument("--lang", choices=LANGS, default="it",
                    help="lingua iniziale del report e dei messaggi a terminale: it, en, de (default it); "
                         "nel report si cambia comunque dalla pagina")
    ap.add_argument("--json", help="salva anche i dati dell'analisi in JSON (utile per confrontare due build)")
    ap.add_argument("--explain", action="append", default=[], metavar="MODULO",
                    help="stampa, per i moduli il cui nome contiene MODULO, ogni sezione di input del .map e se e' "
                         "stata contata come flash o esclusa perche' RAM / debug (ripetibile)")
    ap.add_argument("--groups", metavar="REGOLE.json",
                    help="file JSON con regole di raggruppamento personalizzate (vedi l'intestazione dello script)")
    ap.add_argument("--page", type=lambda v: int(v, 0), default=0x800, metavar="UNITÀ_PC",
                    help="dimensione della pagina di erase in unità PC (default 0x800 = 1024 istruzioni, dsPIC33C/E)")
    ap.add_argument("--top", type=int, default=15, help="righe nelle classifiche stampate a terminale (default 15)")
    ap.add_argument("--flash-end", type=lambda s: int(s, 0), default=0,
                    help="primo indirizzo PC oltre la flash; di norma ricavato dal .map (es. 0x2C000)")
    ap.add_argument("--flash-region", action="append", default=[], metavar="NOME",
                    help="tratta come flash una regione del .gld che lo script non riconosce (ripetibile)")
    ap.add_argument("--ram-region", action="append", default=[], metavar="NOME",
                    help="tratta come RAM una regione del .gld (ripetibile)")
    args = ap.parse_args(argv)
    LANG = args.lang
    if args.page <= 0 or args.page % 2:
        die("e_page")
    PAGE = args.page
    for stream in (sys.stdout, sys.stderr):      # console Windows: niente errori sui caratteri non ASCII
        try:
            stream.reconfigure(errors="replace")
        except Exception:
            pass

    rules = load_rules(args.groups) if args.groups else None
    if args.diff:
        return run_diff(args, rules)
    if not args.inputs:
        ap.error("inputs")

    files = discover(args.inputs)
    if not files["map"]:
        die("e_no_map")
    M = analyze(files, args, rules, [p for p in args.inputs if os.path.isdir(p)])
    print_summary(M, args.top)
    for pattern in args.explain:
        print_explain(M, pattern)

    data = export_data(M, {k: os.path.basename(v) if v else "" for k, v in files.items()})
    out = args.out or os.path.splitext(os.path.basename(files["map"]))[0] + ".html"
    write_html(out, data)
    print(loc("c_report", path=os.path.abspath(out)))
    if args.json:
        with open(args.json, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False)
        print(loc("c_json", path=os.path.abspath(args.json)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
