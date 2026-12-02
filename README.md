# EasyHexLayoutViewer

Strumenti per analizzare e modificare l'occupazione della flash dei dsPIC33 / PIC24 (toolchain Microchip XC16 / XC-DSC).

| Strumento | A cosa serve |
|---|---|
| `DSPIC/dsPIC_FlashMap.py` | Mappa dettagliata della flash da `.map` + `.elf` + `.hex`: categorie, gruppi, moduli, simboli, layout; confronto tra due build con `--diff`. |
| `DSPIC/dsPIC_HexCopy.html` | Interfaccia offline nel browser per copiare aree di memoria da un `.hex` a un altro (o dentro lo stesso). |
| `DSPIC/dsPIC_HexCopy.py` | Stessa copia da riga di comando; riesegue il file di operazioni salvato dall'interfaccia. |

Esempi:

```
python DSPIC/dsPIC_FlashMap.py MioProgetto.X
python DSPIC/dsPIC_FlashMap.py --diff vecchia/fw.map nuova/fw.map
python DSPIC/dsPIC_HexCopy.py sorgente.hex destinazione.hex --copy 0x4000-0x7FFE:0xC000
python DSPIC/dsPIC_HexCopy.py sorgente.hex destinazione.hex --ops destinazione_ops.json
```

Gli indirizzi sono indirizzi PC del dsPIC, come nel `.map`: un'istruzione occupa 2 unità PC, 3 byte reali di flash e 4 byte nel `.hex`. Tutti gli script usano solo la libreria standard di Python 3.7+.


| Misura	| Valore |
|---|---|
| Istruzioni | (parole da 24 bit)	3.790 |
| Unità PC | 7.580 |
| Spazio di indirizzamento / .hex	| 15.160 byte |
| Flash reale	| 11.370 byte |
