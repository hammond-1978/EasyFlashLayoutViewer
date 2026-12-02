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

# How to measure sizes in dsPIC architecture

## Original message
si viene da un tuo report. Faccio una serie di affermazioni, conferma o correggile:

quindi 11370 è l'occupazione reale in bytes del modulo.
L'unità di indirizzamento è l'unità PC
L'unità PC è la word (2 bytes)
L'rganizzazione in memoria è a longword (quindi 2 words) ove l'ultimo byte è il phantom

## Claude Reply
Le prime due sono giuste, la terza va corretta e la quarta è giusta con una precisazione.

1. Sì, con due esclusioni. 11.370 sono byte reali di flash, ma solo quelli attribuiti al modulo. Restano fuori i valori iniziali delle sue variabili, che stanno in .dinit sotto data_init, e l'eventuale padding.
2. Sì. Gli indirizzi di program memory sono in unità PC, come nel .map e nel .gld.
3. Da correggere. Un'unità PC non è la word da 24 bit: è metà di una istruzione. Nello spazio di indirizzamento un'unità PC è una locazione da 16 bit, quindi "2 byte" è giusto in quel senso. Ma le due locazioni di una istruzione non sono uguali:
- l'indirizzo pari contiene i 16 bit bassi, 2 byte reali;
- l'indirizzo dispari contiene gli 8 bit alti più il phantom, cioè 1 byte reale e 1 inesistente.
Per questo in media un'unità PC vale 1,5 byte reali, non 2.

4. Sì, nella vista "indirizzi". Ogni istruzione occupa 2 unità PC, 32 bit di spazio di indirizzamento, e l'ultimo byte è il phantom: non esiste e in lettura vale 0. Il .hex e l'ELF usano questa vista, per questo lì un'istruzione occupa 4 byte. Nel silicio invece la parola è larga 24 bit e basta, non ci sono 32 bit con uno mancante.

| Misura	| Valore |
|---|---|
| Istruzioni | (parole da 24 bit)	3.790 |
| Unità PC | 7.580 |
| Spazio di indirizzamento / .hex	| 15.160 byte |
| Flash reale	| 11.370 byte |
