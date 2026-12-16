* cmos_latch: two cross-coupled CMOS inverters (PMOS wells on vdd, NMOS bulks on ground).
* Three DC states: X high / Y low, X low / Y high, and the metastable point near vdd/2
* (spec §14, all DC states). Terminal order: drain gate source bulk. vdd is ranged in
* cmos_latch.toml.
MN1 X  Y  0   0   nfet_01v8 W=1 L=0.5
MP1 X  Y  vdd vdd pfet_01v8 W=4 L=0.5
MN2 Y  X  0   0   nfet_01v8 W=1 L=0.5
MP2 Y  X  vdd vdd pfet_01v8 W=4 L=0.5
vdd vdd 0 1.8
.end
