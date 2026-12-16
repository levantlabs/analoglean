* fc_open: folded cascode open loop (gain probe), inputs on separate sources vinp (M1)
* and vinn (M2, the former feedback input). Independent sources only.
* Single-ended output OUT.
* Geometry W, L in micrometres (sky130 convention, no unit suffix). W = (W/L) * L.
* Terminal order: drain gate source bulk. NMOS bulk at 0, PMOS bulk at vdd.
* Values of the sources are ranged in this file's .toml; the values here are nominal.

* ---- main amplifier
M1   F1  vinp P   0   nfet_01v8 W=25   L=0.5
M2   F2  vinn P   0   nfet_01v8 W=25   L=0.5
M3   F1  VBP vdd vdd pfet_01v8 W=100  L=1
M4   F2  VBP vdd vdd pfet_01v8 W=100  L=1
M5   O1  VB2 F1  vdd pfet_01v8 W=25   L=0.5
M6   OUT VB2 F2  vdd pfet_01v8 W=25   L=0.5
M7   O1  VB3 X1  0   nfet_01v8 W=12.5 L=0.5
M8   OUT VB3 X2  0   nfet_01v8 W=12.5 L=0.5
M9   X1  O1  0   0   nfet_01v8 W=20   L=1
M10  X2  O1  0   0   nfet_01v8 W=20   L=1
M11  P   VBN 0   0   nfet_01v8 W=40   L=1

* ---- bias network (one reference current)
MB1  VBN VBN 0   0   nfet_01v8 W=4    L=1
MB2  VBP VBN 0   0   nfet_01v8 W=4    L=1
MB3  VBP VBP vdd vdd pfet_01v8 W=10   L=1
MB4  VB2 VBN 0   0   nfet_01v8 W=4    L=1
MB6  VB2 VB2 vdd vdd pfet_01v8 W=0.7  L=0.5
MB5  VB3 VBP vdd vdd pfet_01v8 W=10   L=1
MB7a Y   VB3 0   0   nfet_01v8 W=1    L=1
MB7b VB3 VB3 Y   0   nfet_01v8 W=2.5  L=0.5

* ---- sources (SPICE units: V, A); current flows from vdd through iref into VBN
vdd  vdd 0   1.8
vinp vinp 0 0.95
vinn vinn 0 0.95
iref vdd VBN 20u
.end
