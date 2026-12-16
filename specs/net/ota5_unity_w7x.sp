* ota5_unity on the Sky130 Monte Carlo model's geometry (W = 7 um, L = 1 um only), expanded:
* M3, M4, M5, MB1 are each two separate W = 7 elements (named copies, delta v3 §5); no m= card.

M1   A   vcm P   0   nfet_01v8 W=7   L=1
M2   OUT OUT P   0   nfet_01v8 W=7   L=1
M3_1 A   A   vdd vdd pfet_01v8 W=7   L=1
M3_2 A   A   vdd vdd pfet_01v8 W=7   L=1
M4_1 OUT A   vdd vdd pfet_01v8 W=7   L=1
M4_2 OUT A   vdd vdd pfet_01v8 W=7   L=1
M5_1 P   VBN 0   0   nfet_01v8 W=7   L=1
M5_2 P   VBN 0   0   nfet_01v8 W=7   L=1
MB1_1 VBN VBN 0  0   nfet_01v8 W=7   L=1
MB1_2 VBN VBN 0  0   nfet_01v8 W=7   L=1

vdd  vdd 0   1.8
vcm  vcm 0   0.9
iref vdd VBN 20u
.end
