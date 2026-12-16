* ota5_open: five-transistor OTA open loop (gain probe), inputs on separate sources vinp
* (M1, non-inverting) and vinn (M2, inverting). The ranges format has independent sources only;
* vinp = vinn + vid cannot be expressed. Single-ended output OUT, no feedback.
* Geometry W, L in micrometres (sky130 convention, no unit suffix).
* Terminal order: drain gate source bulk. NMOS bulk at 0, PMOS bulk at vdd.
* Values of the sources are ranged in this file's .toml; the values here are nominal.

M1   A   vinp P   0   nfet_01v8 W=8   L=1
M2   OUT vinn P   0   nfet_01v8 W=8   L=1
M3   A   A   vdd vdd pfet_01v8 W=12  L=1
M4   OUT A   vdd vdd pfet_01v8 W=12  L=1
M5   P   VBN 0   0   nfet_01v8 W=16  L=1
MB1  VBN VBN 0   0   nfet_01v8 W=16  L=1

vdd  vdd 0   1.8
vinp vinp 0  0.9
vinn vinn 0  0.9
iref vdd VBN 20u
.end
