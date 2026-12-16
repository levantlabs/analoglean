* ota5_unity_cl: ota5_unity.sp with a 1 pF load capacitor CL (OUT to 0; open at DC), for the
* unity-gain-frequency spec (docs/net-checker-spec.md §13). Original:
* five-transistor OTA in unity-gain feedback (output tied to the inverting
* input), tail current mirrored from one NMOS diode fed by an ideal reference current.
* Sized by hand (nominal square law). Generality test: frozen before any
* method code existed.
* Geometry W, L in micrometres (sky130 convention, no unit suffix).
* Terminal order: drain gate source bulk. NMOS bulk at 0, PMOS bulk at vdd.
* Values of vdd, vcm and iref are ranged in ota5_unity.toml; the values here are nominal.

M1   A   vcm P   0   nfet_01v8 W=8   L=1
M2   OUT OUT P   0   nfet_01v8 W=8   L=1
M3   A   A   vdd vdd pfet_01v8 W=12  L=1
M4   OUT A   vdd vdd pfet_01v8 W=12  L=1
M5   P   VBN 0   0   nfet_01v8 W=16  L=1
MB1  VBN VBN 0   0   nfet_01v8 W=16  L=1

CL   OUT 0   1p

vdd  vdd 0   1.8
vcm  vcm 0   0.9
iref vdd VBN 20u
.end
