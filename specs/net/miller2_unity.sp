* miller2_unity: two-stage Miller-compensated op-amp in unity-gain feedback (output tied to the
* inverting input M1.g). First stage: NMOS pair M1/M2, PMOS mirror M3/M4, tail M5; second stage:
* PMOS common source M6 with NMOS current sink M7; bias diode MB1 fed by an ideal reference
* current. The deck was fixed before the frequency checks were written.
* Compensation Cc (A2 to OUT, plain, no nulling resistor) and load CL (OUT to 0): capacitors are
* open circuits at DC (ignored by the DC and gain theorems); sampled PM 54-60 deg with Meyer caps
* (a float sample, not a theorem).
* Geometry W, L in micrometres (sky130 convention). Terminal order: drain gate source bulk.
* NMOS bulk at 0, PMOS bulk at vdd. vdd, vcm and iref are ranged in miller2_unity.toml.

* ---- first stage (A2 = first-stage output, drives M6)
M1   A   OUT P   0   nfet_01v8 W=8   L=1
M2   A2  vcm P   0   nfet_01v8 W=8   L=1
M3   A   A   vdd vdd pfet_01v8 W=12  L=1
M4   A2  A   vdd vdd pfet_01v8 W=12  L=1
M5   P   VBN 0   0   nfet_01v8 W=16  L=1

* ---- second stage
M6   OUT A2  vdd vdd pfet_01v8 W=120 L=1
M7   OUT VBN 0   0   nfet_01v8 W=80  L=1

* ---- bias
MB1  VBN VBN 0   0   nfet_01v8 W=16  L=1

* ---- compensation and load (open at DC)
Cc   A2  OUT 1.5p
CL   OUT 0   2p

vdd  vdd 0   1.8
vcm  vcm 0   0.9
iref vdd VBN 20u
.end
