* ptat_diode: self-biased PTAT current cell (beta multiplier with diodes Q1, Q2 = 8 x Q1) plus a
* VBE + I·R2 output (2026-12-10). Target of docs/net-checker-spec.md §17: DC check only; no
* startup circuit, so it also has a dead state (the [start] seed picks the on-state).
M1 Y  Y  vdd vdd pfet_01v8 W=16 L=1
M2 X  Y  vdd vdd pfet_01v8 W=16 L=1
M5 OUT Y vdd vdd pfet_01v8 W=16 L=1
M3 X  X  A   0   nfet_01v8 W=32 L=1
M4 Y  X  B   0   nfet_01v8 W=32 L=1
R1 B  C  8k
R2 OUT E 30k
D1 A  0  dq 1
D2 C  0  dq 8
D3 E  0  dq 1
vdd vdd 0 1.8
.end
