* beta_mult: beta-multiplier (constant-gm) self-biased current reference, no startup circuit.
* M1 diode (node G), M2 = 4x M1 with source degeneration R (node S); PMOS 1:1 mirror M3/M4,
* diode on the M2 side (node P). Expected DC solutions: the on-state (I about 20 uA at 27 C) and
* the dead state (all devices off; with the Level-1 model it is a continuum, not a point).
* On-state proven in AnalogLeanCerts/BetaMult.lean (dc); other states not excluded.
* Terminal order: drain gate source bulk.
M1 G  G  0   0   nfet_01v8 W=2 L=0.5
M2 P  G  S   0   nfet_01v8 W=8 L=0.5
M3 G  P  vdd vdd pfet_01v8 W=4 L=0.5
M4 P  P  vdd vdd pfet_01v8 W=4 L=0.5
R1 S  0  4.6k
vdd vdd 0 1.8
.end
