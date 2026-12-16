* beta_mult_startup_pd: the beta multiplier of beta_mult.sp with a one-sided startup that
* pulls node P down while the reference is off (topology fixed 2026-12-10).
* RS pulls X up; M5 (gate G) pulls X down once the reference is on. While G is low, X is high
* and MS conducts from P to ground: the PMOS mirror turns on and lifts G. At the on-state X is
* low and MS is off; the startup branch then draws vdd/RS (under 1 uA).
* Terminal order: drain gate source bulk.
M1 G  G  0   0   nfet_01v8 W=2 L=0.5
M2 P  G  S   0   nfet_01v8 W=8 L=0.5
M3 G  P  vdd vdd pfet_01v8 W=4 L=0.5
M4 P  P  vdd vdd pfet_01v8 W=4 L=0.5
R1 S  0  4.6k
RS vdd X 2meg
M5 X  G  0   0   nfet_01v8 W=1 L=0.5
MS P  X  0   0   nfet_01v8 W=1 L=2
vdd vdd 0 1.8
.end
