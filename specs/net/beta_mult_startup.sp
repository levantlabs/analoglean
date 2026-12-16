* beta_mult_startup: the beta multiplier of beta_mult.sp with a startup circuit.
* RS pulls node X up; M5 (gate G) pulls X down once the reference is on. While G is low, MS
* (gate X) conducts from P into G: it pulls the mirror gate down and injects current into the
* M1 branch. At the on-state X is low and MS is off (startup contract: injection only while off).
* All DC states are proven at two parameter points only (BetaMultStartupNom, BetaMultStartupCold).
* Design fact (float model, Level1T, measured 2026-12-10): M2's overdrive (vgs - vt) at the
* on-state falls to about 45 mV at the corner n.vt0 = 0.40 V, T = -40 C, n.mucox = 330,
* p.mucox = 63, vdd = 1.85 V. There a few mV on G and S change M2's gm by about 15 %. The loop
* gain of the bias loop is not close to 1 (return ratio at G 0.62-0.64 at every corner), but in
* the one-node equation at G left after eliminating the other nodes the terms cancel to 8-9 % of
* their absolute sum, so interval enclosures need very small boxes: no all-states certificate
* closes over the full ranges of this deck yet.
* Terminal order: drain gate source bulk.
M1 G  G  0   0   nfet_01v8 W=2 L=0.5
M2 P  G  S   0   nfet_01v8 W=8 L=0.5
M3 G  P  vdd vdd pfet_01v8 W=4 L=0.5
M4 P  P  vdd vdd pfet_01v8 W=4 L=0.5
R1 S  0  4.6k
RS vdd X 200k
M5 X  G  0   0   nfet_01v8 W=2 L=0.5
MS P  X  G   0   nfet_01v8 W=1 L=0.5
vdd vdd 0 1.8
.end
