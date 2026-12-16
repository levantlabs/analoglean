* latch: two resistor-loaded NMOS inverters, cross-coupled. Three DC states: X high / Y low,
* X low / Y high, and the metastable symmetric point (spec §14, all DC states).
* Terminal order: drain gate source bulk. Values of vdd are ranged in latch.toml.
M1  X  Y  0  0  nfet_01v8 W=4 L=1
M2  Y  X  0  0  nfet_01v8 W=4 L=1
R1  vdd X 20k
R2  vdd Y 20k
vdd vdd 0 1.8
.end
