"""LEGACY (pre-certgen): symbolic KCL derivation of the folded-cascode gain (FoldedCascode.lean).
Prints the gain's numerator and denominator. Run: `.venv/bin/python gen/solve.py`. hand2.py
executes the part before the `D terms` print.
"""
import sympy as sp
gm1,gds1,gds3,gm5,gmb5,gds5,gm7,gmb7,gds7,gds9,gL,vin=sp.symbols('gm1 gds1 gds3 gm5 gmb5 gds5 gm7 gmb7 gds7 gds9 gL vin',positive=True)
vF,vO,vX=sp.symbols('vF vO vX')
i1=gm1*vin+gds1*vF
i5=(gm5+gmb5)*vF+gds5*(vF-vO)
i7=-(gm7+gmb7)*vX+gds7*(vO-vX)
eqs=[i1+gds3*vF+i5, i5-i7-gL*vO, i7-gds9*vX]
M,b=sp.linear_eq_to_matrix(eqs,[vF,vO,vX])
D=sp.expand(M.det())
MO=M.copy(); MO[:,1]=b
NO=sp.expand(MO.det())
print('D terms',len(D.as_ordered_terms())); print('D =',D)
print('NO =',sp.factor(NO))
A=sp.simplify(-NO/D/vin)
print('A =',A)
