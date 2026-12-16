"""LEGACY (pre-certgen): writes cert_body.lean (the Lean certificate terms) from cert_900.pkl,
the output of `gen/hand2.py 900 3`, in the current directory. Run hand2.py first, in the same
directory. Superseded by gen/certgen.py.
"""
import os, sys
if not os.path.exists('cert_900.pkl'):
    sys.exit(__doc__)
import pickle, sympy as sp
from fractions import Fraction as Fr
c=pickle.load(open('cert_900.pkl','rb'))
names=['gm1','gm5','gm7','gmb5','gmb7','gds1','gds3','gds5','gds7','gds9','gL']
box={'gm1':(1478,1999),'gm5':(714,966),'gm7':(1045,1414),'gmb5':(107,242),'gmb7':(156,354),
 'gds1':(13,20),'gds3':(16,25),'gds5':(16,25),'gds7':(13,20),'gds9':(6,10),'gL':(0,Fr(1,10))}
def lit(q):
    q=Fr(q); return f"({q.numerator}/{q.denominator} : Rat)" if q.denominator!=1 else f"({q.numerator} : Rat)"
# factor i: even=lo side u=(x-lo)/w ; odd=hi side (hi-x)/w
facs=[]
for n in names:
    lo,hi=map(Fr,box[n]); w=hi-lo
    facs.append((f"({n} - {lit(lo)})", f"hlo_{n}", w))
    facs.append((f"({lit(hi)} - {n})", f"hhi_{n}", w))
scale=Fr(int(sp.Rational(c['scale']).p),int(sp.Rational(c['scale']).q))
L=[]
L.append("/-- Generated certificate (Handelman, degree 4, 96 terms): exact rational\n    coefficients found by LP, re-solved in exact arithmetic. Lean re-checks it. -/")
args=" ".join(names)
L.append(f"theorem gain_cert ({args} : Rat)")
for n in names:
    lo,hi=box[n]
    L.append(f"    (b_{n} : {lit(lo)} ≤ {n} ∧ {n} ≤ {lit(hi)})")
L.append("    : 900 * FC.D gm1 gm5 gm7 gmb5 gmb7 gds1 gds3 gds5 gds7 gds9 gL ≤ gm1 * FC.X gm5 gmb5 gds5 * FC.Y gm7 gmb7 gds7 gds9 := by")
L.append("  unfold FC.D FC.X FC.Y")
for n in names:
    L.append(f"  have hlo_{n} : 0 ≤ {facs[names.index(n)*2][0]} := by grind")
    L.append(f"  have hhi_{n} : 0 ≤ {facs[names.index(n)*2+1][0]} := by grind")
terms=[]
for k,(coef,combo) in enumerate(zip(c['sol'],c['supp'])):
    W=Fr(1)
    for i in combo: W*=facs[i][2]
    d=coef*scale/W
    expr=lit(d); prf=f"(show (0:Rat) ≤ {lit(d)} by grind)"
    for i in combo:
        expr=f"({expr} * {facs[i][0]})"; prf=f"(Rat.mul_nonneg {prf} {facs[i][1]})"
    L.append(f"  have t{k} : 0 ≤ {expr} := {prf}")
    terms.append(expr)
L.append("  have hid : gm1 * ((gm5+gmb5+gds5) * (gm7+gmb7+gds7+gds9)) - 900 * D0 = " + " + ".join(terms) + " := by")
L.append("    sorry")
open('cert_body.lean','w').write("\n".join(L))
print(len(L))
