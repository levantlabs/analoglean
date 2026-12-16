"""LEGACY (pre-certgen): LP search for the 96-term gain certificate of FoldedCascode.lean.
Run: `.venv/bin/python gen/hand2.py 900 3` (gain bound T, product degree); writes lp.pkl and
cert_<T>.pkl into the current directory (gitignored). Then gen/emit.py turns cert_900.pkl into
cert_body.lean. Superseded by gen/certgen.py.
"""
import os
import sympy as sp, itertools, numpy as np, sys, pickle
from fractions import Fraction as Fr
from scipy.optimize import linprog
if len(sys.argv) != 3:
    sys.exit(__doc__)
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'solve.py')).read().split("print('D terms'")[0])
X=gm5+gmb5+gds5; Y=gm7+gmb7+gds7+gds9
box={ gm1:(1478,1999), gm5:(714,966), gm7:(1045,1414), gmb5:(107,242), gmb7:(156,354),
 gds1:(13,20), gds3:(16,25), gds5:(16,25), gds7:(13,20), gds9:(6,10), gL:(0,sp.Rational(1,10))}
T=int(sys.argv[1]); deg=int(sys.argv[2])
V=list(box); U=[sp.Symbol('u_'+str(v)) for v in V]
P=sp.expand(gm1*X*Y - T*D)
Pu=sp.expand(P.subs({v:box[v][0]+(box[v][1]-box[v][0])*u for v,u in zip(V,U)}))
Pp=sp.Poly(Pu,*U)
scale=max(abs(c) for c in Pp.coeffs()); print('scale',scale)
facs=[]
for u in U: facs+= [u, 1-u]
cols=[c for d in range(deg+1) for c in itertools.combinations_with_replacement(range(len(facs)),d)]
# skip u*(1-u) same-var pairs? keep all
polys=[]
for c in cols:
    e=sp.Integer(1)
    for i in c: e*=facs[i]
    polys.append(sp.Poly(sp.expand(e),*U).as_dict())
mons=sorted(set(m for p in polys for m in p)|set(Pp.as_dict()))
idx={m:i for i,m in enumerate(mons)}
Aeq=np.zeros((len(mons),len(cols)))
for j,p in enumerate(polys):
    for m,c in p.items(): Aeq[idx[m],j]=float(c)
beq=np.zeros(len(mons))
for m,c in Pp.as_dict().items(): beq[idx[m]]=float(c/scale)
res=linprog(np.ones(len(cols)),A_eq=Aeq,b_eq=beq,bounds=(0,None),method='highs-ds')
print(res.status,res.message)
if res.status: sys.exit()
x=res.x; supp=[j for j in range(len(cols)) if x[j]>1e-10]; print('support',len(supp))
pickle.dump(dict(cols=cols,supp=supp,x=x,mons=mons,T=T,deg=deg),open('lp.pkl','wb'))
# exact solve on support
rows=[[Fr(int(polys[j].get(m,0))) for j in supp] for m in mons]
rhs=[Fr(sp.Rational(Pp.as_dict().get(m,0)/scale).p, sp.Rational(Pp.as_dict().get(m,0)/scale).q) for m in mons]
n=len(supp); A=[r+[b] for r,b in zip(rows,rhs)]; piv=[]; r=0
for c in range(n):
    p=next((i for i in range(r,len(A)) if A[i][c]!=0),None)
    if p is None: continue
    A[r],A[p]=A[p],A[r]; pv=A[r][c]; A[r]=[v/pv for v in A[r]]
    for i in range(len(A)):
        if i!=r and A[i][c]!=0:
            f=A[i][c]; A[i]=[a-f*b for a,b in zip(A[i],A[r])]
    piv.append(c); r+=1
cons=all(all(v==0 for v in A[i]) for i in range(r,len(A)))
print('consistent',cons,'rank',len(piv),'n',n)
if cons and len(piv)==n:
    sol=[A[i][-1] for i in range(n)]
    print('neg',sum(v<0 for v in sol),'min',float(min(sol)))
    pickle.dump(dict(sol=sol,supp=[cols[j] for j in supp],scale=scale,T=T),open(f'cert_{T}.pkl','wb'))
