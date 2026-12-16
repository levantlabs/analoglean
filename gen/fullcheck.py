# Independent check: FULL 11-transistor differential small-signal netlist (MNA, numpy),
# not the half circuit. Compare differential gain with the Lean formula A = gm1 X Y / D.
import numpy as np, random
random.seed(1)
def lean_A(p):
    X=p['gm5']+p['gmb5']+p['gds5']; Y=p['gm7']+p['gmb7']+p['gds7']+p['gds9']; g=p['gds1']+p['gds3']
    D=p['gL']*(X+g)*Y + p['gds5']*g*Y + p['gds7']*p['gds9']*(X+g)
    return p['gm1']*X*Y/D
def full_A(p, gds11, gmb1, mis=0.0):
    nodes=['P','F1','F2','O1','O2','X1','X2']; n={k:i for i,k in enumerate(nodes)}
    G=np.zeros((7,7)); I=np.zeros(7)
    def cond(a,b,g):
        for x,y,s in [(a,a,1),(b,b,1),(a,b,-1),(b,a,-1)]:
            if x is not None and y is not None: G[n[x],n[y]]+=s*g
    def vccs(d,s,cp,cn,gm):  # current gm*(v(cp)-v(cn)) from d to s ; cp/cn may be 'in+'... handled separately
        for node,sg in [(d,1),(s,-1)]:
            if node is None: continue
            for c,cs in [(cp,1),(cn,-1)]:
                if c is None: continue
                if c in n: G[n[node],n[c]]+=sg*cs*gm
                else: I[n[node]]-=sg*cs*gm*c_val[c]
    vin=1.0; c_val={'in+':vin/2,'in-':-vin/2}
    k=1+mis
    # M11 tail: P–gnd
    cond('P',None,gds11)
    for side,inp,F,O,Xn,sc in [(1,'in+','F1','O1','X1',k),(2,'in-','F2','O2','X2',1.0)]:
        # M1: drain F, source P, gate inp, bulk gnd
        vccs(F,'P',inp,'P',p['gm1']*sc); vccs(F,'P',None,'P',gmb1); cond(F,'P',p['gds1'])
        cond(F,None,p['gds3'])                          # M3
        # M5 PMOS: source F, drain O, gate gnd, bulk vdd(gnd): current S->D = (gm+gmb)vF + gds(vF-vO)
        vccs(F,O,F,None,p['gm5']+p['gmb5']); cond(F,O,p['gds5'])
        # M7 NMOS: drain O, source X, gate gnd: current D->S = (gm+gmb)(-vX) + gds(vO-vX)
        vccs(O,Xn,None,Xn,p['gm7']+p['gmb7']); cond(O,Xn,p['gds7'])
        cond(Xn,None,p['gds9']); cond(O,None,p['gL'])   # M9, load
    v=np.linalg.solve(G,I)
    return -(v[n['O1']]-v[n['O2']])/vin
box={'gm1':(1478,1999),'gm5':(714,966),'gm7':(1045,1414),'gmb5':(107,242),'gmb7':(156,354),
 'gds1':(13,20),'gds3':(16,25),'gds5':(16,25),'gds7':(13,20),'gds9':(6,10),'gL':(0,0.1)}
err=0; amin=1e9
for _ in range(20000):
    p={k:random.uniform(*b) for k,b in box.items()}
    a=lean_A(p); f=full_A(p, gds11=random.uniform(5,15), gmb1=random.uniform(200,400))
    err=max(err,abs(a-f)/a); amin=min(amin,f)
print('max rel diff full-netlist vs Lean formula: %.2e'%err)
print('min gain seen in 20k random samples: %.1f (Lean bound 900)'%amin)
p={k:(b[0] if k.startswith('gm') else b[1]) for k,b in box.items()}
print('worst corner: %.1f'%lean_A(p))
p={k:(b[0]+b[1])/2 for k,b in box.items()}
print('1%% gm1 mismatch changes diff gain by %.3f%% (symmetry assumption)'%(100*(full_A(p,10,300,0.01)/full_A(p,10,300)-1)))
