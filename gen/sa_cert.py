"""LEGACY: StrongARM certificates via certgen (StrongArm.lean). Run:
`.venv/bin/python gen/sa_cert.py` (prints the generated Lean text)."""
import sympy as sp, time
from certgen import certify
R=sp.Rational
# ---------- Part A: integration-phase handoff
rb,rc,t3,vc=sp.symbols('rb rc t3 vc')
u0=R(105,10000); dl=R(4,100)
PA=rb*(vc+u0)**2*(t3-dl) - rc*(vc-u0)**2*t3
boxA={rb:(R(98,100),R(102,100)), rc:(R(98,100),R(102,100)), t3:(R(445,1000),R(455,1000)), vc:(R(1,10),R(3,10))}
t=time.time()
srcA,nA=certify(PA,boxA,4,'sa_handoff_cert',{rb:'rb',rc:'rc',t3:'t3',vc:'vc'},
  "rc * ((vc - 21/2000) * (vc - 21/2000)) * t3 ≤ rb * ((vc + 21/2000) * (vc + 21/2000)) * (t3 - 1/25)")
print('A terms',nA,round(time.time()-t,1),'s'); open('certA.lean','w').write(srcA)
# ---------- Part B: regeneration barrier
vx,bp5,bp6,bn3,bn4,cx,cy,vtp5,vtp6,vtn3,vtn4,vdd=sp.symbols('vx bp5 bp6 bn3 bn4 cx cy vtp5 vtp6 vtn3 vtn4 vdd')
def g(v,bp,bn,vtp,vtn): return bp/2*(vdd-v-vtp)**2 - bn/2*(v-vtn)**2
m=R(3,1000)
PB=cx*g(vx,bp6,bn4,vtp6,vtn4) - cy*g(vx+dl,bp5,bn3,vtp5,vtn3) - m
mm=(R(98,100),R(102,100))
boxB={vx:(R(65,100),R(106,100)),bp5:mm,bp6:mm,bn3:mm,bn4:mm,cx:mm,cy:mm,
 vtp5:(R(495,1000),R(505,1000)),vtp6:(R(495,1000),R(505,1000)),vtn3:(R(445,1000),R(455,1000)),vtn4:(R(445,1000),R(455,1000)),
 vdd:(R(175,100),R(185,100))}
names={s:str(s) for s in boxB}
t=time.time()
concl=("3/1000 + cy * (bp5/2 * ((vdd - (vx + 1/25) - vtp5) * (vdd - (vx + 1/25) - vtp5)) - bn3/2 * ((vx + 1/25 - vtn3) * (vx + 1/25 - vtn3)))"
       " ≤ cx * (bp6/2 * ((vdd - vx - vtp6) * (vdd - vx - vtp6)) - bn4/2 * ((vx - vtn4) * (vx - vtn4)))")
for deg in [4,5]:
    try:
        srcB,nB=certify(PB,boxB,deg,'sa_barrier_cert',names,concl); print('B deg',deg,'terms',nB,round(time.time()-t,1),'s'); break
    except RuntimeError as e: print('B deg',deg,e)
open('certB.lean','w').write(srcB)
