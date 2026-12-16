"""LEGACY: independent numeric checks of the StrongARM results (corner sweeps, transient ODE).
Run: `.venv/bin/python gen/sa_check.py`."""
import itertools, numpy as np
from scipy.integrate import solve_ivp
# --- A: worst-case handoff lead over the mismatch box (dense corners + vc grid)
def lead(rb,rc,t3,vc,dvt,vid):
    u=(vid-dvt)/2; I1=rb*(vc+u)**2; I2=(vc-u)**2 if vc>u else 0
    return t3 - I2*rc*t3/I1
def worstA(vid):
    return min(lead(rb,rc,t3,vc,dvt,vid) for rb in [.98,1.02] for rc in [.98,1.02] for t3 in [.445,.455]
               for vc in np.linspace(.1,.3,41) for dvt in [-.005,.005])
for vid in [0.010,0.015,0.020,0.026,0.040]:
    print('Vid=%2.0f mV  worst handoff lead = %6.2f mV'%(vid*1e3, worstA(vid)*1e3))
# --- B: simulate regeneration ODE from the barrier line with worst-case-ish mismatch
def g(v,bp,bn,vtp,vtn,vdd): return bp/2*(vdd-v-vtp)**2 - bn/2*(v-vtn)**2
rng=np.random.default_rng(0); flips=0; minlead=1
for k in range(3000):
    p=dict(bp5=rng.choice([.98,1.02]),bp6=rng.choice([.98,1.02]),bn3=rng.choice([.98,1.02]),bn4=rng.choice([.98,1.02]),
           cx=rng.choice([.98,1.02]),cy=rng.choice([.98,1.02]),vtp5=rng.choice([.495,.505]),vtp6=rng.choice([.495,.505]),
           vtn3=rng.choice([.445,.455]),vtn4=rng.choice([.445,.455]),vdd=rng.uniform(1.75,1.85))
    vx0=rng.uniform(.65,1.06)
    def f(t,s):
        vx,vy=s
        return [g(vy,p['bp5'],p['bn3'],p['vtp5'],p['vtn3'],p['vdd'])/p['cx'], g(vx,p['bp6'],p['bn4'],p['vtp6'],p['vtn4'],p['vdd'])/p['cy']]
    def leave(t,s): return min(s[0]-.65, 1.10-s[1])   # stop when leaving band
    leave.terminal=True
    sol=solve_ivp(f,[0,20],[vx0,vx0+0.04],events=leave,max_step=0.01)
    d=sol.y[1]-sol.y[0]; minlead=min(minlead,d.min())
    if d.min()<0.04-1e-9: flips+=1
print('regeneration sims: %d of 3000 lost the 40 mV lead inside the band; min lead %.2f mV'%(flips,minlead*1e3))
# --- and a counterexample: 20 mV lead with bad mismatch
p=dict(bp5=1.02,bp6=.98,bn3=.98,bn4=1.02,cx=1.02,cy=.98,vtp5=.495,vtp6=.505,vtn3=.455,vtn4=.445,vdd=1.85)
best=None
for vx0 in np.linspace(.65,1.04,40):
    d=0.02
    h=p['cx']*g(vx0,p['bp6'],p['bn4'],p['vtp6'],p['vtn4'],p['vdd'])-p['cy']*g(vx0+d,p['bp5'],p['bn3'],p['vtp5'],p['vtn3'],p['vdd'])
    if h<0: best=vx0; break
print('with only a 20 mV lead, a mismatch corner shrinks it at V_X = %.3f V'%best if best else 'no 20mV counterexample')
