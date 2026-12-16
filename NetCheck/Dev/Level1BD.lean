import NetCheck.Dev.Level1T

/-!
# The Level1BD instance of the device record (third model)

The checker side of `Net.Dev.Level1BD.model`: Level1T with a bulk-charge factor `m` and DIBL
`σ` (the record's two model parameters, tech constants `2` and `3`; each a constant or a
ranged external parameter):

* `vt = vt0 − κ·(T − T0) + η·vsb − σ·vds`, `d = vgs − vt`;
* region forms `(u, vds)` with `u = d·(1/m)`, the saturation voltage (`bdOver`: `scale(d, md,
  mn)` for a constant `m ≥ 1`, else `mul(d, una(recip 0, ·))`); the guards and specs are
  Level1T's on `(u, vds)`: `u > 0` is `d > 0`, and `vds − u` is the headroom `vds − vdsat`;
* `k = µCox·θ·W/L`, `s = 1 + λ·vds`; saturation `k·d·u/2·s` (`= k·d²/(2m)·s`), triode
  `k·(d·vds − m·vds²/2)·s`;
* with `a = ∂I/∂d`: `gm = a`, `gds = σ·a + ∂I/∂vds` at fixed `d`, `gsb = −η·a`.

Slots: `µCox, vt0, η`; tech constants `κ, λ0`, then `m`, `σ`. The operation order is the
Python model module's (`gen/net/devmodels/level1bd.py`).
-/

namespace NetCheck.Dev

/-- `v·X` for a model parameter: `scale(X, n, d)` for a constant `n/d`, `mul(F, X)` for a form. -/
def bdTimes {α : Type} (ar : Ar α) (X : α) : TechVal α → α
  | .q q => ar.scale X q.num q.den
  | .f F => ar.mul F X

/-- `X·(1/v)`: `scale(X, d, n)` for a constant `n/d ≥ 1`, `mul(X, una(recip 0, V))` for a form,
and `mul(X, una(recip 0, constQ(v)))` for a constant below 1. -/
def bdOver {α : Type} (ar : Ar α) (X : α) : TechVal α → α
  | .q q => if (q.den : Int) ≤ q.num then ar.scale X q.den q.num
            else ar.mul X (ar.una (.recip 0) (ar.constQ q))
  | .f F => ar.mul X (ar.una (.recip 0) F)

/-- `d = vgs − (vt0 − κ·Tm + η·vsb − σ·vds)` from the bias forms `b = (vgs, vds, vsb)`. -/
def bdD {α : Type} (ar : Ar α) (di : DevIn α) (b : α × α × α) : α :=
  let vt := l1vt ar (di.P.getD 1 ar.zero) (di.Dv.getD 1 ar.zero) (di.P.getD 2 ar.zero) b.2.2
    (di.tc.getD 0 (.q 0))
  ar.sub b.1 (ar.sub vt (bdTimes ar b.2.1 (di.tc.getD 3 (.q 0))))

/-- The overdrive `d` of a device. -/
def bdDev {α : Type} (ar : Ar α) (di : DevIn α) : α :=
  bdD ar di (biasForms ar di.pol di.xd di.xg di.xs di.xb)

/-- `(u, vds)`: `u = d·(1/m)` (vdsat) and `vds`. -/
def bdDv {α : Type} (ar : Ar α) (di : DevIn α) : α × α :=
  let b := biasForms ar di.pol di.xd di.xg di.xs di.xb
  (bdOver ar (bdD ar di b) (di.tc.getD 2 (.q 0)), b.2.1)

/-- `k = µCox·θ·W/L`. -/
def bdK {α : Type} (ar : Ar α) (di : DevIn α) : α :=
  kForm ar (di.P.getD 0 ar.zero) (di.Dv.getD 0 ar.zero) di.wl

/-- The current: saturation `scale(mul(mul(k, mul(d, u)), s), 1, 2)`, triode
`mul(mul(k, q), s)` with `q = d·vds − scale(m·vds², 1, 2)`. -/
def bdCur {α : Type} (ar : Ar α) (di : DevIn α) (tag : Region) (dv : α × α) : α :=
  let d := bdDev ar di
  let k := bdK ar di
  let s := sForm ar dv.2 (l1lam ar di)
  match tag with
  | .sat => ar.scale (ar.mul (ar.mul k (ar.mul d dv.1)) s) 1 2
  | _ =>
    ar.mul (ar.mul k (ar.sub (ar.mul d dv.2)
      (ar.scale (bdTimes ar (ar.sqr dv.2) (di.tc.getD 2 (.q 0))) 1 2))) s

/-- `(gm, gds, gsb)` with `a = ∂I/∂d`: saturation `a = k·u·s`, `∂I/∂vds|d = satGds(k·d·u)`;
triode `a = k·vds·s`, `∂I/∂vds|d = k·((d − m·vds)·s + λ·q)`; `gds = σ·a + ∂I/∂vds|d`,
`gsb = −η·a`. -/
def bdDer {α : Type} (ar : Ar α) (di : DevIn α) (tag : Region) (dv : α × α) : α × α × α :=
  let d := bdDev ar di
  let k := bdK ar di
  let lam := l1lam ar di
  let s := sForm ar dv.2 lam
  let mtc := di.tc.getD 2 (.q 0)
  let g : α × α :=
    match tag with
    | .sat => (ar.mul (ar.mul k dv.1) s, satGds ar (ar.mul k (ar.mul d dv.1)) lam)
    | _ =>
      let q := ar.sub (ar.mul d dv.2) (ar.scale (bdTimes ar (ar.sqr dv.2) mtc) 1 2)
      (ar.mul (ar.mul k dv.2) s,
       ar.mul k (ar.add (ar.mul (ar.sub d (bdTimes ar dv.2 mtc)) s) (lamAct ar lam q)))
  (g.1, ar.add (bdTimes ar g.1 (di.tc.getD 3 (.q 0))) g.2, ar.neg (ar.mul (di.P.getD 2 ar.zero) g.1))

/-- The Level1BD device record. -/
def level1bd : DevCheck where
  nq := 2
  dv := bdDv
  cur := bdCur
  der := bdDer
  guards := guardLos
  spec := l1spec
  meyer := meyerTab
  tag := .named "level1bd"

end NetCheck.Dev
