import NetCheck.Dev.States2

/-!
# States v2 record of `level1bd` (spec §14.14.9; core only)

The device functions of the states v2 check for the third device model: leaf numbers (`Level1T`'s
plus the bulk-charge factor `m` and the DIBL coefficient `σ`, each an interval at scale `D`),
`ok` (§14.3 item 6 with `σ ≥ 0`, `m ≥ 1`), the corner current and the per-terminal slope
intervals on an NMOS-normalised terminal box. With `x = vds ≥ 0` and the DIBL overdrive
`a = vgs − vt0 + κ(T − T0) − η·vsb + σ·x` the law is
`I = k/(2m)·(1 + λx)·(pos(a)² − pos(a − m·x)²)`. Python reference `gen/net/states_bd.py`
(bit-exact). At `m = [D, D]`, `σ = [0, 0]` both functions equal `Level1T`'s `corner` and `mvt`.
-/

namespace NetCheck.Dev

open NetCheck.States

/-- `level1bd`'s leaf numbers. -/
structure BDNum where
  k : Iv
  lam : Iv
  vt : Iv
  eta : Iv
  K : Iv
  m : Iv
  sig : Iv

/-- A model parameter on a leaf as an interval at scale `D`. -/
def techIv : TechS → Iv
  | .q a => (floorDiv (a.num * D) a.den, ceilDiv (a.num * D) a.den)
  | .iv I => I

/-- The leaf numbers from a leaf input (`l1num` plus `m`, `σ`, the first two model parameters; a
missing `m` reads `0`, as the model's `bind`, and fails `bdOk`). -/
def bdnum (di : DevInS) : BDNum :=
  let b := l1num di
  { k := b.k, lam := b.lam, vt := b.vt, eta := b.eta, K := b.K,
    m := techIv (di.mp.getD 0 (.q 0)), sig := techIv (di.mp.getD 1 (.q 0)) }

/-- §14.3 item 6 for `level1bd`. -/
def bdOk (nm : BDNum) : Bool :=
  decide (0 ≤ nm.k.1) && decide (0 ≤ nm.lam.1) && decide (0 ≤ nm.eta.1) &&
    decide (0 ≤ nm.sig.1) && decide (D ≤ nm.m.1)

def D5 : Int := D * D * D * D * D

/-- `[ηlo, ηhi]` of `η·(v − vb)` (as `etaU`). -/
def bdEtaU (nm : BDNum) (v : Int) (b : Iv) : Iv :=
  let uL := v - b.2
  let uH := v - b.1
  let e := nm.eta
  let p1 := e.1 * uL
  let p2 := e.1 * uH
  let p3 := e.2 * uL
  let p4 := e.2 * uH
  (floorDiv (min (min p1 p2) (min p3 p4)) D, ceilDiv (max (max p1 p2) (max p3 p4)) D)

/-- Upper bound of the DIBL overdrive at source value `v` and `vds = x ≥ 0`. -/
def bdOvUp (nm : BDNum) (g : Iv) (v x : Int) (b : Iv) : Int :=
  g.2 - v - nm.vt.1 + nm.K.2 - (bdEtaU nm v b).1 + ceilDiv (nm.sig.2 * x) D

/-- Lower bound of the DIBL overdrive. -/
def bdOvDn (nm : BDNum) (g : Iv) (v x : Int) (b : Iv) : Int :=
  g.1 - v - nm.vt.2 + nm.K.1 - (bdEtaU nm v b).2 + floorDiv (nm.sig.1 * x) D

/-- The law at `(k, a, x, λ, m)`, rounded up (`up = true`) or down. -/
def bdCore (up : Bool) (k a x lam m : Int) : Int :=
  let rnd := fun (p q : Int) => if up then ceilDiv p q else floorDiv p q
  if a ≤ 0 then 0
  else if m * x < a * D then rnd (k * (2 * a * x * D - m * x * x) * (D2 + lam * x)) (2 * D5)
  else rnd (k * a * a * (D2 + lam * x)) (2 * m * D3)

/-- The corner current interval (§14.14.9). -/
def bdCorner (nm : BDNum) (d g s b : Iv) : Iv :=
  let hi :=
    if s.1 ≤ d.2 then bdCore true nm.k.2 (bdOvUp nm g s.1 (d.2 - s.1) b) (d.2 - s.1) nm.lam.2 nm.m.1
    else -bdCore false nm.k.1 (bdOvDn nm g d.2 (s.1 - d.2) b) (s.1 - d.2) nm.lam.1 nm.m.2
  let lo :=
    if s.2 ≤ d.1 then bdCore false nm.k.1 (bdOvDn nm g s.2 (d.1 - s.2) b) (d.1 - s.2) nm.lam.1 nm.m.2
    else -bdCore true nm.k.2 (bdOvUp nm g d.1 (s.2 - d.1) b) (s.2 - d.1) nm.lam.2 nm.m.1
  (lo, hi)

/-- `([GmL, GmH], [GdL, GdH])` (gate slope; drain slope with `σ·gm`). -/
def bdG (nm : BDNum) (xL xH aL aH cL cH : Int) : Iv × Iv :=
  let kL := nm.k.1
  let kH := nm.k.2
  let lL := nm.lam.1
  let lH := nm.lam.2
  let mL := nm.m.1
  let mH := nm.m.2
  let uL := pos (min (floorDiv (aL * D) mH) xL)
  let uH := pos (min (ceilDiv (aH * D) mL) xH)
  let gm : Iv := (floorDiv (kL * (D2 + lL * xL) * uL) D3, ceilDiv (kH * (D2 + lH * xH) * uH) D3)
  let ML := pos (min aL (floorDiv (mL * xL) D))
  let MH := pos (min aH (ceilDiv (mH * xH) D))
  let qL := pos cL
  let qH := pos cH
  let gx : Iv :=
    (floorDiv (kL * (2 * (D2 + lL * xL) * qL * mH + lL * ML * (ML + 2 * qL) * D)) (2 * mH * D3),
     ceilDiv (kH * (2 * (D2 + lH * xH) * qH * mL + lH * MH * (MH + 2 * qH) * D)) (2 * mL * D3))
  (gm, (gx.1 + floorDiv (nm.sig.1 * gm.1) D, gx.2 + ceilDiv (nm.sig.2 * gm.2) D))

/-- One orientation with source `s` and drain `d`: `(gm, gd)`. -/
def bdOrient (nm : BDNum) (d g s b : Iv) : Iv × Iv :=
  let xL := max 0 (d.1 - s.2)
  let xH := d.2 - s.1
  let aH := bdOvUp nm g s.1 xH b
  let aL := bdOvDn nm g s.2 xL b
  let f1 := D + nm.sig.1 - nm.m.2
  let f2 := D + nm.sig.2 - nm.m.1
  let p1 := f1 * xL
  let p2 := f1 * xH
  let p3 := f2 * xL
  let p4 := f2 * xH
  let cH := g.2 - d.1 - nm.vt.1 + nm.K.2 - (bdEtaU nm s.1 b).1 +
    ceilDiv (max (max p1 p2) (max p3 p4)) D
  let cL := g.1 - d.2 - nm.vt.2 + nm.K.1 - (bdEtaU nm s.2 b).2 +
    floorDiv (min (min p1 p2) (min p3 p4)) D
  bdG nm xL xH aL aH cL cH

def bdMvtFwd (nm : BDNum) (d g s b : Iv) : Iv × Iv × Iv :=
  let G := bdOrient nm d g s b
  let gm := G.1
  let gd := G.2
  (gd, gm, (-gd.2 - ceilDiv ((D + nm.eta.2) * gm.2) D, -gd.1 - floorDiv ((D + nm.eta.1) * gm.1) D))

def bdMvtRev (nm : BDNum) (d g s b : Iv) : Iv × Iv × Iv :=
  let G := bdOrient nm s g d b
  let gm := G.1
  let gd := G.2
  ((gd.1 + floorDiv ((D + nm.eta.1) * gm.1) D, gd.2 + ceilDiv ((D + nm.eta.2) * gm.2) D),
   negIv gm, negIv gd)

/-- The slope hull over the possible orientations, forward first; `none` if neither. -/
def bdMvt (nm : BDNum) (d g s b : Iv) : Option (Iv × Iv × Iv) :=
  if s.1 ≤ d.2 then
    let f := bdMvtFwd nm d g s b
    if d.1 ≤ s.2 then
      let v := bdMvtRev nm d g s b
      some (hull f.1 v.1, hull f.2.1 v.2.1, hull f.2.2 v.2.2)
    else some f
  else if d.1 ≤ s.2 then some (bdMvtRev nm d g s b)
  else none

/-- The states v2 record of `level1bd`. -/
def level1bdS : DevCheckS where
  nq := 2
  Num := BDNum
  num := bdnum
  ok := bdOk
  cur := bdCorner
  slope := bdMvt

end NetCheck.Dev
