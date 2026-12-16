import NetCheck.Dev.States2

/-!
# States v2 record of the second device model `Level1Lin` (core only)

The `DevCheckS` record `level1linS` for `Net.Dev.Level1Lin.model` (spec §14.14 over a device
model): `Level1T`'s threshold, overdrive and regions, mobility `k = µCox·W/L·(1 − s·(T − T0))`
with the slope `s` the polarity's first model parameter (exact or a leaf interval), and the
current law, for `x = vds ≥ 0` and overdrive `a`,

  `I = k/2·(pos a² − pos (a − x)²) + k/2·λ·pos a²·pos (x − a)`

(triode `k·(a·x − x²/2)`, saturation `k/2·a²·(1 + λ·(x − a))`, cutoff `0`).

* `ok`: the lower ends of `µCox·W/L`'s factor `f = 1 − s·(T − T0)`, of `k`, `λ` and `η` are
  non-negative.
* `cur` (`linCorner`): the first term is `Level1T`'s `core` at `λ = 0`, monotone in `a` and `x`
  (taken at the box corner as `corner` does); the second term is non-negative and bounded by the
  products of its factors' ends (`lamUp`/`lamDn`: `a`'s other end in `pos (x − a)`).
* `slope` (`linMvt`): per orientation, the hull over the triode piece (`x ≤ a`: `gm = k·x`,
  `gds = k·(a − x)`) and the saturation piece (`a ≤ x`, possible only when `cL ≤ 0`:
  `gm = k·pos a·(1 + λ·(x − a) − λ·pos a/2)`, `gds = k·λ·pos a²/2`), with `m = pos (min a x)`:
  `gm ∈ [kL·mL − [sat]·kH·λH·mH²/2, kH·(mH + [sat]·λH·mH·pos (−cL))]`,
  `gds ∈ [kL·pos cL, kH·(pos cH + [sat]·λH·mH²/2)]`; `(1 + η)·gm` by the four corner products
  (`gm` may be negative in saturation). Forward and reverse as `mvtFwd`/`mvtRev`.
-/

namespace NetCheck.Dev

open NetCheck.States

/-- `Level1Lin`'s per-device leaf numbers: `f = 1 − s·(T − T0)` and `k = µCox·W/L·f`, then
`λ`, `vt`, `η`, `K` as `L1Num`. -/
structure LinNum where
  f : Iv
  k : Iv
  lam : Iv
  vt : Iv
  eta : Iv
  K : Iv

/-- A leaf tech value as an interval at scale `D`. -/
def linTechIv : TechS → Iv
  | .q a => (floorDiv (a.num * D) a.den, ceilDiv (a.num * D) a.den)
  | .iv I => I

/-- `f = 1 − s·(T − T0)` on the leaf: corner products of `s` and `T − T0` (scale `D²`). -/
def linF (s T : Iv) (T0 : Int) : Iv :=
  let p1 := s.1 * (T.1 - T0)
  let p2 := s.1 * (T.2 - T0)
  let p3 := s.2 * (T.1 - T0)
  let p4 := s.2 * (T.2 - T0)
  (floorDiv (D2 - max (max p1 p2) (max p3 p4)) D, ceilDiv (D2 - min (min p1 p2) (min p3 p4)) D)

/-- The leaf numbers from a leaf input (the slope is the first model parameter). -/
def linNum (di : DevInS) : LinNum :=
  let mu := di.slots.getD 0 (0, 0)
  let f := linF (linTechIv (di.mp.getD 0 (.q 0))) di.T di.T0
  { f := f,
    k := (floorDiv (mu.1 * di.wl.num * f.1) (di.wl.den * D),
          ceilDiv (mu.2 * di.wl.num * f.2) (di.wl.den * D)),
    lam := lamT di.l di.lam0,
    vt := di.slots.getD 1 (0, 0),
    eta := di.slots.getD 2 (0, 0),
    K := kDelta di.kappa di.T.1 di.T.2 di.T0 }

/-- The numbers as a `Dev` (for `ovUp`, `ovDn`, `etaU`; terminals unused). -/
def linDev (nm : LinNum) : Dev 0 0 :=
  { pol := .n, d := .gnd, g := .gnd, s := .gnd, b := .gnd, k := nm.k, lam := nm.lam,
    vt := nm.vt, eta := nm.eta, K := nm.K }

/-- Upper end of the second term `k/2·λ·pos a²·pos y` (scale `D`). -/
def lamUp (k l a y : Int) : Int := ceilDiv (k * l * (pos a * pos a) * pos y) (2 * D4)

/-- Lower end of the second term. -/
def lamDn (k l a y : Int) : Int := floorDiv (k * l * (pos a * pos a) * pos y) (2 * D4)

/-- `[lo, hi]` of the NMOS-normalised channel current on the box, orientation by the node corner
first (as `corner`). -/
def linCorner (nm : LinNum) (d g s b : Iv) : Iv :=
  let dv := linDev nm
  let hi :=
    if s.1 ≤ d.2 then
      coreUp nm.k.2 (ovUp dv g s.1 b) (d.2 - s.1) 0 +
        lamUp nm.k.2 nm.lam.2 (ovUp dv g s.1 b) (d.2 - s.1 - ovDn dv g s.2 b)
    else
      -(coreDn nm.k.1 (ovDn dv g d.2 b) (s.1 - d.2) 0 +
        lamDn nm.k.1 nm.lam.1 (ovDn dv g d.2 b) (s.1 - d.2 - ovUp dv g d.1 b))
  let lo :=
    if s.2 ≤ d.1 then
      coreDn nm.k.1 (ovDn dv g s.2 b) (d.1 - s.2) 0 +
        lamDn nm.k.1 nm.lam.1 (ovDn dv g s.2 b) (d.1 - s.2 - ovUp dv g s.1 b)
    else
      -(coreUp nm.k.2 (ovUp dv g d.1 b) (s.2 - d.1) 0 +
        lamUp nm.k.2 nm.lam.2 (ovUp dv g d.1 b) (s.2 - d.1 - ovDn dv g d.2 b))
  (lo, hi)

/-- `(gm, gds)` ranges of one orientation from the ranges of `x`, `a`, `c = a − x` (module
docstring). -/
def linGmGd (nm : LinNum) (xL xH aL aH cL cH : Int) : Iv × Iv :=
  let kL := nm.k.1
  let kH := nm.k.2
  let lH := nm.lam.2
  let mL := pos (min aL xL)
  let mH := pos (min aH xH)
  let sat := decide (cL ≤ 0)
  let gm := (floorDiv (2 * kL * mL * D2 - (if sat then kH * lH * (mH * mH) else 0)) (2 * D3),
    ceilDiv (kH * (mH * D2 + (if sat then lH * mH * pos (-cL) else 0))) D3)
  let gd := (floorDiv (kL * pos cL) D,
    ceilDiv (kH * (2 * D2 * pos cH + (if sat then lH * (mH * mH) else 0))) (2 * D3))
  (gm, gd)

/-- `(1 + η)·gm` by the four corner products (scale `D`). -/
def etaGm (eta gm : Iv) : Iv :=
  let p1 := (D + eta.1) * gm.1
  let p2 := (D + eta.1) * gm.2
  let p3 := (D + eta.2) * gm.1
  let p4 := (D + eta.2) * gm.2
  (floorDiv (min (min p1 p2) (min p3 p4)) D, ceilDiv (max (max p1 p2) (max p3 p4)) D)

/-- Forward orientation (source `s`). -/
def linFwd (nm : LinNum) (d g s b : Iv) : Iv × Iv × Iv :=
  let dv := linDev nm
  let aH := ovUp dv g s.1 b
  let aL := ovDn dv g s.2 b
  let cH := g.2 - d.1 - nm.vt.1 + nm.K.2 - (etaU dv s.1 b).1
  let cL := g.1 - d.2 - nm.vt.2 + nm.K.1 - (etaU dv s.2 b).2
  let G := linGmGd nm (max 0 (d.1 - s.2)) (d.2 - s.1) aL aH cL cH
  let e := etaGm nm.eta G.1
  (G.2, G.1, (-G.2.2 - e.2, -G.2.1 - e.1))

/-- Reverse orientation (source `d`). -/
def linRev (nm : LinNum) (d g s b : Iv) : Iv × Iv × Iv :=
  let dv := linDev nm
  let aH := ovUp dv g d.1 b
  let aL := ovDn dv g d.2 b
  let cH := g.2 - s.1 - nm.vt.1 + nm.K.2 - (etaU dv d.1 b).1
  let cL := g.1 - s.2 - nm.vt.2 + nm.K.1 - (etaU dv d.2 b).2
  let G := linGmGd nm (max 0 (s.1 - d.2)) (s.2 - d.1) aL aH cL cH
  let e := etaGm nm.eta G.1
  ((G.2.1 + e.1, G.2.2 + e.2), negIv G.1, negIv G.2)

/-- The hull over the possible orientations (as `mvt`); `none` when neither is possible. -/
def linMvt (nm : LinNum) (d g s b : Iv) : Option (Iv × Iv × Iv) :=
  if s.1 ≤ d.2 then
    let f := linFwd nm d g s b
    if d.1 ≤ s.2 then
      let v := linRev nm d g s b
      some (hull f.1 v.1, hull f.2.1 v.2.1, hull f.2.2 v.2.2)
    else some f
  else if d.1 ≤ s.2 then some (linRev nm d g s b)
  else none

/-- The `Level1Lin` states record (one model parameter, the mobility slope). -/
def level1linS : DevCheckS where
  nq := 1
  Num := LinNum
  num := linNum
  ok nm := decide (0 ≤ nm.f.1) && decide (0 ≤ nm.k.1) && decide (0 ≤ nm.lam.1) &&
    decide (0 ≤ nm.eta.1)
  cur := linCorner
  slope := linMvt

end NetCheck.Dev
