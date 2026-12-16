import NetCheck.Dev.Level1T

/-!
# The Level1Lin instance of the device record (second model)

The checker side of `Net.Dev.Level1Lin.model`: the threshold, region forms, guards and specs of
`Level1T` (`d = vgs − vt`, `vt = vt0 − κ·(T − T0) + η·vsb`), with a different current law:

* mobility linear in temperature, `k = µCox·W/L·(1 − s·(T − T0))`, from the leaf symbol
  `T − T0` (`Dv[1]`) and the slope `s`, the record's one model parameter (tech constant `2`; a
  constant scales, a ranged one multiplies); `θ` (`Dv[0]`) is not used;
* channel-length modulation on the drain voltage beyond saturation: saturation
  `k/2·d²·(1 + λ·(vds − d))`, triode `k·(d·vds − vds²/2)` (no `λ` term);
* `gsb = −η·gm` (the current depends on `vsb` only through `d`).

Slots: `µCox, vt0, η`; tech constants `κ, λ0` (as `Level1T`), then the slope `s`.
-/

namespace NetCheck.Dev

/-- `−s·Tm`: `scale(Tm, −sn, sd)` for a constant slope `sn/sd`, `neg(mul(Tm, S))` for a ranged
one. -/
def llSTm {α : Type} (ar : Ar α) (di : DevIn α) : α :=
  match di.tc.getD 2 (.q 0) with
  | .q q => ar.scale (di.Dv.getD 1 ar.zero) (-q.num) q.den
  | .f F => ar.neg (ar.mul (di.Dv.getD 1 ar.zero) F)

/-- `k = µCox·(1 − s·Tm)·W/L`. -/
def llK {α : Type} (ar : Ar α) (di : DevIn α) : α :=
  ar.scale (ar.mul (di.P.getD 0 ar.zero) (ar.addConst (llSTm ar di) D)) di.wl.num di.wl.den

/-- Saturation's CLM factor `1 + λ·(vds − d)`. -/
def llS {α : Type} (ar : Ar α) (di : DevIn α) (dv : α × α) : α :=
  sForm ar (ar.sub dv.2 dv.1) (l1lam ar di)

/-- The current. -/
def llCur {α : Type} (ar : Ar α) (di : DevIn α) (tag : Region) (dv : α × α) : α :=
  let k := llK ar di
  match tag with
  | .sat => ar.scale (ar.mul (ar.mul k (ar.sqr dv.1)) (llS ar di dv)) 1 2
  | _ => ar.mul k (triQ ar dv.1 dv.2)

/-- `(gm, gds, gsb)`. Saturation: `gds = k·d²·λ/2`, `gm = k·d·s − gds`; triode: `gm = k·vds`,
`gds = k·(d − vds)`. -/
def llDer {α : Type} (ar : Ar α) (di : DevIn α) (tag : Region) (dv : α × α) : α × α × α :=
  let k := llK ar di
  let g : α × α :=
    match tag with
    | .sat =>
      let gds := satGds ar (ar.mul k (ar.sqr dv.1)) (l1lam ar di)
      (ar.sub (ar.mul (ar.mul k dv.1) (llS ar di dv)) gds, gds)
    | _ => (ar.mul k dv.2, ar.mul k (ar.sub dv.1 dv.2))
  (g.1, g.2, ar.neg (ar.mul (di.P.getD 2 ar.zero) g.1))

/-- The Level1Lin device record. -/
def level1lin : DevCheck where
  nq := 1
  dv := l1dv
  cur := llCur
  der := llDer
  guards := guardLos
  spec := l1spec
  meyer := meyerTab
  tag := .named "level1lin"

end NetCheck.Dev
