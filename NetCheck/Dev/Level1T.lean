import NetCheck.Dev.Basic
import NetCheck.Freq

/-!
# The Level1T instance of the device record

Today's device formulas (spec §5.4, §6.3, §6.7) behind `DevCheck`, in today's operation order:
`d = vgs − vt` with `vt = vt0 − κ·(T − T0) + η·vsb`, `k = µCox·θ·W/L`, `s = 1 + λ·vds`,
saturation `k/2·d²·s`, triode `k·(d·vds − vds²/2)·s`, `gsb = −η·gm`. Slots: `µCox, vt0, η`.
-/

namespace NetCheck.Dev

/-- `vt = vt0 − κ·(T − T0) + η·vsb` (spec §5.4 step 2): `vtForm` for a rational `κ` (the
only case the netlist builds); `add(sub(vt0, mul(K, Tm)), mul(η, vsb))` for a form `K`. -/
def l1vt {α : Type} (ar : Ar α) (vt0 Tm eta vsb : α) : TechVal α → α
  | .q k => vtForm ar vt0 Tm eta vsb k
  | .f K => ar.add (ar.sub vt0 (ar.mul K Tm)) (ar.mul eta vsb)

/-- `λ` of a device (spec §5.4 step 4): `λ0 / l` exactly for a constant `λ0`,
`scale(Λ0, l.den, l.num)` for a ranged one. -/
def l1lam {α : Type} (ar : Ar α) (di : DevIn α) : LamA α :=
  match di.tc.getD 1 (.q 0) with
  | .q q => .const (q.num * di.l.den) (q.den * di.l.num)
  | .f F => .form (ar.scale F di.l.den di.l.num)

/-- `(d, vds)` (spec §5.4 steps 1–2). -/
def l1dv {α : Type} (ar : Ar α) (di : DevIn α) : α × α :=
  let b := biasForms ar di.pol di.xd di.xg di.xs di.xb
  let vt := l1vt ar (di.P.getD 1 ar.zero) (di.Dv.getD 1 ar.zero) (di.P.getD 2 ar.zero) b.2.2
    (di.tc.getD 0 (.q 0))
  (ar.sub b.1 vt, b.2.1)

/-- The current (spec §5.4 steps 4–6). -/
def l1cur {α : Type} (ar : Ar α) (di : DevIn α) (tag : Region) (dv : α × α) : α :=
  let k := kForm ar (di.P.getD 0 ar.zero) (di.Dv.getD 0 ar.zero) di.wl
  let s := sForm ar dv.2 (l1lam ar di)
  devI ar tag k dv.1 dv.2 s

/-- `(gm, gds, gsb)` (spec §5.4 steps 4–7). -/
def l1der {α : Type} (ar : Ar α) (di : DevIn α) (tag : Region) (dv : α × α) : α × α × α :=
  let lam := l1lam ar di
  let k := kForm ar (di.P.getD 0 ar.zero) (di.Dv.getD 0 ar.zero) di.wl
  let s := sForm ar dv.2 lam
  let g := devG ar tag k dv.1 dv.2 s lam
  (g.1, g.2, ar.neg (ar.mul (di.P.getD 2 ar.zero) g.1))

/-- The specs (spec §6.7): `lo(d) ≥ dmin` and `lo(vds − d) ≥ margin`. -/
def l1spec (dmin margin : Int) (dv : Form × Form) : Bool :=
  decide (dmin ≤ dv.1.lo) && decide (margin ≤ (dv.2.sub dv.1).lo)

/-- The Level1T device record. -/
def level1t : DevCheck where
  nq := 0
  dv := l1dv
  cur := l1cur
  der := l1der
  guards := guardLos
  spec := l1spec
  meyer := meyerTab
  tag := .level1t

end NetCheck.Dev
