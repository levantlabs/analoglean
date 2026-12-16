import NetCheck.QForm
import NetCheck.Unary
import NetCheck.Data

/-!
# Netlist checker: circuit forms (spec §5)

The evaluation of a netlist on affine forms (tube pass) and on quadratic forms (residual pass),
`docs/net-checker-spec.md` §5, Python reference `gen/net/check.py` (`leaf_symbols`,
`make_inputs`, `circuit_forms`). The normative variant only: tight products, one remainder
symbol per device quantity (`aux`), quadratic forms in the residual pass (`quad`).

The two passes share one evaluation written against a record of operations `Ar α`
(`tubeAr` on `Form`, `resAr` on `QForm`), as the Python reference shares `circuit_forms`
between `IntAr` and `QIntAr`.

Assembled quantities are lists of *entries*: the Jacobian `J` is the list of
`(row, column, form)` contributions in the order of spec §5.5 (an entry of `J` is the sum of
the contributions at its position; a position without one is exactly 0), and the residual `F`
the list of `(row, form)` contributions. Every later use (§6.4, §6.5) is linear in the entries,
so this gives the same integers as summing them first (forms add exactly).

Lengths (spec §5.1), with `m = 7 + nx` parameters, `n` unknown nodes and `nM` MOS devices:
tube pass base length `L0 = m + 1 + n` (parameters, θ, one `δ` per node) and full length
`L0 + 3·nM`; residual pass `K = m + 1` product symbols and full length `K + nM`.
-/

namespace NetCheck

/-- A parameter box: one `(lo, hi)` pair of fixed-point integers per parameter, in parameter
order (spec §4.2, §4.3). -/
abbrev Box := List (Int × Int)

/-! ## §5.2 Centres and the θ certificate -/

/-- `(p0, rad)` with `p0 = ⌊(lo + hi)/2⌋`, `rad = hi − p0` (spec §5.2). -/
def centre (lo hi : Int) : Int × Int := ((lo + hi) / 2, hi - (lo + hi) / 2)

/-- `X = T0³·D²` of the θ certificate. -/
def thetaX (t0 : Int) : Int := t0 * t0 * t0 * D * D

/-- θ bounds of the temperature interval `[tlo, thi]` (spec §5.2):
`thlo = isqrt(X // thi³)`, `thhi = isqrt_up(ceil_div(X, tlo³))`. Meaningful for
`0 < tlo ≤ thi`, `0 < t0`; `thetaCertOk` is what the check relies on. -/
def thetaBounds (tlo thi t0 : Int) : Int × Int :=
  let X := thetaX t0
  (Int.ofNat (isqrt (X / (thi * thi * thi)).toNat),
   Int.ofNat (isqrtUp (ceilDiv X (tlo * tlo * tlo)).toNat))

/-- The θ certificate (Python `theta_cert_ok`): `0 < tlo ≤ thi`, `0 < t0`, `0 ≤ lo ≤ hi`,
`lo²·thi³ ≤ T0³·D²` and `T0³·D² ≤ hi²·tlo³`. Then `lo/D ≤ (T/T0)^(−3/2) ≤ hi/D` on
`[tlo, thi]`. -/
def thetaCertOk (lo hi tlo thi t0 : Int) : Bool :=
  decide (0 < tlo) && decide (tlo ≤ thi) && decide (0 < t0) && decide (0 ≤ lo) &&
    decide (lo ≤ hi) && decide (lo * lo * (thi * thi * thi) ≤ thetaX t0) &&
    decide (thetaX t0 ≤ hi * hi * (tlo * tlo * tlo))

/-- `T0` of the netlist as a fixed-point integer, rounded down (spec §4.2). -/
def t0Fx {n r nx : Nat} (N : Netlist n r nx) : Int := fromRatioDn N.T0.num N.T0.den

/-- Index of the temperature in the parameter order. -/
def tIdx : Nat := 6

/-- The temperature interval of a box. -/
def boxT (B : Box) : Int × Int := B.getD tIdx (0, 0)

/-- Symbols of a leaf (spec §5.2): `(p0, rad)` per parameter and the θ centre `θm` and
radius `θr`. -/
structure Syms where
  pr : List (Int × Int)
  thm : Int
  thr : Int
  deriving Repr

/-- The θ bounds of a leaf box (spec §5.2). -/
def leafTheta {n r nx : Nat} (N : Netlist n r nx) (B : Box) : Int × Int :=
  thetaBounds (boxT B).1 (boxT B).2 (t0Fx N)

/-- The symbols of a leaf box (spec §5.2). -/
def leafSyms {n r nx : Nat} (N : Netlist n r nx) (B : Box) : Syms :=
  let th := leafTheta N B
  let c := centre th.1 th.2
  ⟨B.map (fun p => centre p.1 p.2), c.1, c.2⟩

/-! ## §5.3 Input forms -/

/-- `combo(c, terms)` with the per-symbol numerators `nums` (scale `D²`, one per symbol):
`(a[s], e_s) = rnd(nums[s], D)`, `r = ⌈Σ e_s / D⌉` (spec §5.3). -/
def Form.combo (c : Int) (nums : List Int) : Form :=
  let a := roundList D nums
  ⟨c, a.1, ceilDiv a.2 D⟩

/-- The rational `x` as a form over `L` symbols: `(rnd(num·D, den).q, 0, ceil_div(err, den))`
(`const_q`, spec §5.3). -/
def Form.constQ (x : Rat) (L : Nat) : Form :=
  let q := rnd (x.num * D) x.den
  ⟨q.1, List.replicate L 0, ceilDiv q.2 x.den⟩

/-- `xs` made exactly `L` long (truncated, or padded with zeros). The checker only builds
numerator lists of the right length (the structure stage checks every table it reads), so this
never changes a value; it makes the length of every base form evident from one number. -/
def fitLen (L : Nat) (xs : List Int) : List Int := xs.take L ++ List.replicate (L - xs.length) 0

/-- `L` numerators, `v` at position `j` and `0` elsewhere. -/
def unitNums (L j : Nat) (v : Int) : List Int :=
  (List.range L).map (fun s => if s = j then v else 0)

/-! ## The arithmetic of a pass -/

/-- The operations one pass evaluates the circuit with (Python `IntAr` / `QIntAr`). `zero`,
`constQ` and `combo` give forms of the base length (fixed by the one length argument of
`tubeAr` / `resAr`); `lift` pads to the full length (with `some k` the remainder becomes symbol
`k`), `constQT` is a constant of the full length. Shapes (as in the Python reference): binary
operations get operands of equal length; every product is formed before any `lift`, on forms of
the base length (in the residual pass: linear part of length `K`, quadratic part of length
`K·(K+1)/2`); lifted forms are only negated, added and subtracted; every divisor is positive.
`una f A` is the unary function `f` lifted to `A` (spec §3.9, `NetCheck/Unary.lean`); it
keeps `A`'s shape. -/
structure Ar (α : Type) where
  add : α → α → α
  sub : α → α → α
  neg : α → α
  addConst : α → Int → α
  scale : α → Int → Int → α
  mul : α → α → α
  sqr : α → α
  lift : α → Option Nat → α
  constQ : Rat → α
  constQT : Rat → α
  combo : Int → List Int → α
  zero : α
  una : UFun → α → α

/-- Tube pass: affine forms, tight products, base length `L0`, full length `Lt`. -/
def tubeAr (L0 Lt : Nat) : Ar Form where
  add := Form.add
  sub := Form.sub
  neg := Form.neg
  addConst := Form.addConst
  scale := Form.scale
  mul A B := Form.mul A B .tight
  sqr A := Form.sqr A .tight
  lift A k := Form.lift A Lt k
  constQ x := Form.constQ x L0
  constQT x := Form.constQ x Lt
  combo c nums := Form.combo c (fitLen L0 nums)
  zero := Form.const 0 L0
  una := Form.una

/-- Number of quadratic coefficients over `K` product symbols. -/
def nbOf (K : Nat) : Nat := K * (K + 1) / 2

/-- Residual pass: quadratic forms over `K` product symbols, full length `Lt`. -/
def resAr (K Lt : Nat) : Ar QForm where
  add := QForm.add
  sub := QForm.sub
  neg := QForm.neg
  addConst := QForm.addConst
  scale := QForm.scale
  mul := QForm.mul K
  sqr A := QForm.mul K A A
  lift A k := QForm.lift A Lt k
  constQ x := QForm.ofForm (Form.constQ x K) (nbOf K)
  constQT x := QForm.ofForm (Form.constQ x Lt) (nbOf K)
  combo c nums := QForm.ofForm (Form.combo c (fitLen K nums)) (nbOf K)
  zero := QForm.ofForm (Form.const 0 K) (nbOf K)
  una := QForm.una K

/-! ## Netlist views -/

/-- A MOS device of the netlist. -/
structure Mos (n r : Nat) where
  name : String
  pol : Pol
  d : Node n r
  g : Node n r
  s : Node n r
  b : Node n r
  wl : Rat
  l : Rat

/-- The MOS view of an element. -/
def mosOf {n r nx : Nat} : Elem n r nx → Option (Mos n r)
  | .mos name _ pol d g s b wl l => some ⟨name, pol, d, g, s, b, wl, l⟩
  | _ => none

/-- The MOS devices in netlist order. -/
def Netlist.mosList {n r nx : Nat} (N : Netlist n r nx) : List (Mos n r) :=
  N.elems.filterMap mosOf

/-- The vt0 offsets of the MOS among `es` (element positions from `i` on), in order. -/
def mosOffsFrom {n r nx : Nat} (vo : List (PExpr nx)) : Nat → List (Elem n r nx) → List (PExpr nx)
  | _, [] => []
  | i, e :: es =>
    match mosOf e with
    | some _ => vo.getD i (.const 0) :: mosOffsFrom vo (i + 1) es
    | none => mosOffsFrom vo (i + 1) es

/-- The vt0 offset of every MOS, in `mosList` order (spec §16.3). -/
def Netlist.mosOffs {n r nx : Nat} (N : Netlist n r nx) : List (PExpr nx) :=
  mosOffsFrom N.vtOff 0 N.elems

/-- The gain-factor offset of every MOS, in `mosList` order (spec §16.3). -/
def Netlist.mosBetas {n r nx : Nat} (N : Netlist n r nx) : List (PExpr nx) :=
  mosOffsFrom N.betaOff 0 N.elems

/-- Item 13 (spec §16.6): `vtOff` is empty or has one entry per element, and every entry at a
position that is not a MOS is the literal `const 0`. -/
def vtOffOk {n r nx : Nat} (N : Netlist n r nx) : Bool :=
  (N.vtOff.isEmpty || N.vtOff.length == N.elems.length) &&
    (N.elems.zip N.vtOff).all fun (e, o) => (mosOf e).isSome || o == .const 0

/-- The unknown-node index of a terminal (`none` for ground and rails). -/
def Node.idx {n r : Nat} : Node n r → Option Nat
  | .free i => some i.val
  | _ => none

/-- Index of the first parameter (`mucox`) of a polarity: `mucox`, `vt0`, `eta` follow. -/
def polBase : Pol → Nat
  | .n => 0
  | .p => 3

/-- The λ action of a MOS (spec §5.4 step 4): for a constant `λ0`, `λ = λ0 / l` as the integer
pair `(λ0.num·l.den, λ0.den·l.num)` (Python `_ratio_div`, not reduced; every rounding operation
gives the same result for any representation of the same rational with a positive
denominator, and `l > 0` is checked), applied by `scale`; for a ranged `λ0` (external parameter
`k`), the form `Λ = scale(P_{7+k}, l.den, l.num)` of `λ0 / l`, applied by `mul` (the form
first). -/
inductive LamA (α : Type) where
  | const (num den : Int)
  | form (L : α)

/-- `lam(A)` (spec §5.4 step 4). -/
def lamAct {α : Type} (ar : Ar α) : LamA α → α → α
  | .const num den, A => ar.scale A num den
  | .form L, A => ar.mul A L

/-! ## §5.3 Inputs of a pass -/

/-- Parameter forms `combo(p0_j, [(j, rad_j, D)])` from symbol `j` on (spec §5.3). -/
def paramForms {α : Type} (ar : Ar α) (L : Nat) : Nat → List (Int × Int) → List α
  | _, [] => []
  | j, p :: ps => ar.combo p.1 (unitNums L j (p.2 * D)) :: paramForms ar L (j + 1) ps

/-- Numerators `S[i][j]·rad_j` (`j < m`) and `S[i][m]·θr` of a node row (spec §5.3);
`rads` is `rad_0, …, rad_{m−1}, θr`. -/
def rowNums (row rads : List Int) : List Int := List.zipWith (· * ·) row rads

/-- Unknown-node forms `combo(c0_i, …)` from node `i` on; `extra i` appends the tube term
numerators of node `i` (empty in the residual pass) (spec §5.3). -/
def nodeForms {α : Type} (ar : Ar α) (rads : List Int) (extra : Nat → List Int) :
    Nat → List Int → List (List Int) → List α
  | i, c :: cs, row :: rows =>
    ar.combo c (rowNums row rads ++ extra i) :: nodeForms ar rads extra (i + 1) cs rows
  | _, _, _ => []

/-- The inputs of a pass: parameter forms, θ, unknown-node forms, `T − T0`. -/
structure Inputs (α : Type) where
  P : List α
  TH : α
  X : List α
  Tm : α

/-- Build the inputs (spec §5.3) over `L` base symbols for a box of `m` parameters; `extra`
gives the tube terms. -/
def mkInputs {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (L m : Nat)
    (sy : Syms) (L0 : LeafData) (extra : Nat → List Int) : Inputs α :=
  let P := paramForms ar L 0 sy.pr
  { P := P
    TH := ar.combo sy.thm (unitNums L m (sy.thr * D))
    X := nodeForms ar (sy.pr.map (·.2) ++ [sy.thr]) extra 0 L0.c0 L0.S
    Tm := ar.addConst (P.getD tIdx ar.zero) (-(t0Fx N)) }

/-- Form of a source value: a parameter (`ext k` is parameter `7 + k`) or a constant. -/
def srcForm {α : Type} {nx : Nat} (ar : Ar α) (P : List α) : SrcVal nx → α
  | .const c => ar.constQ c
  | .ext k => P.getD (7 + k.val) ar.zero

/-- Form of a parameter expression (spec §16.2): a constant `const_q`, `ext k` parameter
`7 + k`'s form, `add`/`sub`/`mul` of the operands' forms (the left one first). -/
def pform {α : Type} {nx : Nat} (ar : Ar α) (P : List α) : PExpr nx → α
  | .const c => ar.constQ c
  | .ext k => P.getD (7 + k.val) ar.zero
  | .add a b => ar.add (pform ar P a) (pform ar P b)
  | .sub a b => ar.sub (pform ar P a) (pform ar P b)
  | .mul a b => ar.mul (pform ar P a) (pform ar P b)

/-- The inputs a MOS of polarity `pol` with vt0 offset `o` sees (spec §16.3): the parameter
forms with `vt0` of `pol` (parameter `polBase pol + 1`) replaced by `add(vt0, pform(o))`; the
inputs unchanged for the literal `const 0`. -/
def Inputs.vtShift {α : Type} {nx : Nat} (ar : Ar α) (I : Inputs α) (pb : Nat) (o : PExpr nx) :
    Inputs α :=
  if o = .const 0 then I
  else
    let O := pform ar I.P o
    { I with P := I.P.mapIdx fun j v => if j = pb + 1 then ar.add v O else v }

/-- The inputs a MOS of polarity `pol` with gain-factor offset `o` sees (spec §16.3): the
parameter forms with `mucox` of `pol` (parameter `polBase pol`) replaced by
`mul(mucox, addConst(pform(o), D))`, i.e. `mucox·(1 + o)`; the inputs unchanged for the literal
`const 0`. -/
def Inputs.muShift {α : Type} {nx : Nat} (ar : Ar α) (I : Inputs α) (pb : Nat) (o : PExpr nx) :
    Inputs α :=
  if o = .const 0 then I
  else
    let O := pform ar I.P o
    { I with P := I.P.mapIdx fun j v => if j = pb then ar.mul v (ar.addConst O D) else v }

/-- The interval of a parameter expression over the ranges (exact rationals): a constant, the
range of an external parameter (`⟨0, 0⟩` past the end of `R.ext`), and interval sum,
difference and product. -/
def pexprIv {nx : Nat} (R : Ranges nx) : PExpr nx → Rat × Rat
  | .const c => (c, c)
  | .ext k => let I := R.ext.getD k.val ⟨0, 0⟩; (I.lo, I.hi)
  | .add a b =>
    let A := pexprIv R a; let B := pexprIv R b
    (A.1 + B.1, A.2 + B.2)
  | .sub a b =>
    let A := pexprIv R a; let B := pexprIv R b
    (A.1 - B.2, A.2 - B.1)
  | .mul a b =>
    let A := pexprIv R a; let B := pexprIv R b
    let x1 := A.1 * B.1; let x2 := A.1 * B.2; let x3 := A.2 * B.1; let x4 := A.2 * B.2
    (min (min x1 x2) (min x3 x4), max (max x1 x2) (max x3 x4))

/-- Item 13b (spec §16.6): `betaOff` is empty or has one entry per element, every entry at a
position that is not a MOS is the literal `const 0`, and every entry's interval over the ranges
lies in `[−1/2, 1/2]` (a gain factor between half and one and a half times nominal). -/
def betaOffOk {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) : Bool :=
  (N.betaOff.isEmpty || N.betaOff.length == N.elems.length) &&
    (N.elems.zip N.betaOff).all (fun (e, o) => (mosOf e).isSome || o == .const 0) &&
    N.betaOff.all fun o => decide (-(1 / 2 : Rat) ≤ (pexprIv R o).1) &&
      decide ((pexprIv R o).2 ≤ 1 / 2)

/-- Form of a terminal: ground `0`, a rail its source's form, an unknown node its node form. -/
def nodeForm {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) :
    Node n r → α
  | .gnd => ar.zero
  | .rail j => srcForm ar I.P (N.railVal j)
  | .free i => I.X.getD i.val ar.zero

/-! ## §5.4 Devices -/

/-- `(vgs, vds, vsb)` of a MOS in its polarity's orientation (spec §5.4 step 1). -/
def biasForms {α : Type} (ar : Ar α) : Pol → α → α → α → α → α × α × α
  | .n, xd, xg, xs, xb => (ar.sub xg xs, ar.sub xd xs, ar.sub xs xb)
  | .p, xd, xg, xs, xb => (ar.sub xs xg, ar.sub xs xd, ar.sub xb xs)

/-- `vt = add(add(vt0, scale(Tm, −κn, κd)), mul(η, vsb))` (spec §5.4 step 2). -/
def vtForm {α : Type} (ar : Ar α) (vt0 Tm eta vsb : α) (kappa : Rat) : α :=
  ar.add (ar.add vt0 (ar.scale Tm (-kappa.num) kappa.den)) (ar.mul eta vsb)

/-- `(d, vds)` of a MOS: `d = vgs − vt` (spec §5.4 steps 1–2). -/
def devDV {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α)
    (M : Mos n r) : α × α :=
  let x := nodeForm ar N I
  let b := biasForms ar M.pol (x M.d) (x M.g) (x M.s) (x M.b)
  let pb := polBase M.pol
  let vt := vtForm ar (I.P.getD (pb + 1) ar.zero) I.Tm (I.P.getD (pb + 2) ar.zero) b.2.2
    (N.tech M.pol).kappa
  (ar.sub b.1 vt, b.2.1)

/-- The λ action of MOS `M` on inputs `I` (spec §5.4 step 4): constant `λ0` → the exact ratio
`λ0 / l`; ranged `λ0` (external parameter `k`) → `Λ = scale(P_{7+k}, l.den, l.num)`. -/
def lamOf {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α)
    (M : Mos n r) : LamA α :=
  match (N.tech M.pol).lambda0 with
  | .const q => .const (q.num * M.l.den) (q.den * M.l.num)
  | .ext k => .form (ar.scale (I.P.getD (7 + k.val) ar.zero) M.l.den M.l.num)

/-- `k = scale(mul(µ, θ), wn, wd)` (spec §5.4 step 4). -/
def kForm {α : Type} (ar : Ar α) (mu th : α) (wl : Rat) : α :=
  ar.scale (ar.mul mu th) wl.num wl.den

/-- `s = add_const(lam(vds), D)` (spec §5.4 step 4). -/
def sForm {α : Type} (ar : Ar α) (vds : α) (lam : LamA α) : α :=
  ar.addConst (lamAct ar lam vds) D

/-- Triode `q = sub(mul(d, vds), scale(sqr(vds), 1, 2))` (spec §5.4 step 6). -/
def triQ {α : Type} (ar : Ar α) (d vds : α) : α :=
  ar.sub (ar.mul d vds) (ar.scale (ar.sqr vds) 1 2)

/-- Residual pass current of a conducting device (spec §5.4 steps 5–6). -/
def devI {α : Type} (ar : Ar α) (tag : Region) (k d vds s : α) : α :=
  match tag with
  | .sat => ar.scale (ar.mul (ar.mul k (ar.sqr d)) s) 1 2
  | _ => ar.mul (ar.mul k (triQ ar d vds)) s

/-- Saturation `gds` from `e2 = mul(k, sqr(d))` (spec §5.4 step 5): `scale(e2, λn, 2·λd)` (one
rounding) for a constant `λ0`, `scale(lam(e2), 1, 2)` for a ranged one. -/
def satGds {α : Type} (ar : Ar α) (e2 : α) : LamA α → α
  | .const num den => ar.scale e2 num (2 * den)
  | .form L => ar.scale (ar.mul e2 L) 1 2

/-- Tube pass derivatives `(gm, gds)` of a conducting device (spec §5.4 steps 5–6). -/
def devG {α : Type} (ar : Ar α) (tag : Region) (k d vds s : α) (lam : LamA α) : α × α :=
  match tag with
  | .sat => (ar.mul (ar.mul k d) s, satGds ar (ar.mul k (ar.sqr d)) lam)
  | _ => (ar.mul (ar.mul k vds) s,
          ar.mul k (ar.add (ar.mul (ar.sub d vds) s) (lamAct ar lam (triQ ar d vds))))

/-! ## §5.5 Assembly -/

/-- Entries of one row of `J` (row `i`, negated for the source row), for the columns that are
unknown nodes. -/
def jRow {α : Type} (ar : Ar α) (i : Nat) (neg : Bool) : List (Option Nat × α) → List (Nat × Nat × α)
  | [] => []
  | (some k, f) :: es => (i, k, if neg then ar.neg f else f) :: jRow ar i neg es
  | (none, _) :: es => jRow ar i neg es

/-- The `J` entries of MOS number `j` (spec §5.4 step 7 and §5.5): `gm`, `gds`, `gsb` lifted
to symbols `L0 + 3j`, `+1`, `+2`, `js = sub(gsb, add(gm, gds))`; drain row `+`, source row
`−`, columns gate `gm`, drain `gds`, source `js`. -/
def mosJ {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) (L0 j : Nat)
    (M : Mos n r) (dv : α × α) (tag : Region) : List (Nat × Nat × α) :=
  match tag with
  | .cutoff => []
  | _ =>
    let pb := polBase M.pol
    let lam := lamOf ar N I M
    let k := kForm ar (I.P.getD pb ar.zero) I.TH M.wl
    let s := sForm ar dv.2 lam
    let g := devG ar tag k dv.1 dv.2 s lam
    let gsb := ar.neg (ar.mul (I.P.getD (pb + 2) ar.zero) g.1)
    let gm := ar.lift g.1 (some (L0 + 3 * j))
    let gds := ar.lift g.2 (some (L0 + 3 * j + 1))
    let gsb' := ar.lift gsb (some (L0 + 3 * j + 2))
    let js := ar.sub gsb' (ar.add gm gds)
    let cols := [(M.g.idx, gm), (M.d.idx, gds), (M.s.idx, js)]
    (match M.d.idx with | some i => jRow ar i false cols | none => []) ++
    (match M.s.idx with | some i => jRow ar i true cols | none => [])

/-- The `F` entries of MOS number `j` (spec §5.4, §5.5): `I` lifted to symbol `K + j`,
`sI = I` (n) or `neg(I)` (p) into the drain row, `neg(sI)` into the source row. -/
def mosF {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) (K j : Nat)
    (M : Mos n r) (dv : α × α) (tag : Region) : List (Nat × α) :=
  match tag with
  | .cutoff => []
  | _ =>
    let pb := polBase M.pol
    let k := kForm ar (I.P.getD pb ar.zero) I.TH M.wl
    let s := sForm ar dv.2 (lamOf ar N I M)
    let cur := ar.lift (devI ar tag k dv.1 dv.2 s) (some (K + j))
    let sI := match M.pol with | .n => cur | .p => ar.neg cur
    (match M.d.idx with | some i => [(i, sI)] | none => []) ++
    (match M.s.idx with | some i => [(i, ar.neg sI)] | none => [])

/-- `J` entries of the MOS devices from number `j` on. -/
def mosJs {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) (L0 : Nat) :
    Nat → List (Mos n r) → List (α × α) → List Region → List (Nat × Nat × α)
  | j, M :: ms, dv :: dvs, t :: ts => mosJ ar N I L0 j M dv t ++ mosJs ar N I L0 (j + 1) ms dvs ts
  | _, _, _, _ => []

/-- `F` entries of the MOS devices from number `j` on. -/
def mosFs {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) (K : Nat) :
    Nat → List (Mos n r) → List (α × α) → List Region → List (Nat × α)
  | j, M :: ms, dv :: dvs, t :: ts => mosF ar N I K j M dv t ++ mosFs ar N I K (j + 1) ms dvs ts
  | _, _, _, _ => []

/-- A two-terminal contribution `cur` into row `a` and `neg(cur)` into row `b`. -/
def pairF {α : Type} {n r : Nat} (ar : Ar α) (a b : Node n r) (cur : α) : List (Nat × α) :=
  (match a.idx with | some i => [(i, cur)] | none => []) ++
  (match b.idx with | some i => [(i, ar.neg cur)] | none => [])

/-- `F` entries of a resistor or current source (spec §5.5): resistor
`lift(scale(sub(X_a, X_b), Gn, Gd))`, current source `lift(P or const_q(value))`. -/
def elemF {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) :
    Elem n r nx → List (Nat × α)
  | .res _ a b g =>
    pairF ar a b (ar.lift (ar.scale (ar.sub (nodeForm ar N I a) (nodeForm ar N I b)) g.num g.den) none)
  | .isrc _ a b v => pairF ar a b (ar.lift (srcForm ar I.P v) none)
  | _ => []

/-- `J` entries of a resistor (spec §5.5): `g = const_q(G)` of full length,
`J[a][a] += g`, `J[a][b] += neg(g)`, `J[b][b] += g`, `J[b][a] += neg(g)` (unknown nodes only). -/
def elemJ {α : Type} {n r nx : Nat} (ar : Ar α) : Elem n r nx → List (Nat × Nat × α)
  | .res _ a b g =>
    let gf := ar.constQT g
    let mg := ar.neg gf
    let e := fun (x y : Option Nat) (f : α) =>
      match x, y with
      | some i, some k => [(i, k, f)]
      | _, _ => []
    e a.idx a.idx gf ++ e a.idx b.idx mg ++ e b.idx b.idx gf ++ e b.idx a.idx mg
  | _ => []

/-! ## Extra two-terminal branches (spec §16.4)

An extra two-terminal element (a ranged resistor, `Netlist.resx`; later a diode, its own typed
list) is a branch: current form `i` (µA, through the element from `a` to `b`; a diode: anode to
cathode) in the residual pass, conductance form `gd` (the derivative of the current in `v a − v b`)
in the tube pass, each already lifted (aux symbols are per family). Its `F` stamps are
`pairF a b i` (`+i` at `a`, `−i` at `b`), its `J` stamps `brJ a b gd`. Each family maps its list
to branches (`branchesF`, `branchesJ`: ranged resistors first, then diodes). -/

/-- The four `J` entries of a branch with conductance form `gd` (unknown nodes only):
`J[a][a] += gd`, `J[a][b] += neg(gd)`, `J[b][b] += gd`, `J[b][a] += neg(gd)`. -/
def brJ {α : Type} {n r : Nat} (ar : Ar α) (a b : Node n r) (gd : α) : List (Nat × Nat × α) :=
  let mg := ar.neg gd
  let e := fun (x y : Option Nat) (f : α) =>
    match x, y with
    | some i, some k => [(i, k, f)]
    | _, _ => []
  e a.idx a.idx gd ++ e a.idx b.idx mg ++ e b.idx b.idx gd ++ e b.idx a.idx mg

/-- The extra branches' currents for the residual pass, `(a, b, i)` (spec §16.4): the ranged
resistors in list order, `i = lift(mul(sub(Xa, Xb), pform(g)))` (no aux symbol). Diodes are to
follow, with their own lifted forms. -/
def branchesF {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) :
    List (Node n r × Node n r × α) :=
  N.resx.map fun x =>
    (x.a, x.b,
      ar.lift (ar.mul (ar.sub (nodeForm ar N I x.a) (nodeForm ar N I x.b)) (pform ar I.P x.g)) none)

/-- The extra branches' conductances for the tube pass, `(a, b, gd)` (spec §16.4): the ranged
resistors in list order, `gd = lift(pform(g))` (no aux symbol). -/
def branchesJ {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) :
    List (Node n r × Node n r × α) :=
  N.resx.map fun x => (x.a, x.b, ar.lift (pform ar I.P x.g) none)

/-- `F` stamps of the extra branches: `pairF a b i` each, in order. -/
def branchStampsF {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) :
    List (Nat × α) :=
  (branchesF ar N I).flatMap fun (a, b, i) => pairF ar a b i

/-- `J` stamps of the extra branches: `brJ a b gd` each, in order. -/
def branchStampsJ {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) :
    List (Nat × Nat × α) :=
  (branchesJ ar N I).flatMap fun (a, b, gd) => brJ ar a b gd

/-- Value `k` of a diode as a rational: a constant's value, `0` for an external parameter or
past the end (`NetCheck.Dev.shockleyDio.valsOk` rejects both where a constant is required). -/
def dioQ {n r nx : Nat} (d : Dio n r nx) (k : Nat) : Rat :=
  match d.vals.getD k (.const 0) with
  | .const q => q
  | .ext _ => 0

/-- The diode forms of spec §17.3 steps 1–4 on a pass, `(psi, phi, rt)`: `tau = T/T0`,
`lt = una(ln 0, tau)`, `rt = una(recip 0, T)`,
`psi = add(add(add(scale(lt, xn), scale(mul(Tm, rt), ceg)), lnIs), const_q(lnA))`,
`phi = add(psi, scale(mul(sub(X_a, X_b), rt), c))`, with `[lnIs, xn, c, ceg, lnA] = d.vals`. -/
def dioForms {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α)
    (d : Dio n r nx) : α × α × α :=
  let T := I.P.getD tIdx ar.zero
  let xn := dioQ d 1
  let c := dioQ d 2
  let ceg := dioQ d 3
  let tau := ar.scale T N.T0.den N.T0.num
  let lt := ar.una (.ln 0) tau
  let rt := ar.una (.recip 0) T
  let psi0 := ar.add (ar.scale lt xn.num xn.den) (ar.scale (ar.mul I.Tm rt) ceg.num ceg.den)
  let psi := ar.add (ar.add psi0 (srcForm ar I.P (d.vals.getD 0 (.const 0)))) (ar.constQ (dioQ d 4))
  let phi := ar.add psi
    (ar.scale (ar.mul (ar.sub (nodeForm ar N I d.a) (nodeForm ar N I d.b)) rt) c.num c.den)
  (psi, phi, rt)

/-- The diodes as branches for the residual pass, `(a, b, cur)` (spec §17.3): diode `j`'s
current `sub(una(exp, phi), una(exp, psi))` lifted to symbol `K1 + j` (`K1 = K + nM`). -/
def dioBranchesF {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α)
    (K1 : Nat) : List (Node n r × Node n r × α) :=
  (List.range N.diodes.length).zip N.diodes |>.map fun (j, d) =>
    let f := dioForms ar N I d
    (d.a, d.b, ar.lift (ar.sub (ar.una .exp f.2.1) (ar.una .exp f.1)) (some (K1 + j)))

/-- The diodes as branches for the tube pass, `(a, b, gd)` (spec §17.4): diode `j`'s conductance
`scale(mul(una(exp, phi), rt), c)` lifted to symbol `L1 + j` (`L1 = L0 + 3·nM`). -/
def dioBranchesJ {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α)
    (L1 : Nat) : List (Node n r × Node n r × α) :=
  (List.range N.diodes.length).zip N.diodes |>.map fun (j, d) =>
    let f := dioForms ar N I d
    let c := dioQ d 2
    (d.a, d.b, ar.lift (ar.scale (ar.mul (ar.una .exp f.2.1) f.2.2) c.num c.den) (some (L1 + j)))

/-- `F` stamps of the diodes: `pairF a b cur` each, in order. -/
def dioStampsF {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α)
    (K1 : Nat) : List (Nat × α) :=
  (dioBranchesF ar N I K1).flatMap fun (a, b, i) => pairF ar a b i

/-- `J` stamps of the diodes: `brJ a b gd` each, in order. -/
def dioStampsJ {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α)
    (L1 : Nat) : List (Nat × Nat × α) :=
  (dioBranchesJ ar N I L1).flatMap fun (a, b, gd) => brJ ar a b gd

/-- The guard lower bounds of the diodes on the tube pass (spec §17.5), per diode in order:
`lo(add_const(neg(phi), 128·D))`, then `lo(add_const(T, −D))`; each must be `> 0`. -/
def dioGuards {n r nx : Nat} (ar : Ar Form) (N : Netlist n r nx) (I : Inputs Form) : List Int :=
  N.diodes.flatMap fun d =>
    let f := dioForms ar N I d
    [(ar.addConst (ar.neg f.2.1) (128 * D)).lo, (ar.addConst (I.P.getD tIdx ar.zero) (-D)).lo]

/-! ## The two passes -/

/-- Tube pass length `L0 = m + 1 + n`. -/
def tubeL0 (n nx : Nat) : Nat := 7 + nx + 1 + n

/-- Output of the tube pass (spec §6.2): the tube-pass node forms `X` (one per unknown node),
`(d, vds)` per MOS in netlist order, and the `J` entries. -/
structure TubeOut where
  X : List Form
  dev : List (Form × Form)
  jac : List (Nat × Nat × Form)

/-- The tube pass (spec §6.2): inputs with the tube terms `(m + 1 + i, w_i, D)`, devices,
`J`. -/
def circuitForms {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) : TubeOut :=
  let ms := N.mosList
  let L0 := tubeL0 n nx
  let ar := tubeAr L0 (L0 + 3 * ms.length)
  let sy := leafSyms N B
  let I := mkInputs ar N L0 (7 + nx) sy L
    (fun i => unitNums n i (L.w.getD i 0 * D))
  let dev := ms.map (devDV ar N I)
  { X := I.X
    dev := dev
    jac := mosJs ar N I L0 0 ms dev L.regions ++ N.elems.flatMap (elemJ ar) }

/-- Residual pass `K = m + 1`. -/
def resK (nx : Nat) : Nat := 7 + nx + 1

/-- The residual pass (spec §6.5): inputs without tube terms, quadratic forms, the `F`
entries (row, form). -/
def residualForms {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) :
    List (Nat × QForm) :=
  let ms := N.mosList
  let K := resK nx
  let ar := resAr K (K + ms.length)
  let I := mkInputs ar N K (7 + nx) (leafSyms N B) L (fun _ => [])
  let dev := ms.map (devDV ar N I)
  mosFs ar N I K 0 ms dev L.regions ++ N.elems.flatMap (elemF ar N I)

end NetCheck
