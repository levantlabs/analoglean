import NetCheck.Dev.FitData
import NetCheck.Cover
import NetCheck.Unary

/-!
# The DC check over a fit table (spec §18)

`NetCheck.Dev.Fit.checkCertF fits N R Sp s`: the §4–§8 DC check with every MOS evaluated by its
card's local fit (`win fits M.name`): window coordinates `x, y, z` (§18.3 steps 1–2), the fitted
quadratic widened by `epsI` (current), its partials widened by the derivative bands, and six
window guards per MOS in place of the region guards and the §6.7 specs (§18.4). The definitions
mirror `Dev/DC.lean` (same names, fit table first); everything that does not touch a device
(structure checks, inputs, resistors and sources, `B`, ρ, contraction, self-map, claim, cover
boxes) is the original. Soundness: `AnalogLean/Net/Dev/FitSound.lean`.
-/

namespace NetCheck.Dev.Fit

/-! ## §18.1 The fit table -/

/-- `q·D` as an integer (exact when `q` is a multiple of `1/D`, which `fitsOk` checks). -/
def fx (q : Rat) : Int := q.num * D / q.den

/-- `q` is a multiple of `1/D`. -/
def exactD (q : Rat) : Bool := (q.num * D) % (q.den : Int) == 0

/-- The twenty values of a window. -/
def fitVals (w : FitData) : List Rat :=
  [w.g0, w.d0, w.b0, w.hg, w.hd, w.hb, w.c0, w.cg, w.cd, w.cb, w.cgg, w.cgd, w.cdd, w.cgb,
    w.cdb, w.cbb, w.epsI, w.epsGm, w.epsGds, w.epsGmb]

/-- One window is admissible: every value exact at scale `D`, every band `≥ 0`. -/
def winOk (w : FitData) : Bool :=
  (fitVals w).all exactD && decide (0 ≤ w.epsI) && decide (0 ≤ w.epsGm) && decide (0 ≤ w.epsGds) &&
    decide (0 ≤ w.epsGmb)

/-- Pairwise distinct names. -/
def distinct : List String → Bool
  | [] => true
  | s :: ss => !ss.contains s && distinct ss

/-- §18.1: distinct names, at most one window per entry, every window admissible. -/
def fitsOk (fits : FitTable) : Bool :=
  distinct (fits.map (·.1)) && fits.all (fun q => decide (q.2.length ≤ 1) && q.2.all winOk)

/-- The window of the card named `nm`: the single window of `fitsOf fits nm`, if exactly one. -/
def win (fits : FitTable) (nm : String) : Option FitData :=
  match fitsOf fits nm with
  | [w] => some w
  | _ => none

/-- The window of a card, or a placeholder (the cover fails when a card has no window). -/
def winD (fits : FitTable) (nm : String) : FitData :=
  (win fits nm).getD
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-! ## §18.3 Device forms -/

section
variable {α : Type} (ar : Ar α)

/-- `scale(A, q.num, q.den)`. -/
def sc (A : α) (q : Rat) : α := ar.scale A q.num q.den

/-- The window coordinates `(x, y, z)` of MOS `M` (§18.3 steps 1–2). -/
def coords {n r nx : Nat} (N : Netlist n r nx) (I : Inputs α) (M : Mos n r) (w : FitData) :
    α × α × α :=
  let xf := nodeForm ar N I
  let b := biasForms ar M.pol (xf M.d) (xf M.g) (xf M.s) (xf M.b)
  (ar.addConst b.1 (-fx w.g0), ar.addConst b.2.1 (-fx w.d0),
    ar.addConst (ar.neg b.2.2) (-fx w.b0))

/-- The fitted current, widened by `epsI` (§18.3 step 3). -/
def curF (wid : α → Int → α) (u : α × α × α) (w : FitData) : α :=
  let x := u.1
  let y := u.2.1
  let z := u.2.2
  let s := ar.add (ar.add (ar.add (ar.add (ar.add (ar.add (ar.add (ar.add (ar.add
    (ar.constQ w.c0) (sc ar x w.cg)) (sc ar y w.cd)) (sc ar z w.cb))
    (sc ar (ar.mul x x) w.cgg)) (sc ar (ar.mul x y) w.cgd)) (sc ar (ar.mul y y) w.cdd))
    (sc ar (ar.mul x z) w.cgb)) (sc ar (ar.mul y z) w.cdb)) (sc ar (ar.mul z z) w.cbb)
  wid s (fx w.epsI)

/-- `c + sc(x, a) + sc(y, b) + sc(z, e)`. -/
def lin (u : α × α × α) (c a b e : Rat) : α :=
  ar.add (ar.add (ar.add (ar.constQ c) (sc ar u.1 a)) (sc ar u.2.1 b)) (sc ar u.2.2 e)

/-- `(gm, gds, gsb)` widened by the derivative bands (§18.3 step 4). -/
def derF (wid : α → Int → α) (u : α × α × α) (w : FitData) : α × α × α :=
  (wid (lin ar u w.cg (2 * w.cgg) w.cgd w.cgb) (fx w.epsGm),
   wid (lin ar u w.cd w.cgd (2 * w.cdd) w.cdb) (fx w.epsGds),
   wid (ar.neg (lin ar u w.cb w.cgb w.cdb (2 * w.cbb))) (fx w.epsGmb))

/-- The `J` entries of MOS number `j` (§18.3 step 5; `Dev.mosJ` with the fitted partials). -/
def mosJ {n r nx : Nat} (fits : FitTable) (wid : α → Int → α) (N : Netlist n r nx)
    (I : Inputs α) (L0 j : Nat) (M : Mos n r) : List (Nat × Nat × α) :=
  let w := winD fits M.name
  let g := derF ar wid (coords ar N I M w) w
  let gm := ar.lift g.1 (some (L0 + 3 * j))
  let gds := ar.lift g.2.1 (some (L0 + 3 * j + 1))
  let gsb := ar.lift g.2.2 (some (L0 + 3 * j + 2))
  let js := ar.sub gsb (ar.add gm gds)
  let cols := [(M.g.idx, gm), (M.d.idx, gds), (M.s.idx, js)]
  (match M.d.idx with | some i => jRow ar i false cols | none => []) ++
  (match M.s.idx with | some i => jRow ar i true cols | none => [])

/-- The `F` entries of MOS number `j` (`Dev.mosF` with the fitted current). -/
def mosF {n r nx : Nat} (fits : FitTable) (wid : α → Int → α) (N : Netlist n r nx)
    (I : Inputs α) (K j : Nat) (M : Mos n r) : List (Nat × α) :=
  let w := winD fits M.name
  let cur := ar.lift (curF ar wid (coords ar N I M w) w) (some (K + j))
  let sI := match M.pol with | .n => cur | .p => ar.neg cur
  (match M.d.idx with | some i => [(i, sI)] | none => []) ++
  (match M.s.idx with | some i => [(i, ar.neg sI)] | none => [])

/-- `J` entries of the MOS devices from number `j` on. -/
def mosJs {n r nx : Nat} (fits : FitTable) (wid : α → Int → α) (N : Netlist n r nx)
    (I : Inputs α) (L0 : Nat) : Nat → List (Mos n r) → List (Nat × Nat × α)
  | j, M :: ms => mosJ ar fits wid N I L0 j M ++ mosJs fits wid N I L0 (j + 1) ms
  | _, [] => []

/-- `F` entries of the MOS devices from number `j` on. -/
def mosFs {n r nx : Nat} (fits : FitTable) (wid : α → Int → α) (N : Netlist n r nx)
    (I : Inputs α) (K : Nat) : Nat → List (Mos n r) → List (Nat × α)
  | j, M :: ms => mosF ar fits wid N I K j M ++ mosFs fits wid N I K (j + 1) ms
  | _, [] => []

end

/-! ## Passes -/

/-- The tube pass: node forms, the window coordinates of every MOS, `J`. -/
structure TubeOutF where
  X : List Form
  coords : List (Form × Form × Form)
  jac : List (Nat × Nat × Form)

/-- The tube pass (§6.2 with §18.3). -/
def circuitForms {n r nx : Nat} (fits : FitTable) (N : Netlist n r nx) (B : Box) (L : LeafData) :
    TubeOutF :=
  let ms := N.mosList
  let L0 := tubeL0 n nx
  let ar := tubeAr L0 (L0 + 3 * ms.length)
  let I := mkInputs ar N L0 (7 + nx) (leafSyms N B) L
    (fun i => unitNums n i (L.w.getD i 0 * D))
  { X := I.X
    coords := ms.map fun M => coords ar N I M (winD fits M.name)
    jac := mosJs ar fits Form.widen N I L0 0 ms ++ N.elems.flatMap (elemJ ar) }

/-- The residual pass (§6.5 with §18.3). -/
def residualForms {n r nx : Nat} (fits : FitTable) (N : Netlist n r nx) (B : Box) (L : LeafData) :
    List (Nat × QForm) :=
  let ms := N.mosList
  let K := resK nx
  let ar := resAr K (K + ms.length)
  let I := mkInputs ar N K (7 + nx) (leafSyms N B) L (fun _ => [])
  mosFs ar fits QForm.widen N I K 0 ms ++ N.elems.flatMap (elemF ar N I)

/-! ## §18.4 The fit leaf -/

/-- The six window-guard lower bounds of one MOS (each must be `> 0`). -/
def guardLos (w : FitData) (u : Form × Form × Form) : List Int :=
  [(u.1.addConst (fx w.hg)).lo, (u.1.neg.addConst (fx w.hg)).lo,
   (u.2.1.addConst (fx w.hd)).lo, (u.2.1.neg.addConst (fx w.hd)).lo,
   (u.2.2.addConst (fx w.hb)).lo, (u.2.2.neg.addConst (fx w.hb)).lo]

/-- The window guards of all MOS in netlist order (lists of different lengths fail). -/
def windowGuards {n r : Nat} (fits : FitTable) :
    List (Mos n r) → List (Form × Form × Form) → List Int
  | M :: ms, u :: us => guardLos (winD fits M.name) u ++ windowGuards fits ms us
  | [], [] => []
  | _, _ => [0]

/-- §18.4: every window guard lower bound is `> 0`. -/
def guardsOk {n r nx : Nat} (fits : FitTable) (N : Netlist n r nx) (T : TubeOutF) : Bool :=
  (windowGuards fits N.mosList T.coords).all (fun x => decide (0 < x))

/-- §6.5 stage function: `ρ2` of a fit leaf. -/
def residualRho {n r nx : Nat} (fits : FitTable) (N : Netlist n r nx) (B : Box) (L : LeafData) :
    List Int :=
  residualRhoOf n (resK nx) (resK nx + N.mosList.length) L.C (residualForms fits N B L)

/-- The stages after the structure checks (§6.2–§6.6, §6.8 with §18.4). -/
def leafStagesOk {n r nx : Nat} (fits : FitTable) (N : Netlist n r nx) (B : Box) (L : LeafData)
    (Sp : Spec n) : Bool :=
  let T := circuitForms fits N B L
  let B2 := boundBOf n (tubeLt N) L.C T.jac
  let rho := residualRho fits N B L
  guardsOk fits N T && contractionOk n B2 L.w && selfMapOk n B2 rho L.w && claimOk Sp T.X L.w

/-- The fit leaf check (§4.3, §18.4). -/
def checkLeaf {n r nx : Nat} (fits : FitTable) (N : Netlist n r nx) (B : Box) (L : LeafData)
    (Sp : Spec n) : Bool :=
  structureOk N B L Sp && leafStagesOk fits N B L Sp

/-- Check a tree over box `B` with at most `k` more splits on the path (§7). -/
def checkTree {n r nx : Nat} (fits : FitTable) (N : Netlist n r nx) (Sp : Spec n) :
    Nat → Tree → Box → Bool
  | _, .leaf d, B => checkLeaf fits N B d Sp
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkTree fits N Sp k lo (lowerBox B dim cut) &&
      checkTree fits N Sp k hi (upperBox B dim cut)

/-- The fit cover check (§18.2). -/
def checkCover {n r nx : Nat} (fits : FitTable) (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (t : Tree) : Bool :=
  specSignsOk N Sp && N.plainVals && N.tagsOk (.named "fit") && rangesOk R && fitsOk fits &&
    N.mosList.all (fun M => (win fits M.name).isSome) && decide (Sp.rads.length = n) &&
    checkTree fits N Sp Parse.maxSplits t (rootBox R)

/-- Parse a certificate text (§8.1) and check it over the fit table. -/
def checkCertF {n r nx : Nat} (fits : FitTable) (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (s : String) : Bool :=
  match parseCert s with
  | some t => checkCover fits N R Sp t
  | none => false

end NetCheck.Dev.Fit
