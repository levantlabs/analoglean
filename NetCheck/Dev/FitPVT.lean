import NetCheck.Dev.FitPVTData
import NetCheck.Dev.Fit

/-!
# The DC check over a coordinate fit table (spec §18.8)

`NetCheck.Dev.FitPVT.checkCertC fits N R Sp s`: the §18 fit check with every MOS evaluated by its
card's coordinate fit (`winC fits M.name`): coordinate forms `s` from the parameter inputs
(item 2), coordinate polynomials `cpoly` (item 3), the moving-window bias `x, y, z` (item 4), the
current (item 5) and its partials (item 6) widened by the bands, and the six window guards on
`x, y, z` (item 7). The definitions mirror `Dev/Fit.lean` (same names, `C` for the coordinate
table); everything that does not touch a device is the original. Soundness:
`AnalogLean/Net/Dev/FitPVTSound.lean`.
-/

namespace NetCheck.Dev.FitPVT

open NetCheck.Dev.Fit (fx exactD distinct sc)

/-! ## §18.8 item 1: the table -/

/-- Total degree of an exponent list. -/
def deg (e : List Nat) : Nat := e.foldl (· + ·) 0

/-- A coordinate polynomial over `m` coordinates: every exponent list of length `m`, every
coefficient exact at scale `D`. -/
def cpolyOk (m : Nat) (q : CPoly) : Bool :=
  q.all fun t => t.1.length == m && exactD t.2

/-- Pairwise distinct bias exponents. -/
def distinctE : List (Nat × Nat × Nat) → Bool
  | [] => true
  | e :: es => !es.contains e && distinctE es

/-- One coordinate fit is admissible (§18.8 item 1). -/
def winOkC {nx : Nat} (w : FitDataC nx) : Bool :=
  let m := w.coords.length
  w.coords.all (fun c => decide (0 < c.2.2) && exactD c.2.1) &&
    cpolyOk m w.g0 && cpolyOk m w.d0 && cpolyOk m w.b0 &&
    (w.g0 ++ w.d0 ++ w.b0).all (fun t => decide (deg t.1 ≤ 1)) &&
    decide (0 < w.hg) && decide (0 < w.hd) && decide (0 < w.hb) &&
    [w.hg, w.hd, w.hb, w.epsI, w.epsGm, w.epsGds, w.epsGmb].all exactD &&
    decide (0 ≤ w.epsI) && decide (0 ≤ w.epsGm) && decide (0 ≤ w.epsGds) &&
    decide (0 ≤ w.epsGmb) &&
    w.terms.all (fun t => cpolyOk m t.2) && distinctE (w.terms.map (·.1))

/-- §18.8 item 1: distinct names, at most one window per entry, every window admissible. -/
def fitsOkC {nx : Nat} (fits : FitTableC nx) : Bool :=
  distinct (fits.map (·.1)) && fits.all (fun q => decide (q.2.length ≤ 1) && q.2.all winOkC)

/-- The polarity of the first MOS element named `nm` (`.n` if none). -/
def polOf {n r nx : Nat} (N : Netlist n r nx) (nm : String) : Pol :=
  match N.elems.find? (Elem.isMosNamed nm) with
  | some (.mos _ _ pol _ _ _ _ _ _) => pol
  | _ => .n

/-- `ownOk`: every `.ext k` coordinate of a card's fit occurs in the model list of the polarity
of every MOS element with that name; and every element of a name has the polarity of the first
(so a name reads one model list). -/
def ownOk {n r nx : Nat} (N : Netlist n r nx) (fits : FitTableC nx) : Bool :=
  N.elems.all fun e => match e with
    | .mos nm _ pol _ _ _ _ _ _ =>
        polOf N nm == pol &&
        (fitsOfC fits nm).all fun w => w.coords.all fun c => match c.1 with
          | .temp => true
          | .ext k => (N.model pol).contains (.ext k)
    | _ => true

/-- The window of the card named `nm`: the single window of `fitsOfC fits nm`, if exactly one. -/
def winC {nx : Nat} (fits : FitTableC nx) (nm : String) : Option (FitDataC nx) :=
  match fitsOfC fits nm with
  | [w] => some w
  | _ => none

/-- The window of a card, or a placeholder (the cover fails when a card has no window). -/
def winDC {nx : Nat} (fits : FitTableC nx) (nm : String) : FitDataC nx :=
  (winC fits nm).getD ⟨[], [], [], [], 0, 0, 0, [], 0, 0, 0, 0⟩

/-! ## §18.8 items 2–6: device forms -/

section
variable {α : Type} (ar : Ar α)

/-- Item 2: the normalised coordinate form `scale(add_const(v, −fx mid), half.den, half.num)`,
`v` the parameter input of the temperature or of the external. -/
def coordForm {nx : Nat} (I : Inputs α) (c : Coord nx × Rat × Rat) : α :=
  let v := match c.1 with
    | .temp => I.P.getD tIdx ar.zero
    | .ext k => I.P.getD (7 + k.val) ar.zero
  ar.scale (ar.addConst v (-fx c.2.1)) (c.2.2.den : Int) c.2.2.num

/-- The coordinate forms of a fit. -/
def sOf {nx : Nat} (I : Inputs α) (w : FitDataC nx) : List α :=
  w.coords.map (coordForm ar I)

/-- The factor list `[s_0]·e_0 ++ [s_1]·e_1 ++ …`. -/
def facs (s : List α) (e : List Nat) : List α :=
  (List.zipWith (fun x k => List.replicate k x) s e).flatten

/-- Left fold of `mul` from the first factor (no multiplication by 1). -/
def prodF : List α → α
  | [] => ar.zero
  | a :: t => t.foldl ar.mul a

/-- Left fold of `add` from the first summand; `const_q(0)` for the empty list. -/
def sumF : List α → α
  | [] => ar.constQ 0
  | a :: t => t.foldl ar.add a

/-- Item 3: one monomial `(e, c)`: `const_q(c)` if every exponent is 0, else
`scale(prod, c.num, c.den)`. -/
def monoC (s : List α) (m : List Nat × Rat) : α :=
  match facs s m.1 with
  | [] => ar.constQ m.2
  | f => sc ar (prodF ar f) m.2

/-- Item 3: a coordinate polynomial's form. -/
def cpoly (s : List α) (q : CPoly) : α :=
  sumF ar (q.map (monoC ar s))

/-- Item 4: the moving-window bias `(x, y, z)` of MOS `M`. -/
def coordsC {n r nx : Nat} (N : Netlist n r nx) (I : Inputs α) (M : Mos n r) (w : FitDataC nx) :
    α × α × α :=
  let s := sOf ar I w
  let xf := nodeForm ar N I
  let b := biasForms ar M.pol (xf M.d) (xf M.g) (xf M.s) (xf M.b)
  (ar.sub b.1 (cpoly ar s w.g0), ar.sub b.2.1 (cpoly ar s w.d0),
    ar.sub (ar.neg b.2.2) (cpoly ar s w.b0))

/-- The bias monomial's factor list `[x]·i ++ [y]·j ++ [z]·k`. -/
def bfacs (u : α × α × α) (e : Nat × Nat × Nat) : List α :=
  List.replicate e.1 u.1 ++ List.replicate e.2.1 u.2.1 ++ List.replicate e.2.2 u.2.2

/-- `a` times the bias monomial `e` (`a` itself for `e = 0`). -/
def termF (u : α × α × α) (a : α) (e : Nat × Nat × Nat) : α :=
  match bfacs u e with
  | [] => a
  | f => ar.mul a (prodF ar f)

/-- Item 5: the current, widened by `epsI`. -/
def curC {nx : Nat} (wid : α → Int → α) (s : List α) (u : α × α × α) (w : FitDataC nx) : α :=
  wid (sumF ar (w.terms.map fun t => termF ar u (cpoly ar s t.2) t.1)) (fx w.epsI)

/-- The derivative in bias coordinate `j` (0, 1, 2) of one term, if its exponent there is positive:
`scale(a, e_j, 1)` times the monomial with `e_j` lowered by one. -/
def dTerm (s : List α) (u : α × α × α) (j : Nat) (t : (Nat × Nat × Nat) × CPoly) : Option α :=
  let e := t.1
  let ej := match j with | 0 => e.1 | 1 => e.2.1 | _ => e.2.2
  if ej = 0 then none else
    let e' : Nat × Nat × Nat := match j with
      | 0 => (e.1 - 1, e.2.1, e.2.2)
      | 1 => (e.1, e.2.1 - 1, e.2.2)
      | _ => (e.1, e.2.1, e.2.2 - 1)
    some (termF ar u (ar.scale (cpoly ar s t.2) (ej : Int) 1) e')

/-- The unwidened derivative in bias coordinate `j`. -/
def dSum {nx : Nat} (s : List α) (u : α × α × α) (w : FitDataC nx) (j : Nat) : α :=
  sumF ar (w.terms.filterMap (dTerm ar s u j))

/-- Item 6: `(gm, gds, gsb)` widened by the derivative bands; `gsb = widen(neg(gb), epsGmb)`. -/
def derC {nx : Nat} (wid : α → Int → α) (s : List α) (u : α × α × α) (w : FitDataC nx) :
    α × α × α :=
  (wid (dSum ar s u w 0) (fx w.epsGm), wid (dSum ar s u w 1) (fx w.epsGds),
   wid (ar.neg (dSum ar s u w 2)) (fx w.epsGmb))

/-! ### Shared evaluation (the same values, computed once)

Within one device evaluation the coordinate monomials are shared by all the fit's coordinate
polynomials, and each term's coordinate polynomial by the current and its three derivatives.
`monoTab` holds the monomial products of the exponent lists of the fit's longest coordinate
polynomial; a monomial not in it is computed as in `monoC`. The forms are the ones `curC` and
`derC` compute (`curCT_eq`, `derCT_eq` in `AnalogLean/Net/Dev/FitPVTPass.lean`). -/

/-- The exponent lists the monomial table holds: those of the fit's longest polynomial. -/
def tabExps {nx : Nat} (w : FitDataC nx) : List (List Nat) :=
  ((w.g0 :: w.d0 :: w.b0 :: w.terms.map (·.2)).foldl
    (fun acc q => if acc.length < q.length then q else acc) []).map (·.1)

/-- The monomial products `prodF(facs(s, e))` of the exponent lists `es`. -/
def monoTab (s : List α) (es : List (List Nat)) : List (List Nat × α) :=
  es.map fun e => (e, prodF ar (facs s e))

/-- The monomial product of `e`: from the table, else computed. -/
def monoV (s : List α) (tab : List (List Nat × α)) (e : List Nat) : α :=
  match tab.lookup e with
  | some v => v
  | none => prodF ar (facs s e)

/-- `monoC` with the monomial product from the table. -/
def monoCT (s : List α) (tab : List (List Nat × α)) (m : List Nat × Rat) : α :=
  match facs s m.1 with
  | [] => ar.constQ m.2
  | _ => sc ar (monoV ar s tab m.1) m.2

/-- `cpoly` with the monomial products from the table. -/
def cpolyT (s : List α) (tab : List (List Nat × α)) (q : CPoly) : α :=
  sumF ar (q.map (monoCT ar s tab))

/-- Each term's bias exponents with its coordinate polynomial's form. -/
def termCs {nx : Nat} (s : List α) (w : FitDataC nx) : List ((Nat × Nat × Nat) × α) :=
  let tab := monoTab ar s (tabExps w)
  w.terms.map fun t => (t.1, cpolyT ar s tab t.2)

/-- `curC` on the terms' forms. -/
def curCT {nx : Nat} (wid : α → Int → α) (u : α × α × α) (w : FitDataC nx)
    (tc : List ((Nat × Nat × Nat) × α)) : α :=
  wid (sumF ar (tc.map fun t => termF ar u t.2 t.1)) (fx w.epsI)

/-- `dTerm` on a term's form. -/
def dTermT (u : α × α × α) (j : Nat) (t : (Nat × Nat × Nat) × α) : Option α :=
  let e := t.1
  let ej := match j with | 0 => e.1 | 1 => e.2.1 | _ => e.2.2
  if ej = 0 then none else
    let e' : Nat × Nat × Nat := match j with
      | 0 => (e.1 - 1, e.2.1, e.2.2)
      | 1 => (e.1, e.2.1 - 1, e.2.2)
      | _ => (e.1, e.2.1, e.2.2 - 1)
    some (termF ar u (ar.scale t.2 (ej : Int) 1) e')

/-- `derC` on the terms' forms. -/
def derCT {nx : Nat} (wid : α → Int → α) (u : α × α × α) (w : FitDataC nx)
    (tc : List ((Nat × Nat × Nat) × α)) : α × α × α :=
  (wid (sumF ar (tc.filterMap (dTermT ar u 0))) (fx w.epsGm),
   wid (sumF ar (tc.filterMap (dTermT ar u 1))) (fx w.epsGds),
   wid (ar.neg (sumF ar (tc.filterMap (dTermT ar u 2)))) (fx w.epsGmb))

/-- The `J` entries of MOS number `j` (`Fit.mosJ` with the coordinate fit's partials). -/
def mosJ {n r nx : Nat} (fits : FitTableC nx) (wid : α → Int → α) (N : Netlist n r nx)
    (I : Inputs α) (L0 j : Nat) (M : Mos n r) : List (Nat × Nat × α) :=
  let w := winDC fits M.name
  let s := sOf ar I w
  let g := derCT ar wid (coordsC ar N I M w) w (termCs ar s w)
  let gm := ar.lift g.1 (some (L0 + 3 * j))
  let gds := ar.lift g.2.1 (some (L0 + 3 * j + 1))
  let gsb := ar.lift g.2.2 (some (L0 + 3 * j + 2))
  let js := ar.sub gsb (ar.add gm gds)
  let cols := [(M.g.idx, gm), (M.d.idx, gds), (M.s.idx, js)]
  (match M.d.idx with | some i => jRow ar i false cols | none => []) ++
  (match M.s.idx with | some i => jRow ar i true cols | none => [])

/-- The `F` entries of MOS number `j` (`Fit.mosF` with the coordinate fit's current). -/
def mosF {n r nx : Nat} (fits : FitTableC nx) (wid : α → Int → α) (N : Netlist n r nx)
    (I : Inputs α) (K j : Nat) (M : Mos n r) : List (Nat × α) :=
  let w := winDC fits M.name
  let s := sOf ar I w
  let cur := ar.lift (curCT ar wid (coordsC ar N I M w) w (termCs ar s w)) (some (K + j))
  let sI := match M.pol with | .n => cur | .p => ar.neg cur
  (match M.d.idx with | some i => [(i, sI)] | none => []) ++
  (match M.s.idx with | some i => [(i, ar.neg sI)] | none => [])

/-- `J` entries of the MOS devices from number `j` on. -/
def mosJs {n r nx : Nat} (fits : FitTableC nx) (wid : α → Int → α) (N : Netlist n r nx)
    (I : Inputs α) (L0 : Nat) : Nat → List (Mos n r) → List (Nat × Nat × α)
  | j, M :: ms => mosJ ar fits wid N I L0 j M ++ mosJs fits wid N I L0 (j + 1) ms
  | _, [] => []

/-- `F` entries of the MOS devices from number `j` on. -/
def mosFs {n r nx : Nat} (fits : FitTableC nx) (wid : α → Int → α) (N : Netlist n r nx)
    (I : Inputs α) (K : Nat) : Nat → List (Mos n r) → List (Nat × α)
  | j, M :: ms => mosF ar fits wid N I K j M ++ mosFs fits wid N I K (j + 1) ms
  | _, [] => []

end

/-! ## Passes -/

/-- The tube pass (§6.2 with §18.8). -/
def circuitForms {n r nx : Nat} (fits : FitTableC nx) (N : Netlist n r nx) (B : Box)
    (L : LeafData) : Fit.TubeOutF :=
  let ms := N.mosList
  let L0 := tubeL0 n nx
  let ar := tubeAr L0 (L0 + 3 * ms.length)
  let I := mkInputs ar N L0 (7 + nx) (leafSyms N B) L
    (fun i => unitNums n i (L.w.getD i 0 * D))
  { X := I.X
    coords := ms.map fun M => coordsC ar N I M (winDC fits M.name)
    jac := mosJs ar fits Form.widen N I L0 0 ms ++ N.elems.flatMap (elemJ ar) }

/-- The residual pass (§6.5 with §18.8). -/
def residualForms {n r nx : Nat} (fits : FitTableC nx) (N : Netlist n r nx) (B : Box)
    (L : LeafData) : List (Nat × QForm) :=
  let ms := N.mosList
  let K := resK nx
  let ar := resAr K (K + ms.length)
  let I := mkInputs ar N K (7 + nx) (leafSyms N B) L (fun _ => [])
  mosFs ar fits QForm.widen N I K 0 ms ++ N.elems.flatMap (elemF ar N I)

/-! ## §18.8 item 7: the leaf -/

/-- The six window-guard lower bounds of one MOS on the moving window (each must be `> 0`). -/
def guardLos {nx : Nat} (w : FitDataC nx) (u : Form × Form × Form) : List Int :=
  [(u.1.addConst (fx w.hg)).lo, (u.1.neg.addConst (fx w.hg)).lo,
   (u.2.1.addConst (fx w.hd)).lo, (u.2.1.neg.addConst (fx w.hd)).lo,
   (u.2.2.addConst (fx w.hb)).lo, (u.2.2.neg.addConst (fx w.hb)).lo]

/-- The window guards of all MOS in netlist order (lists of different lengths fail). -/
def windowGuards {n r nx : Nat} (fits : FitTableC nx) :
    List (Mos n r) → List (Form × Form × Form) → List Int
  | M :: ms, u :: us => guardLos (winDC fits M.name) u ++ windowGuards fits ms us
  | [], [] => []
  | _, _ => [0]

/-- Item 7: every window guard lower bound is `> 0`. -/
def guardsOk {n r nx : Nat} (fits : FitTableC nx) (N : Netlist n r nx) (T : Fit.TubeOutF) :
    Bool :=
  (windowGuards fits N.mosList T.coords).all (fun x => decide (0 < x))

/-- §6.5 stage function: `ρ2` of a coordinate-fit leaf. -/
def residualRho {n r nx : Nat} (fits : FitTableC nx) (N : Netlist n r nx) (B : Box)
    (L : LeafData) : List Int :=
  residualRhoOf n (resK nx) (resK nx + N.mosList.length) L.C (residualForms fits N B L)

/-- The stages after the structure checks (§6.2–§6.6, §6.8 with §18.8). -/
def leafStagesOk {n r nx : Nat} (fits : FitTableC nx) (N : Netlist n r nx) (B : Box)
    (L : LeafData) (Sp : Spec n) : Bool :=
  let T := circuitForms fits N B L
  let B2 := boundBOf n (tubeLt N) L.C T.jac
  let rho := residualRho fits N B L
  guardsOk fits N T && contractionOk n B2 L.w && selfMapOk n B2 rho L.w && claimOk Sp T.X L.w

/-- The coordinate-fit leaf check (§4.3, §18.8). -/
def checkLeaf {n r nx : Nat} (fits : FitTableC nx) (N : Netlist n r nx) (B : Box)
    (L : LeafData) (Sp : Spec n) : Bool :=
  structureOk N B L Sp && leafStagesOk fits N B L Sp

/-- Check a tree over box `B` with at most `k` more splits on the path (§7). -/
def checkTree {n r nx : Nat} (fits : FitTableC nx) (N : Netlist n r nx) (Sp : Spec n) :
    Nat → Tree → Box → Bool
  | _, .leaf d, B => checkLeaf fits N B d Sp
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkTree fits N Sp k lo (lowerBox B dim cut) &&
      checkTree fits N Sp k hi (upperBox B dim cut)

/-- The coordinate-fit cover check (§18.2 with §18.8 item 1). -/
def checkCover {n r nx : Nat} (fits : FitTableC nx) (N : Netlist n r nx) (R : Ranges nx)
    (Sp : Spec n) (t : Tree) : Bool :=
  specSignsOk N Sp && N.plainVals && N.tagsOk (.named "fitpvt") && rangesOk R &&
    fitsOkC fits && ownOk N fits &&
    N.mosList.all (fun M => (winC fits M.name).isSome) && decide (Sp.rads.length = n) &&
    checkTree fits N Sp Parse.maxSplits t (rootBox R)

/-- Parse a certificate text (§8.1) and check it over the coordinate fit table. -/
def checkCertC {n r nx : Nat} (fits : FitTableC nx) (N : Netlist n r nx) (R : Ranges nx)
    (Sp : Spec n) (s : String) : Bool :=
  match parseCert s with
  | some t => checkCover fits N R Sp t
  | none => false

end NetCheck.Dev.FitPVT
