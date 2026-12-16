import NetCheck.Cover

/-!
# Netlist checker: the gain stage (spec §9)

`checkGainLeaf N G B L g` is the gain stage of `docs/net-checker-spec.md` §9 (Python reference
`gen/net/gain.py`, `gain_stage` and the structure items 9–12 of `data_structure`) for a leaf
whose DC data `L` the DC check accepts; `checkGLeaf` is the DC leaf check and the gain stage,
`checkCoverGain` the cover over a gain tree (`GTree`), `checkGCert` the same on the certificate
text of spec §8.4 (`parseGCert`, in `NetCheck/Parse.lean`). The verdicts equal Python's `ok`;
failure stages and messages are not computed.

Structure (one small function per spec subsection):

* §9.6 `gainShapeOk`, `gainWPosOk`, `gainSpecOk` (`gainStructureOk`), checked first, so that no
  default accessor value is read on a passing check;
* §9.3 the system: `gainM` (the matrix `M` as `J` entries, like `circuitForms`' `jac`) and
  `gainR` (the right-hand side `r` as `(row, form)` entries, like the residual pass' `F`). Both
  forms are one construction, `extCol` (minus the derivative of the residual in an external
  parameter `k`) on the tube pass of a netlist `N₀` with inputs `I`:
  - form 2 (`transfer src o`): `N₀ = N`, the leaf's tube-pass inputs, `k = src`; `M` is
    `(circuitForms N B L).jac` itself;
  - form 1 (`loop dev`): `N₀ = N.breakAt dev` (the semantics' loop break: the device's gate on
    a new last rail driven by the new last external parameter, the test voltage) with the
    leaf's tube-pass inputs extended by one parameter form, the gate node's own form `X_g`
    (`brkInputs`), and `k = nx`. The symbol layout (base length `L0`, full length `Lt`, aux
    symbols `L0 + 3j…`) is the one of `N`, as in the Python reference (`broken_netlist`,
    `node_column` with `X_β = X_g`);
* §9.4 `gainBg` (= the §6.4 function `boundBOf` with `C := Cg`, `J := M`) and `gainRg`
  (`|Cg·(M·xg − D·r)|` formed coefficient by coefficient: `eTerms`, `rowSumF`, `rgEntry`);
* §9.5 `gainContractionAt`, `gainEnclosureAt` per row (`gainRowsOk`), then `gainMinOk` on the
  gain bound `gainBound = s·σ·xg_o − wg_o`.

Entries instead of summed matrices: every later use is linear in the entries (forms add
exactly, remainders add), so this gives the integers of the Python reference, which sums first.
-/

namespace NetCheck

/-! ## §9.6 Structure of the gain data and the gain spec -/

/-- Item 10: `Cg` has `n` rows of `n` entries, `xg` and `wg` have `n` entries. -/
def gainShapeOk (n : Nat) (g : GainData) : Bool :=
  g.C.length == n && g.C.all (fun row => row.length == n) && g.x.length == n && g.w.length == n

/-- Item 11: every `wg_i > 0`. -/
def gainWPosOk (g : GainData) : Bool := g.w.all (fun x => decide (0 < x))

/-- `v` is external parameter `k`. -/
def SrcVal.isExt {nx : Nat} (k : Nat) : SrcVal nx → Bool
  | .ext j => j.val == k
  | .const _ => false

/-- The source value of an element that is a current source (`none` otherwise). -/
def Elem.isrcVal {n r nx : Nat} : Elem n r nx → Option (SrcVal nx)
  | .isrc _ _ _ v => some v
  | _ => none

/-- Number of sources (rails and current sources) whose value is external parameter `k`. -/
def extUses {n r nx : Nat} (N : Netlist n r nx) (k : Nat) : Nat :=
  ((List.finRange r).filter (fun j => (N.railVal j).isExt k)).length +
    (N.elems.filter (fun e => match e.isrcVal with | some v => v.isExt k | none => false)).length

/-- Whether external parameter `k` is a ranged `λ0` (of `techN` or `techP`). Only the gain and
solve specs consult it. An index shared between a `λ0` and a source, or between the two
polarities' `λ0`, is not rejected for DC: the semantics reads one value for both uses, which is
consistent (the front end never emits such a netlist). -/
def lamExt {n r nx : Nat} (N : Netlist n r nx) (k : Nat) : Bool :=
  N.techN.lambda0.isExt k || N.techP.lambda0.isExt k

/-- Item 12: the spec against the netlist. Form 1: exactly one element is a MOS named `dev`
and its gate is a free node (`brkGate`). Form 2: `src` is an external parameter used by exactly
one source (a rail, i.e. a V source, or a current source; the Lean form of "a ranged V or I
element") and not used as a ranged `λ0` (`lamExt`); `out` is a free node by its type. `min` has
a positive denominator. -/
def gainSpecOk {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) : Bool :=
  (match G.kind with
   | .loop dev => (N.brkGate dev).isSome
   | .transfer src _ => decide (src < nx) && extUses N src == 1 && !lamExt N src) &&
  decide (0 < G.min.den)

/-- All gain structure checks (items 10–12; item 9 holds by the type `GTree`), and the box has
one pair per parameter (so that the parameter forms are `7 + nx` long, see `brkInputs`). -/
def gainStructureOk {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (B : Box)
    (g : GainData) : Bool :=
  B.length == 7 + nx && gainShapeOk n g && gainWPosOk g && gainSpecOk N G

/-! ## §9.3 The gain system -/

/-- The leaf's tube-pass inputs (spec §6.2), as `circuitForms` builds them. -/
def gainInputs {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) : Inputs Form :=
  mkInputs (tubeAr (tubeL0 n nx) (tubeLt N)) N (tubeL0 n nx) (7 + nx) (leafSyms N B) L
    (fun i => unitNums n i (L.w.getD i 0 * D))

/-- The inputs of the broken netlist: the parameter forms extended by the form of free node
`g` (the test voltage, external parameter `nx` of `N.breakAt dev`, equals the gate node's own
voltage); `L0` is the base length (the default of `getD`, as `nodeForm`). -/
def brkInputs (L0 : Nat) (I : Inputs Form) (g : Nat) : Inputs Form :=
  { I with P := I.P ++ [I.X.getD g (Form.const 0 L0)] }

/-- The `J` entries of the tube pass of `N₀` with inputs `I` (the `jac` of `circuitForms`,
over the base length `L0` and full length `Lt` given). -/
def jacOf {n r nx : Nat} (N₀ : Netlist n r nx) (L0 Lt : Nat) (I : Inputs Form)
    (regs : List Region) : List (Nat × Nat × Form) :=
  let ar := tubeAr L0 Lt
  mosJs ar N₀ I L0 0 N₀.mosList (N₀.mosList.map (devDV ar N₀ I)) regs ++
    N₀.elems.flatMap (elemJ ar)

/-- The lifted partials `(gmL, gdsL, gsbL, jsL)` of MOS number `j` (spec §9.3): exactly the
forms `mosJ` adds to `J`; `none` for `cutoff`. -/
def mosParts {n r nx : Nat} (N : Netlist n r nx) (I : Inputs Form) (L0 Lt j : Nat) (M : Mos n r)
    (dv : Form × Form) (tag : Region) : Option (Form × Form × Form × Form) :=
  match tag with
  | .cutoff => none
  | _ =>
    let ar := tubeAr L0 Lt
    let pb := polBase M.pol
    let lam := lamOf ar N I M
    let k := kForm ar (I.P.getD pb ar.zero) I.TH M.wl
    let s := sForm ar dv.2 lam
    let g := devG ar tag k dv.1 dv.2 s lam
    let gsb := ar.neg (ar.mul (I.P.getD (pb + 2) ar.zero) g.1)
    let gm := ar.lift g.1 (some (L0 + 3 * j))
    let gds := ar.lift g.2 (some (L0 + 3 * j + 1))
    let gsb' := ar.lift gsb (some (L0 + 3 * j + 2))
    some (gm, gds, gsb', Form.sub gsb' (Form.add gm gds))

/-- Right-hand-side entries `(row, neg(±f))` of one form `f` on a terminal equal to `v`: the
column contribution `f` into the drain row (`+`) and `neg(f)` into the source row, negated
(`r = neg(col)`, spec §9.3). -/
def termR {n r : Nat} (M : Mos n r) (f : Form) : List (Nat × Form) :=
  (match M.d.idx with | some i => [(i, Form.neg f)] | none => []) ++
  (match M.s.idx with | some i => [(i, Form.neg (Form.neg f))] | none => [])

/-- The right-hand-side entries of one MOS for the fixed node `v`: for each (terminal, form)
in the order `(g, gmL)`, `(d, gdsL)`, `(s, jsL)`, `(b, neg(gsbL))` whose terminal is `v`. -/
def mosR {n r : Nat} (v : Node n r) (M : Mos n r) :
    Option (Form × Form × Form × Form) → List (Nat × Form)
  | none => []
  | some (gm, gds, gsb, js) =>
    (if M.g = v then termR M gm else []) ++ (if M.d = v then termR M gds else []) ++
    (if M.s = v then termR M js else []) ++ (if M.b = v then termR M (Form.neg gsb) else [])

/-- The MOS part of the right-hand side for the fixed node `v`, devices from number `j` on. -/
def mosRs {n r nx : Nat} (N : Netlist n r nx) (I : Inputs Form) (L0 Lt : Nat) (v : Node n r) :
    Nat → List (Mos n r) → List (Form × Form) → List Region → List (Nat × Form)
  | j, M :: ms, dv :: dvs, t :: ts =>
    mosR v M (mosParts N I L0 Lt j M dv t) ++ mosRs N I L0 Lt v (j + 1) ms dvs ts
  | _, _, _, _ => []

/-- The resistor part of the right-hand side for the fixed node `v`: a resistor `(a, b)` with
`a = v` and `b` free gives `(b, neg(neg(gf)))`, with `b = v` and `a` free `(a, neg(neg(gf)))`
(`gf = const_q(G)` of full length, as `elemJ`). -/
def elemR {n r nx : Nat} (Lt : Nat) (v : Node n r) : Elem n r nx → List (Nat × Form)
  | .res _ a b g =>
    let gf := Form.constQ g Lt
    (if a = v then (match b.idx with | some i => [(i, Form.neg (Form.neg gf))] | none => [])
     else []) ++
    (if b = v then (match a.idx with | some i => [(i, Form.neg (Form.neg gf))] | none => [])
     else [])
  | _ => []

/-- The right-hand-side entries `r = neg(∂F/∂v)` of the fixed node `v` (the V-source rule of
spec §9.3 form 2). -/
def nodeR {n r nx : Nat} (N₀ : Netlist n r nx) (I : Inputs Form) (L0 Lt : Nat)
    (dev : List (Form × Form)) (regs : List Region) (v : Node n r) : List (Nat × Form) :=
  mosRs N₀ I L0 Lt v 0 N₀.mosList dev regs ++ N₀.elems.flatMap (elemR Lt v)

/-- The right-hand-side entries of a current source whose value is external parameter `k`
(`∂F_a/∂u = 1`, `∂F_b/∂u = −1`): `(a, κ(−D))`, `(b, κ(D))` for free terminals. -/
def isrcR {n r nx : Nat} (Lt k : Nat) : Elem n r nx → List (Nat × Form)
  | .isrc _ a b v =>
    if v.isExt k then
      (match a.idx with | some i => [(i, Form.const (-D) Lt)] | none => []) ++
      (match b.idx with | some i => [(i, Form.const D Lt)] | none => [])
    else []
  | _ => []

/-- The right-hand side `r = −∂F/∂u_k` (entries) of external parameter `k` of `N₀`: the node
rule for every rail whose value is parameter `k`, and every current source with that value. -/
def extR {n r nx : Nat} (N₀ : Netlist n r nx) (I : Inputs Form) (L0 Lt : Nat)
    (dev : List (Form × Form)) (regs : List Region) (k : Nat) : List (Nat × Form) :=
  (List.finRange r).flatMap (fun j =>
    if (N₀.railVal j).isExt k then nodeR N₀ I L0 Lt dev regs (.rail j) else []) ++
  N₀.elems.flatMap (isrcR Lt k)

/-- Form 1: the `J` entries of the broken netlist `N.breakAt dev` with the test voltage's form
`X_g` (gate on free node `g`). -/
def brkJac {n r nx : Nat} (N : Netlist n r nx) (dev : String) (g : Nat) (B : Box)
    (L : LeafData) : List (Nat × Nat × Form) :=
  jacOf (N.breakAt dev) (tubeL0 n nx) (tubeLt N) (brkInputs (tubeL0 n nx) (gainInputs N B L) g)
    L.regions

/-- Form 1: the right-hand side, `neg` of the column of the test voltage (parameter `nx` of the
broken netlist). -/
def brkR {n r nx : Nat} (N : Netlist n r nx) (dev : String) (g : Nat) (B : Box)
    (L : LeafData) : List (Nat × Form) :=
  let N' := N.breakAt dev
  let I' := brkInputs (tubeL0 n nx) (gainInputs N B L) g
  let ar := tubeAr (tubeL0 n nx) (tubeLt N)
  extR N' I' (tubeL0 n nx) (tubeLt N) (N'.mosList.map (devDV ar N' I')) L.regions nx

/-- Form 2: the right-hand side of external parameter `src` on the leaf's tube pass. -/
def srcR {n r nx : Nat} (N : Netlist n r nx) (src : Nat) (B : Box) (L : LeafData) :
    List (Nat × Form) :=
  extR N (gainInputs N B L) (tubeL0 n nx) (tubeLt N) (circuitForms N B L).dev L.regions src

/-- §9.3: the matrix `M` (entries). Form 1: `J` of the broken netlist; form 2: `J`. -/
def gainM {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (B : Box) (L : LeafData) :
    List (Nat × Nat × Form) :=
  match G.kind with
  | .loop dev =>
    match N.brkGate dev with
    | some g => brkJac N dev g.val B L
    | none => []
  | .transfer _ _ => (circuitForms N B L).jac

/-- §9.3: the right-hand side `r` (entries). -/
def gainR {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (B : Box) (L : LeafData) :
    List (Nat × Form) :=
  match G.kind with
  | .loop dev =>
    match N.brkGate dev with
    | some g => brkR N dev g.val B L
    | none => []
  | .transfer src _ => srcR N src B L

/-- `s = −1` for an inverting spec, else `+1`. -/
def gainSign {n : Nat} (G : GainSpec n) : Int := if G.inverting then -1 else 1

/-- `s·σ`: form 1 has `σ = −1`, form 2 `σ = +1`. -/
def gainSg {n : Nat} (G : GainSpec n) : Int :=
  match G.kind with
  | .loop _ => -gainSign G
  | .transfer _ _ => gainSign G

/-- The output node `o`: the gate node for form 1, `out` for form 2. -/
def gainOut {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) : Nat :=
  match G.kind with
  | .loop dev =>
    match N.brkGate dev with
    | some g => g.val
    | none => 0
  | .transfer _ o => o.val

/-! ## §9.4 The bounds -/

/-- `Bg2` (n × n, scale `D²`): §6.4 with `C := Cg`, `J := M`. -/
def gainBg (n Lt : Nat) (g : GainData) (M : List (Nat × Nat × Form)) : List (List Int) :=
  boundBOf n Lt g.C M

/-- The exact integer multiple `z·A` (remainder `|z|·r`). -/
def Form.smul (z : Int) (A : Form) : Form := ⟨z * A.c, mulList z A.a, iabs z * A.r⟩

/-- The terms of `E = M·xg − D·r` (scale `D²`): `xg_k·M_lk` for every `M` entry `(l, k)` and
`(−D)·r_l` for every `r` entry. -/
def eTerms (x : List Int) (M : List (Nat × Nat × Form)) (r : List (Nat × Form)) :
    List (Nat × Form) :=
  M.map (fun e => (e.1, Form.smul (x.getD e.2.1 0) e.2.2)) ++
    r.map (fun e => (e.1, Form.smul (-D) e.2))

/-- `Σ_l C_il·E_l` over the entries (coefficients exact, remainder `|C_il|·r`), added to `z`. -/
def rowSumF (Ci : List Int) (z : Form) : List (Nat × Form) → Form
  | [] => z
  | e :: es =>
    let rest := rowSumF Ci z es
    let c := Ci.getD e.1 0
    ⟨rest.c + c * e.2.c, List.zipWith (· + ·) rest.a (mulList c e.2.a), rest.r + iabs c * e.2.r⟩

/-- `|c'| + Σ_s |a'[s]| + r'`. -/
def rgEntry (acc : Form) : Int := iabs acc.c + sumAbs acc.a + acc.r

/-- `Rg3` (n entries, scale `D³`): `|Cg·(M·xg − D·r)|` bounded entrywise (spec §9.4). -/
def gainRg (n Lt : Nat) (g : GainData) (M : List (Nat × Nat × Form)) (r : List (Nat × Form)) :
    List Int :=
  (List.range n).map fun i => rgEntry (rowSumF (g.C.getD i []) (Form.const 0 Lt) (eTerms g.x M r))

/-! ## §9.5 The comparisons -/

/-- Contraction at row `i`: `bwg3_i·qd ≤ qn·wg_i·D²` (`q = 9/10`). -/
def gainContractionAt (Bg2 : List (List Int)) (w : List Int) (i : Nat) : Bool :=
  decide (bw3 (Bg2.getD i []) w * qDen ≤ qNum * w.getD i 0 * (D * D))

/-- Enclosure at row `i`: `bwg3_i + Rg3_i ≤ wg_i·D²`. -/
def gainEnclosureAt (Bg2 : List (List Int)) (Rg w : List Int) (i : Nat) : Bool :=
  decide (bw3 (Bg2.getD i []) w + Rg.getD i 0 ≤ w.getD i 0 * (D * D))

/-- Both comparisons at every row. -/
def gainRowsOk (n : Nat) (Bg2 : List (List Int)) (Rg w : List Int) : Bool :=
  (List.range n).all (fun i => gainContractionAt Bg2 w i && gainEnclosureAt Bg2 Rg w i)

/-- The gain bound `gb = s·σ·xg_o − wg_o` (scale `D`). -/
def gainBound (sg : Int) (x w : List Int) (o : Nat) : Int := sg * x.getD o 0 - w.getD o 0

/-- `gb·md ≥ mn·D`. -/
def gainMinOk {n : Nat} (G : GainSpec n) (gb : Int) : Bool :=
  decide (G.min.num * D ≤ gb * G.min.den)

/-! ## The gain stage, the leaf, the cover -/

/-- The gain stage of a leaf (spec §9.3–§9.6) for the DC leaf data `L` (which the DC check
accepts) and the gain data `g`: structure, then the comparisons on `Bg2` and `Rg3` of the
system `(gainM, gainR)`, then the gain bound against `min`. -/
def checkGainLeaf {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (B : Box) (L : LeafData)
    (g : GainData) : Bool :=
  let M := gainM N G B L
  let Bg2 := gainBg n (tubeLt N) g M
  let Rg := gainRg n (tubeLt N) g M (gainR N G B L)
  gainStructureOk N G B g && gainRowsOk n Bg2 Rg g.w &&
    gainMinOk G (gainBound (gainSg G) g.x g.w (gainOut N G))

/-- The leaf check with gain: the DC leaf check (spec §4.3, §6) and the gain stage. -/
def checkGLeaf {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (Sp : Spec n)
    (G : GainSpec n) (g : GainData) : Bool :=
  checkLeaf N B L Sp && checkGainLeaf N G B L g

/-- Check a gain tree over box `B` with at most `k` more splits allowed on the path (the split
rules of `checkTree`). -/
def checkGTree {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n) :
    Nat → GTree → Box → Bool
  | _, .leaf d g, B => checkGLeaf N B d Sp G g
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkGTree N Sp G k lo (lowerBox B dim cut) &&
      checkGTree N Sp G k hi (upperBox B dim cut)

/-- The cover check with gain (spec §7, §9.8): the ranges are well formed, and the tree, from
the root box of the ranges, passes `checkGTree` with the split limit of spec §8. -/
def checkCoverGain {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (t : GTree) : Bool :=
  specSignsOk N Sp && decide (0 < G.min.num) && N.plainVals && rangesOk R && checkGTree N Sp G Parse.maxSplits t (rootBox R)

/-- Parse a gain certificate text (spec §8.4) and check it; a text that does not parse fails. -/
def checkGCert {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (s : String) : Bool :=
  match parseGCert s with
  | some t => checkCoverGain N R Sp G t
  | none => false

end NetCheck
