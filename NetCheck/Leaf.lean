import NetCheck.Circuit

/-!
# Netlist checker: the leaf check (spec §4.3, §6)

`checkLeaf N B L Sp` is the normative leaf check of `docs/net-checker-spec.md` (Python
reference `gen/net/check.py`, `check_leaf` with the default settings and a claim): the
structure checks of §4.3 (all of them; the Lean data are positional lists, so their lengths are
checked too), then §6.3 region guards, §6.6 contraction and self-map, §6.7 specs and §6.8 the
claim. Each check is a named Boolean function; `checkLeaf` is their conjunction, so that a
soundness proof gets every comparison as one conjunct. The verdict equals Python's `ok`; the
failure stage and the `ops` count are not computed.

The constants `q = 9/10` and `η = 1/10` are fixed here (spec §4.3), never read from data.
-/

namespace NetCheck

/-- Contraction factor `q = qNum / qDen` (spec §6.6). -/
def qNum : Int := 9
def qDen : Int := 10
/-- Self-map slack `η = etaNum / etaDen` (spec §6.6). -/
def etaNum : Int := 1
def etaDen : Int := 10

/-! ## §4.3 Structure -/

/-- Item 1: shapes (`m = 7 + nx` box pairs with `lo ≤ hi`, `c0`, `w` of length `n`, `S` with
`n` rows of `m + 1`, `C` with `n` rows of `n`) and one region tag per MOS (item 3; the Lean tag
type has exactly the three values). -/
def shapeOk {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) : Bool :=
  B.length == 7 + nx && B.all (fun p => decide (p.1 ≤ p.2)) &&
    L.c0.length == n && L.w.length == n &&
    L.S.length == n && L.S.all (fun row => row.length == 7 + nx + 1) &&
    L.C.length == n && L.C.all (fun row => row.length == n) &&
    L.regions.length == N.mosList.length

/-- Item 2: every `w_i > 0`. -/
def wPosOk (L : LeafData) : Bool := L.w.all (fun x => decide (0 < x))

/-- Item 4: the box's lower bounds of `n.eta` (parameter 2) and `p.eta` (parameter 5) are
`≥ 0`. -/
def etaOk (B : Box) : Bool :=
  decide (0 ≤ (B.getD 2 (0, 0)).1) && decide (0 ≤ (B.getD 5 (0, 0)).1)

/-- Item 6: the θ certificate of the leaf's temperature interval (spec §5.2). -/
def thetaOk {n r nx : Nat} (N : Netlist n r nx) (B : Box) : Bool :=
  let th := leafTheta N B
  thetaCertOk th.1 th.2 (boxT B).1 (boxT B).2 (t0Fx N)

/-- Pairwise distinct strings. -/
def distinctNames : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && distinctNames xs

/-- A MOS has `l > 0`, `W/L > 0` and its bulk on a fixed node (ground or a rail). The bulk
condition is what the Python netlist loader guarantees (spec §4.1); the checker's `J` has no
bulk column, so it is required here. -/
def mosOk {n r : Nat} (M : Mos n r) : Bool :=
  decide (0 < M.l.num) && decide (0 < M.wl.num) && (M.b.idx == none)

/-- `T0 > 0` and exact at `D` (spec §4.2). -/
def t0Ok {n r nx : Nat} (N : Netlist n r nx) : Bool :=
  decide (0 < t0Fx N) && (t0Fx N * N.T0.den == N.T0.num * D)

/-- Item 7: distinct MOS names, every MOS `mosOk`, `T0` positive and exact, the leaf's lowest
temperature `> 0`; and the netlist tables have the lengths their index types say (rails `r`,
node names `n`), so that no accessor default is ever read. -/
def netOk {n r nx : Nat} (N : Netlist n r nx) (B : Box) : Bool :=
  distinctNames (N.mosList.map (·.name)) && N.mosList.all mosOk && t0Ok N &&
    decide (0 < (boxT B).1) && N.rails.length == r && N.nodeNames.length == n

/-- `lo ≤ hi` of a claimed window, exactly (`a·e ≤ c·b`). -/
def windowWf (I : Interval) : Bool := decide (I.lo.num * I.hi.den ≤ I.hi.num * I.lo.den)

/-- Item 8: the claim names every unknown node (one window and one radius per node), every
window has `lo ≤ hi`, every radius is `≥ 0`. -/
def claimShapeOk {n : Nat} (Sp : Spec n) : Bool :=
  Sp.windows.length == n && Sp.rads.length == n && Sp.windows.all windowWf &&
    Sp.rads.all (fun x => decide (0 ≤ x.num))

/-- Spec signs (spec §7, a precondition of every theorem-stating cover):
`margin ≥ 0`, `dMin > 0`, every isolation radius `> 0` (at radius 0 the isolation clause is
vacuous), and some MOS outside `triodeByDesign` (or no MOS at all). Not part of `structureOk`:
the states checks run `checkLeaf` with `States.minSpec` (radius 0, `dMin = 0`, every MOS
exempt). -/
def specSignsOk {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) : Bool :=
  decide (0 ≤ Sp.margin.num) && decide (0 < Sp.dMin.num) &&
    Sp.rads.all (fun x => decide (0 < x.num)) &&
    (N.mosList.isEmpty || N.mosList.any (fun M => !Sp.triodeByDesign.contains M.name))

/-- All structure checks of spec §4.3 (items 1–4, 6–8; item 5, the settings, does not exist:
the normative variant is fixed). -/
def structureOk {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (Sp : Spec n) :
    Bool :=
  shapeOk N B L && wPosOk L && etaOk B && thetaOk N B && netOk N B && claimShapeOk Sp

/-! ## §6.3 Region guards -/

/-- Lower bounds of the guards of one MOS with tube-pass `(d, vds)`: `sat` `d`, `vds − d`;
`triode` `d`, `d − vds`, `vds`; `cutoff` `−d`, `vds`. Each must be `> 0`. -/
def guardLos (tag : Region) (dv : Form × Form) : List Int :=
  match tag with
  | .sat => [dv.1.lo, (dv.2.sub dv.1).lo]
  | .triode => [dv.1.lo, (dv.1.sub dv.2).lo, dv.2.lo]
  | .cutoff => [dv.1.neg.lo, dv.2.lo]

/-- The guard lower bounds of all MOS in netlist order. Lists of different lengths (never
built by the checker: one tag and one `(d, vds)` per MOS) give the failing bound `0`. -/
def regionGuards : List Region → List (Form × Form) → List Int
  | t :: ts, dv :: dvs => guardLos t dv ++ regionGuards ts dvs
  | [], [] => []
  | _, _ => [0]

/-- §6.3: every guard lower bound is `> 0`. -/
def guardsOk (L : LeafData) (T : TubeOut) : Bool :=
  (regionGuards L.regions T.dev).all (fun x => decide (0 < x))

/-! ## §6.4 The bound B (scale D²) -/

/-- `Σ` over the `J` entries in column `k` of `C_il·J_lk` (centre and coefficients) and
`|C_il|·r` (remainder), added to `z`: the column-`k` part of row `i` of `C·J`, scale `D²`. -/
def colSum (Ci : List Int) (k : Nat) (z : Form) : List (Nat × Nat × Form) → Form
  | [] => z
  | e :: es =>
    let rest := colSum Ci k z es
    if e.2.1 = k then
      let c := Ci.getD e.1 0
      ⟨rest.c + c * e.2.2.c, List.zipWith (· + ·) rest.a (mulList c e.2.2.a),
       rest.r + iabs c * e.2.2.r⟩
    else rest

/-- `B2[i][k] = |δ_ik·D² − Σc| + Σ_s |Σa[s]| + Σr` from the column sum. -/
def bEntry (i k : Nat) (acc : Form) : Int :=
  iabs ((if i = k then D * D else 0) - acc.c) + sumAbs acc.a + acc.r

/-- Full length of the tube pass. -/
def tubeLt {n r nx : Nat} (N : Netlist n r nx) : Nat := tubeL0 n nx + 3 * N.mosList.length

/-- §6.4: `B2` (n × n, scale `D²`) from the `J` entries and `C`. -/
def boundBOf (n Lt : Nat) (C : List (List Int)) (jac : List (Nat × Nat × Form)) :
    List (List Int) :=
  (List.range n).map fun i =>
    (List.range n).map fun k => bEntry i k (colSum (C.getD i []) k (Form.const 0 Lt) jac)

/-- §6.4 stage function: `B2` of a leaf. -/
def boundB {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) : List (List Int) :=
  boundBOf n (tubeLt N) L.C (circuitForms N B L).jac

/-! ## §6.5 Residual along the centre (scale D²) -/

/-- `Σ_l C_il·F_l` over the `F` entries (coefficients exact, remainder `|C_il|·r`), added to
`z`. -/
def rowSumQ (Ci : List Int) (z : QForm) : List (Nat × QForm) → QForm
  | [] => z
  | e :: es =>
    let rest := rowSumQ Ci z es
    let c := Ci.getD e.1 0
    ⟨rest.c + c * e.2.c, List.zipWith (· + ·) rest.a (mulList c e.2.a),
     List.zipWith (· + ·) rest.b (mulList c e.2.b), rest.r + iabs c * e.2.r⟩

/-- `ρ2 = max(|c + P+|, |c + P−|) + Σ|a| + Σ_{s<t} |g[(s,t)]| + R` (spec §6.5, quadratic). -/
def rhoOf (K : Nat) (acc : QForm) : Int :=
  let dg := splitDiag K acc.b
  max (iabs (acc.c + sumPos dg.1)) (iabs (acc.c + sumNeg dg.1)) + sumAbs acc.a +
    sumAbs dg.2 + acc.r

/-- §6.5: `ρ2` (n entries, scale `D²`) from the `F` entries and `C`. -/
def residualRhoOf (n K Lt : Nat) (C : List (List Int)) (F : List (Nat × QForm)) : List Int :=
  (List.range n).map fun i =>
    rhoOf K (rowSumQ (C.getD i []) ⟨0, List.replicate Lt 0, List.replicate (nbOf K) 0, 0⟩ F)

/-- §6.5 stage function: `ρ2` of a leaf. -/
def residualRho {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) : List Int :=
  residualRhoOf n (resK nx) (resK nx + N.mosList.length) L.C (residualForms N B L)

/-! ## §6.6 Contraction and self-map -/

/-- `bw3_i = Σ_k B2[i][k]·w_k` (scale `D³`). -/
def bw3 (row w : List Int) : Int := (List.zipWith (· * ·) row w).foldr (· + ·) 0

/-- Contraction at node `i`: `bw3_i·qd ≤ qn·w_i·D²`. -/
def contractionAt (B2 : List (List Int)) (w : List Int) (i : Nat) : Bool :=
  decide (bw3 (B2.getD i []) w * qDen ≤ qNum * w.getD i 0 * (D * D))

/-- Self-map at node `i`: `(ρ2_i·D + bw3_i)·ed ≤ (ed − en)·w_i·D²`. -/
def selfMapAt (B2 : List (List Int)) (rho w : List Int) (i : Nat) : Bool :=
  decide ((rho.getD i 0 * D + bw3 (B2.getD i []) w) * etaDen ≤
    (etaDen - etaNum) * w.getD i 0 * (D * D))

/-- §6.6 at every node. -/
def contractionOk (n : Nat) (B2 : List (List Int)) (w : List Int) : Bool :=
  (List.range n).all (contractionAt B2 w)

/-- §6.6 at every node. -/
def selfMapOk (n : Nat) (B2 : List (List Int)) (rho w : List Int) : Bool :=
  (List.range n).all (selfMapAt B2 rho w)

/-! ## §6.7 Specs -/

/-- The specs of one MOS with tube-pass `(d, vds)`: exempt if triode by design, else
`lo(d) ≥ dmin_fx` and `lo(vds − d) ≥ margin_fx`. -/
def specAt {n r : Nat} (exempt : List String) (dmin margin : Int) (M : Mos n r)
    (dv : Form × Form) : Bool :=
  exempt.contains M.name || (decide (dmin ≤ dv.1.lo) && decide (margin ≤ (dv.2.sub dv.1).lo))

/-- The specs of the MOS devices in netlist order (lists of different lengths, never built by
the checker, fail). -/
def specsAll {n r : Nat} (exempt : List String) (dmin margin : Int) :
    List (Mos n r) → List (Form × Form) → Bool
  | M :: ms, dv :: dvs => specAt exempt dmin margin M dv && specsAll exempt dmin margin ms dvs
  | [], [] => true
  | _, _ => false

/-- §6.7, with `dmin_fx = from_ratio_up(d_min)`, `margin_fx = from_ratio_up(margin)`. -/
def specsOk {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (T : TubeOut) : Bool :=
  specsAll Sp.triodeByDesign (fromRatioUp Sp.dMin.num Sp.dMin.den)
    (fromRatioUp Sp.margin.num Sp.margin.den) N.mosList T.dev

/-! ## §6.8 Claim -/

/-- Lower and upper bound of every tube-pass node form (the per-node windows, spec §6.9). -/
def nodeBoundsOf (X : List Form) : List (Int × Int) := X.map (fun x => (x.lo, x.hi))

/-- §6.8 stage function: the per-node tube bounds of a leaf. -/
def nodeBounds {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) : List (Int × Int) :=
  nodeBoundsOf (circuitForms N B L).X

/-- Window of node `i`: `lo.num·D ≤ L_i·lo.den` and `H_i·hi.den ≤ hi.num·D` (exact). -/
def windowAt (I : Interval) (x : Form) : Bool :=
  decide (I.lo.num * D ≤ x.lo * I.lo.den) && decide (x.hi * I.hi.den ≤ I.hi.num * D)

/-- Radius of node `i`: `rad.num·D·ed ≤ w_i·en·rad.den` (`rad ≤ η·w_i/D` exactly). -/
def radiusAt (rad : Rat) (w : Int) : Bool :=
  decide (rad.num * D * etaDen ≤ w * etaNum * rad.den)

/-- §6.8 at every node, window and radius. -/
def claimOk {n : Nat} (Sp : Spec n) (X : List Form) (w : List Int) : Bool :=
  (List.range n).all fun i =>
    windowAt (Sp.windows.getD i ⟨0, 0⟩) (X.getD i (Form.const 0 0)) &&
      radiusAt (Sp.rads.getD i 0) (w.getD i 0)

/-! ## The leaf check -/

/-- The stages after the structure checks (spec §6.2–§6.8), each a conjunct. -/
def leafStagesOk {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (Sp : Spec n) :
    Bool :=
  let T := circuitForms N B L
  let B2 := boundBOf n (tubeLt N) L.C T.jac
  let rho := residualRho N B L
  guardsOk L T && contractionOk n B2 L.w && selfMapOk n B2 rho L.w && specsOk N Sp T &&
    claimOk Sp T.X L.w

/-- The leaf check (spec §4.3, §6): structure, then region guards, contraction, self-map,
specs and the claim, for the leaf box `B` (from the cover) and the leaf data `L`. -/
def checkLeaf {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (Sp : Spec n) :
    Bool :=
  structureOk N B L Sp && leafStagesOk N B L Sp

end NetCheck
