import NetCheck.Gain

/-!
# Netlist checker: the output-forced solve (spec §12, gain form 3)

`checkForcedLeaf N Sp G S B L g` is the leaf check of `docs/net-checker-spec.md` §12 (Python
reference `gen/net/forced.py` with the hooks in `gen/net/check.py`): the DC check of §6 on the
forced problem (node `o = S.node` held at the box coordinate `7 + S.free`, the value `u` of
source `S.free` an unknown at index `o`), the offset `|u − u_ref| ≤ Y`, and the §9 form-2 gain
stage at the forced operating point. `checkCoverForced` is the cover over a `GTree` from the
root box of §12.3, `checkFCert` the same on the certificate text (`parseFCert`, format `NC3`).
Verdicts only.

One small function per spec subsection:

* §12.2 structure: `rangesOk` (in `checkCoverForced`) and `forcedSpecOk` (with the DC
  structure `structureOk` and the gain data shape `gainShapeOk`, `gainWPosOk`);
* §12.3 root box: `forcedRoot`;
* §12.4 inputs: `swapInputs` on the inputs of either pass, built exactly as the DC passes build
  them (`gainInputs`, `resBaseInputs`): `X_o := P_{7+k}` (the box form of `Vo`) and
  `P_{7+k} := X_o` (the form of `u`; a V free source's rail reads it through `srcForm`);
* §12.5 the Jacobian: `swapJ` (`J` without column `o`, then `(i, o, neg r_i)` for the entries
  `r` of `extR` (Gain.lean), i.e. `∂F/∂u`), bounded by the §6.4 function `boundBOf`;
* §12.6 the leaf: the residual pass `resPassOf` on the swapped inputs (`residualRhoOf`),
  `contractionOk`, `selfMapOk`, `guardsOk`, `specsOk`, `claimOk` of the DC check, and
  `offsetOk`;
* §12.7 gain: `gainBg`, `gainRg`, `gainRowsOk`, `gainMinOk` of §9 on the unswapped `J` and
  `r = extR` of the same (forced) tube pass.
-/

namespace NetCheck

/-! ## §12.2 Structure -/

/-- `lo ≤ hi` exactly. -/
def ratLe (a b : Rat) : Bool := decide (a.num * b.den ≤ b.num * a.den)

/-- §12.2 items 2–7 (item 1, `rangesOk` of the original ranges, is checked once by
`checkCoverForced`): `lo ≤ hi` exactly; `0 ≤ offsetMax`; `free ≠ ref`; both are external
parameters (`< nx`; the Lean form of "ranged V or I sources"), neither a ranged `λ0`
(`lamExt`); `node : Fin n` is an unknown node by its type; the gain spec is the transfer gain
from `free` to `node`. `free` not a ranged `λ0` is what the soundness proof uses (the source
column `extR` has no device terms); `ref` not a ranged `λ0` is a sanity rule, not needed for
soundness. The front-end rules F1,
F2 of §12.2 (same kind; one element on a V free source's node) are not checker verdicts. -/
def forcedSpecOk {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (S : SolveSpec n) :
    Bool :=
  ratLe S.lo S.hi && decide (0 ≤ S.offsetMax.num) && decide (0 < S.offsetMax.den) &&
    S.free != S.ref && decide (S.free < nx) && decide (S.ref < nx) &&
    G.kind == .transfer S.free S.node && !lamExt N S.free && !lamExt N S.ref

/-! ## §12.3 Root box -/

/-- The root box: §4.2's from the ranges, with coordinate `7 + free` the swing `[lo, hi]`
(rounded outward). -/
def forcedRoot {nx n : Nat} (R : Ranges nx) (S : SolveSpec n) : Box :=
  (rootBox R).set (7 + S.free) (fromRatioDn S.lo.num S.lo.den, fromRatioUp S.hi.num S.hi.den)

/-! ## §12.4 Inputs -/

/-- The forced problem's inputs: node `o` gets the form of parameter `7 + k` (`Vo`), parameter
`7 + k` gets node `o`'s form (`u`). `z` is the pass's zero (the default of `getD`). -/
def swapInputs {α : Type} (z : α) (k o : Nat) (I : Inputs α) : Inputs α :=
  { I with P := I.P.set (7 + k) (I.X.getD o z), X := I.X.set o (I.P.getD (7 + k) z) }

/-- The residual pass's inputs (spec §6.5), as `residualForms` builds them. -/
def resBaseInputs {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) : Inputs QForm :=
  mkInputs (resAr (resK nx) (resK nx + N.mosList.length)) N (resK nx) (7 + nx) (leafSyms N B) L
    (fun _ => [])

/-- The forced tube-pass inputs. -/
def fTubeInputs {n r nx : Nat} (N : Netlist n r nx) (S : SolveSpec n) (B : Box) (L : LeafData) :
    Inputs Form :=
  swapInputs (Form.const 0 (tubeL0 n nx)) S.free S.node.val (gainInputs N B L)

/-- The forced residual-pass inputs. -/
def fResInputs {n r nx : Nat} (N : Netlist n r nx) (S : SolveSpec n) (B : Box) (L : LeafData) :
    Inputs QForm :=
  swapInputs (resAr (resK nx) (resK nx + N.mosList.length)).zero S.free S.node.val
    (resBaseInputs N B L)

/-! ## The passes on the forced inputs -/

/-- Device `(d, vds)` forms of the tube pass on inputs `I`. -/
def devOf {n r nx : Nat} (N : Netlist n r nx) (L0 Lt : Nat) (I : Inputs Form) :
    List (Form × Form) :=
  N.mosList.map (devDV (tubeAr L0 Lt) N I)

/-- The forced tube pass: node forms, device forms, `J` entries (the original `J`, every
column, at the forced inputs). -/
def fTube {n r nx : Nat} (N : Netlist n r nx) (S : SolveSpec n) (B : Box) (L : LeafData) :
    TubeOut :=
  let I := fTubeInputs N S B L
  { X := I.X
    dev := devOf N (tubeL0 n nx) (tubeLt N) I
    jac := jacOf N (tubeL0 n nx) (tubeLt N) I L.regions }

/-- `r = −∂F/∂u` entries of the free source on the forced tube pass (spec §12.5, §12.7). -/
def fR {n r nx : Nat} (N : Netlist n r nx) (S : SolveSpec n) (B : Box) (L : LeafData) :
    List (Nat × Form) :=
  let I := fTubeInputs N S B L
  extR N I (tubeL0 n nx) (tubeLt N) (devOf N (tubeL0 n nx) (tubeLt N) I) L.regions S.free

/-- `J_s`: the `J` entries not in column `o`, then `(i, o, ∂F_i/∂u)` (spec §12.5). -/
def swapJ (o : Nat) (jac : List (Nat × Nat × Form)) (rr : List (Nat × Form)) :
    List (Nat × Nat × Form) :=
  jac.filter (fun e => e.2.1 != o) ++ rr.map (fun e => (e.1, o, Form.neg e.2))

/-- The residual pass (`F` entries) of `N₀` on inputs `I` over `K` product symbols and full
length `Lt` (the generic twin of `residualForms`). -/
def resPassOf {n r nx : Nat} (N₀ : Netlist n r nx) (K Lt : Nat) (I : Inputs QForm)
    (regs : List Region) : List (Nat × QForm) :=
  mosFs (resAr K Lt) N₀ I K 0 N₀.mosList (N₀.mosList.map (devDV (resAr K Lt) N₀ I)) regs ++
    N₀.elems.flatMap (elemF (resAr K Lt) N₀ I)

/-- `ρ2` of the forced problem (spec §6.5 on the inputs of §12.4). -/
def fRho {n r nx : Nat} (N : Netlist n r nx) (S : SolveSpec n) (B : Box) (L : LeafData) :
    List Int :=
  residualRhoOf n (resK nx) (resK nx + N.mosList.length) L.C
    (resPassOf N (resK nx) (resK nx + N.mosList.length) (fResInputs N S B L) L.regions)

/-- `B2` of the forced problem: §6.4 on `J_s`. -/
def fB {n r nx : Nat} (N : Netlist n r nx) (S : SolveSpec n) (B : Box) (L : LeafData) :
    List (List Int) :=
  boundBOf n (tubeLt N) L.C (swapJ S.node.val (fTube N S B L).jac (fR N S B L))

/-! ## §12.6 Offset -/

/-- `Δ = sub(P_free, P_ref)` on the forced tube-pass inputs. -/
def offsetForm {n r nx : Nat} (N : Netlist n r nx) (S : SolveSpec n) (B : Box) (L : LeafData) :
    Form :=
  let I := fTubeInputs N S B L
  let z := Form.const 0 (tubeL0 n nx)
  Form.sub (I.P.getD (7 + S.free) z) (I.P.getD (7 + S.ref) z)

/-- `hi(Δ)·yd ≤ yn·D` and `−lo(Δ)·yd ≤ yn·D`. -/
def offsetOk {n : Nat} (S : SolveSpec n) (dlt : Form) : Bool :=
  decide (dlt.hi * S.offsetMax.den ≤ S.offsetMax.num * D) &&
    decide (-dlt.lo * S.offsetMax.den ≤ S.offsetMax.num * D)

/-! ## The leaf, the cover -/

/-- Structure (spec §4.3 on the leaf's own box, §12.2 items 2–7, §9.6 items 10–11). -/
def forcedStructureOk {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n)
    (S : SolveSpec n) (B : Box) (L : LeafData) (g : GainData) : Bool :=
  structureOk N B L Sp && forcedSpecOk N G S && gainShapeOk n g && gainWPosOk g

/-- The forced leaf check (spec §12), a flat conjunction of the stages: structure, region
guards, contraction and self-map on `B2` of `J_s` and `ρ2` of the swapped residual pass, specs,
offset, claim (§12.6), and the gain stage at the forced point (§12.7: §9 form 2 with `M` the
unswapped `J` and `r = extR` of the forced tube pass). -/
def checkForcedLeaf {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n)
    (S : SolveSpec n) (B : Box) (L : LeafData) (g : GainData) : Bool :=
  let T := fTube N S B L
  let B2 := fB N S B L
  let rho := fRho N S B L
  let Bg2 := gainBg n (tubeLt N) g T.jac
  let Rg := gainRg n (tubeLt N) g T.jac (fR N S B L)
  forcedStructureOk N Sp G S B L g && guardsOk L T && contractionOk n B2 L.w &&
    selfMapOk n B2 rho L.w && specsOk N Sp T && offsetOk S (offsetForm N S B L) &&
    claimOk Sp T.X L.w && gainRowsOk n Bg2 Rg g.w &&
    gainMinOk G (gainBound (gainSg G) g.x g.w S.node.val)

/-- Check a forced tree over box `B` with at most `k` more splits on the path (the split rules
of `checkTree`). -/
def checkFTree {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n)
    (S : SolveSpec n) : Nat → GTree → Box → Bool
  | _, .leaf d g, B => checkForcedLeaf N Sp G S B d g
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkFTree N Sp G S k lo (lowerBox B dim cut) &&
      checkFTree N Sp G S k hi (upperBox B dim cut)

/-- The forced cover check (spec §12): the original ranges are well formed (`rangesOk`, so the
range of `free` is non-empty too), the spec passes §12.2 (`forcedSpecOk`: in particular
`lo ≤ hi`, `offsetMax ≥ 0`, `free ≠ ref`, both external parameters, the gain spec the transfer
gain from `free` to `node`), and the tree, from the root box `forcedRoot`, passes
`checkFTree` with the split limit of spec §8. -/
def checkCoverForced {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (S : SolveSpec n) (t : GTree) : Bool :=
  specSignsOk N Sp && decide (0 < G.min.num) && N.plainVals && rangesOk R && forcedSpecOk N G S && checkFTree N Sp G S Parse.maxSplits t (forcedRoot R S)

/-- Parse a forced certificate text (`NC3`) and check it; a text that does not parse fails. -/
def checkFCert {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (S : SolveSpec n) (s : String) : Bool :=
  match parseFCert s with
  | some t => checkCoverForced N R Sp G S t
  | none => false

end NetCheck
