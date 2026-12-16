import NetCheck.Cover
import NetCheck.Gain
import NetCheck.Forced
import NetCheck.Freq

/-!
# Joining per-leaf facts into a cover check (kernel sign-off)

`python -m gen.net.cli signoff` proves every leaf check of a certificate tree as its own theorem
(by `decide +kernel`, in shard files) and then assembles the cover check from those theorems
without evaluating a leaf again. These lemmas are the assembly steps, one per tree kind
(`checkTree` for DC, `checkGTree` for gain, `checkFTree` for the forced gain form,
`checkUTree` for the unity-gain frequency): a leaf node
from its leaf check, a split node from `splitOk` and its two children, and the cover check from
the ranges check (and, for the forced form, `forcedSpecOk`) and the tree on its root box.

Core only, like the rest of `NetCheck`. Not imported by `NetCheck.lean`, so that adding it does
not rebuild the modules that import `NetCheck`; `NetCheckTests.lean` imports it, so acceptance
builds it.
-/

namespace NetCheck.Join

variable {n r nx : Nat} {N : Netlist n r nx} {Sp : Spec n} {G : GainSpec n} {S : SolveSpec n}
  {R : Ranges nx} {k dim : Nat} {cut : Int} {B : Box} {d : LeafData} {g : GainData}

/-! ## DC (`checkTree`, `checkCover`) -/

theorem tree_leaf (h : checkLeaf N B d Sp = true) : checkTree N Sp k (.leaf d) B = true := by
  cases k <;> exact h

theorem tree_split {lo hi : Tree} (hs : splitOk B dim cut = true)
    (hlo : checkTree N Sp k lo (lowerBox B dim cut) = true)
    (hhi : checkTree N Sp k hi (upperBox B dim cut) = true) :
    checkTree N Sp (k + 1) (.split dim cut lo hi) B = true := by
  simp only [checkTree, hs, hlo, hhi, Bool.and_self]

theorem cover {t : Tree} (hSg : specSignsOk N Sp = true)
    (hP : N.plainVals = true)
    (hR : rangesOk R = true)
    (ht : checkTree N Sp Parse.maxSplits t (rootBox R) = true) :
    checkCover N R Sp t = true := by
  simp only [hSg, hP, checkCover, hR, ht, Bool.and_self]

/-! ## Gain (`checkGTree`, `checkCoverGain`) -/

theorem gtree_leaf (h : checkGLeaf N B d Sp G g = true) :
    checkGTree N Sp G k (.leaf d g) B = true := by
  cases k <;> exact h

theorem gtree_split {lo hi : GTree} (hs : splitOk B dim cut = true)
    (hlo : checkGTree N Sp G k lo (lowerBox B dim cut) = true)
    (hhi : checkGTree N Sp G k hi (upperBox B dim cut) = true) :
    checkGTree N Sp G (k + 1) (.split dim cut lo hi) B = true := by
  simp only [checkGTree, hs, hlo, hhi, Bool.and_self]

theorem coverGain {t : GTree} (hSg : specSignsOk N Sp = true) (hGm : decide (0 < G.min.num) = true)
    (hP : N.plainVals = true)
    (hR : rangesOk R = true)
    (ht : checkGTree N Sp G Parse.maxSplits t (rootBox R) = true) :
    checkCoverGain N R Sp G t = true := by
  simp only [hSg, hGm, hP, checkCoverGain, hR, ht, Bool.and_self]

/-! ## Forced gain form (`checkFTree`, `checkCoverForced`) -/

theorem ftree_leaf (h : checkForcedLeaf N Sp G S B d g = true) :
    checkFTree N Sp G S k (.leaf d g) B = true := by
  cases k <;> exact h

theorem ftree_split {lo hi : GTree} (hs : splitOk B dim cut = true)
    (hlo : checkFTree N Sp G S k lo (lowerBox B dim cut) = true)
    (hhi : checkFTree N Sp G S k hi (upperBox B dim cut) = true) :
    checkFTree N Sp G S (k + 1) (.split dim cut lo hi) B = true := by
  simp only [checkFTree, hs, hlo, hhi, Bool.and_self]

theorem coverForced {t : GTree} (hSg : specSignsOk N Sp = true) (hGm : decide (0 < G.min.num) = true)
    (hP : N.plainVals = true)
    (hR : rangesOk R = true) (hS : forcedSpecOk N G S = true)
    (ht : checkFTree N Sp G S Parse.maxSplits t (forcedRoot R S) = true) :
    checkCoverForced N R Sp G S t = true := by
  simp only [hSg, hGm, hP, checkCoverForced, hR, hS, ht, Bool.and_self]

/-! ## Staged leaves

A leaf check proved from several smaller kernel facts (`signoff --staged`), so that no single
`decide +kernel` evaluates the whole leaf. The small intermediate values (`B2`, `ρ2`, `Bg2`,
`Rg3`: integer matrices and vectors) are given as literals and each is proved equal to its
stage function by its own fact; the large affine forms (the tube pass, the Jacobians) are
recomputed inside the facts that need them. Each lemma restates the leaf check with its
`let`s unfolded (`rfl`, in the same `&&` order as the definition), replaces the intermediate
values by the literals, and closes the remaining Boolean atoms. -/

/-- The DC leaf check from its parts: structure, guards, specs and claim on the tube forms;
`B2` and `ρ2` equal to the given values; contraction and self-map on those values. -/
theorem leaf_of_parts {B2 : List (List Int)} {rho : List Int}
    (h1 : structureOk N B d Sp = true ∧ guardsOk d (circuitForms N B d) = true ∧
      specsOk N Sp (circuitForms N B d) = true ∧ claimOk Sp (circuitForms N B d).X d.w = true)
    (hB : boundBOf n (tubeLt N) d.C (circuitForms N B d).jac = B2)
    (hr : residualRho N B d = rho)
    (h5 : contractionOk n B2 d.w = true ∧ selfMapOk n B2 rho d.w = true) :
    checkLeaf N B d Sp = true := by
  obtain ⟨hs, hg, hsp, hc⟩ := h1
  obtain ⟨hk, hm⟩ := h5
  have e : checkLeaf N B d Sp =
      (structureOk N B d Sp &&
        (guardsOk d (circuitForms N B d) &&
          contractionOk n (boundBOf n (tubeLt N) d.C (circuitForms N B d).jac) d.w &&
          selfMapOk n (boundBOf n (tubeLt N) d.C (circuitForms N B d).jac) (residualRho N B d)
            d.w &&
          specsOk N Sp (circuitForms N B d) && claimOk Sp (circuitForms N B d).X d.w)) := rfl
  rw [e, hB, hr]
  simp only [hs, hg, hsp, hc, hk, hm, Bool.and_self]

/-- The gain leaf check from the DC leaf check, `Bg2` and `Rg3` equal to the given values, and
the gain structure and comparisons on those values. -/
theorem gleaf_of_parts {Bg2 : List (List Int)} {Rg : List Int}
    (hd : checkLeaf N B d Sp = true)
    (h4 : gainBg n (tubeLt N) g (gainM N G B d) = Bg2 ∧
      gainRg n (tubeLt N) g (gainM N G B d) (gainR N G B d) = Rg)
    (h5 : gainStructureOk N G B g = true ∧ gainRowsOk n Bg2 Rg g.w = true ∧
      gainMinOk G (gainBound (gainSg G) g.x g.w (gainOut N G)) = true) :
    checkGLeaf N B d Sp G g = true := by
  obtain ⟨hb, hrg⟩ := h4
  obtain ⟨hs, hrow, hmin⟩ := h5
  have e : checkGLeaf N B d Sp G g =
      (checkLeaf N B d Sp &&
        (gainStructureOk N G B g &&
          gainRowsOk n (gainBg n (tubeLt N) g (gainM N G B d))
            (gainRg n (tubeLt N) g (gainM N G B d) (gainR N G B d)) g.w &&
          gainMinOk G (gainBound (gainSg G) g.x g.w (gainOut N G)))) := rfl
  rw [e, hb, hrg]
  simp only [hd, hs, hrow, hmin, Bool.and_self]

/-- The forced leaf check from its parts: structure, guards, specs, offset and claim on the
forced tube; `B2` (on `J_s`), `ρ2`, `Bg2` and `Rg3` equal to the given values; contraction,
self-map and the gain comparisons on those values. -/
theorem fleaf_of_parts {B2 Bg2 : List (List Int)} {rho Rg : List Int}
    (h1 : forcedStructureOk N Sp G S B d g = true ∧ guardsOk d (fTube N S B d) = true ∧
      specsOk N Sp (fTube N S B d) = true ∧ offsetOk S (offsetForm N S B d) = true ∧
      claimOk Sp (fTube N S B d).X d.w = true)
    (hB : fB N S B d = B2) (hr : fRho N S B d = rho)
    (h4 : gainBg n (tubeLt N) g (fTube N S B d).jac = Bg2 ∧
      gainRg n (tubeLt N) g (fTube N S B d).jac (fR N S B d) = Rg)
    (h5 : contractionOk n B2 d.w = true ∧ selfMapOk n B2 rho d.w = true ∧
      gainRowsOk n Bg2 Rg g.w = true ∧
      gainMinOk G (gainBound (gainSg G) g.x g.w S.node.val) = true) :
    checkForcedLeaf N Sp G S B d g = true := by
  obtain ⟨hs, hg, hsp, hoff, hc⟩ := h1
  obtain ⟨hb, hrg⟩ := h4
  obtain ⟨hk, hm, hrow, hmin⟩ := h5
  have e : checkForcedLeaf N Sp G S B d g =
      (forcedStructureOk N Sp G S B d g && guardsOk d (fTube N S B d) &&
        contractionOk n (fB N S B d) d.w && selfMapOk n (fB N S B d) (fRho N S B d) d.w &&
        specsOk N Sp (fTube N S B d) && offsetOk S (offsetForm N S B d) &&
        claimOk Sp (fTube N S B d).X d.w &&
        gainRowsOk n (gainBg n (tubeLt N) g (fTube N S B d).jac)
          (gainRg n (tubeLt N) g (fTube N S B d).jac (fR N S B d)) g.w &&
        gainMinOk G (gainBound (gainSg G) g.x g.w S.node.val)) := rfl
  rw [e, hB, hr, hb, hrg]
  simp only [hs, hg, hsp, hoff, hc, hk, hm, hrow, hmin, Bool.and_self]

/-! ## Unity-gain frequency (`checkUTree`, `checkCoverUgf`)

The UGF leaf is the gain leaf and its slice list; `signoff` proves every slice
(`sliceOk … wa wb`) as its own kernel fact and joins them with `slicesPass_cons`. -/

theorem utree_leaf {U : UgfSpec} {ws : List Nat} (h : checkULeaf N B d Sp G U g ws = true) :
    checkUTree N Sp G U k (.leaf d g ws) B = true := by
  cases k <;> exact h

theorem utree_split {U : UgfSpec} {lo hi : UTree} (hs : splitOk B dim cut = true)
    (hlo : checkUTree N Sp G U k lo (lowerBox B dim cut) = true)
    (hhi : checkUTree N Sp G U k hi (upperBox B dim cut) = true) :
    checkUTree N Sp G U (k + 1) (.split dim cut lo hi) B = true := by
  simp only [checkUTree, hs, hlo, hhi, Bool.and_self]

theorem coverUgf {U : UgfSpec} {t : UTree} (hSg : specSignsOk N Sp = true) (hGm : decide (0 < G.min.num) = true)
    (hP : N.plainVals = true)
    (hS : ugfStructureOk N G U = true)
    (hR : rangesOk R = true) (ht : checkUTree N Sp G U Parse.maxSplits t (rootBox R) = true) :
    checkCoverUgf N R Sp G U t = true := by
  simp only [hSg, hGm, hP, checkCoverUgf, hS, hR, ht, Bool.and_self]

theorem slicesPass_nil {m Lt o : Nat} {σ : Int} {M : List (Nat × Nat × Form)}
    {rr : List (Nat × Form)} {C : List (List Rat)} {p : Nat} :
    slicesPass m Lt o σ M rr C p [] = true := rfl

theorem slicesPass_cons {m Lt o : Nat} {σ : Int} {M : List (Nat × Nat × Form)}
    {rr : List (Nat × Form)} {C : List (List Rat)} {p w : Nat} {ws : List Nat}
    (h : sliceOk m Lt o σ M rr C p w = true) (t : slicesPass m Lt o σ M rr C w ws = true) :
    slicesPass m Lt o σ M rr C p (w :: ws) = true := by
  simp only [slicesPass, h, t, Bool.and_self]

/-- The UGF leaf check from the gain leaf check, the slice list check and every slice. -/
theorem uleaf_of_parts {U : UgfSpec} {ws : List Nat} (hg : checkGLeaf N B d Sp G g = true)
    (hs : slicesOk U.f ws = true)
    (hp : slicesPass n (tubeLt N) (gainOut N G) (gainSg G) (gainM N G B d) (gainR N G B d)
      (capC N) 0 ws = true) :
    checkULeaf N B d Sp G U g ws = true := by
  simp only [checkULeaf, checkUgfLeaf, hg, hs, hp, Bool.and_self]

end NetCheck.Join
