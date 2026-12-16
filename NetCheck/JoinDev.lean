import NetCheck.Dev.DC
import NetCheck.Dev.Forced
import NetCheck.Dev.Freq
import NetCheck.Join

/-!
# Joining per-leaf facts into the generic cover checks (kernel sign-off)

The assembly steps of `NetCheck/Join.lean` for the generic checks over a device record: DC
(`NetCheck.Dev.checkTree C`, `checkCover C`), gain (`checkGTree C`, `checkCoverGain C`), the
forced gain form (`checkFTree C`, `checkCoverForced C`) and the UGF, stage S1 (`checkUTree C`,
`checkCoverUgf C`): a leaf node from its leaf check, a split node from `splitOk` and its two
children, and the cover check from the record's model checks (`layoutOk C`, `gainModelOk C`,
`modelFree C`), the spec checks, the ranges check and the tree on its root box. A UGF leaf is
also assembled from its gain leaf, its slice list and every slice (`uleaf_of_parts`; the slice
lemmas `Join.slicesPass_nil`/`slicesPass_cons` are model-free and reused). `gen.net.signoff`
proves each leaf (and each slice) of a module over a record as its own `decide +kernel` fact and
assembles the cover with these. No staged lemmas (`Join.leaf_of_parts` and its siblings are
level1t's).

Core only. Not imported by `NetCheck.lean` (like `Join.lean`); `NetCheckTests.lean` imports it,
so acceptance builds it.
-/

namespace NetCheck.JoinDev

variable {C : Dev.DevCheck} {n r nx : Nat} {N : Netlist n r nx} {Sp : Spec n} {R : Ranges nx}
  {k dim : Nat} {cut : Int} {B : Box} {d : LeafData}

theorem tree_leaf (h : Dev.checkLeaf C N B d Sp = true) :
    Dev.checkTree C N Sp k (.leaf d) B = true := by
  cases k <;> exact h

theorem tree_split {lo hi : Tree} (hs : splitOk B dim cut = true)
    (hlo : Dev.checkTree C N Sp k lo (lowerBox B dim cut) = true)
    (hhi : Dev.checkTree C N Sp k hi (upperBox B dim cut) = true) :
    Dev.checkTree C N Sp (k + 1) (.split dim cut lo hi) B = true := by
  simp only [Dev.checkTree, hs, hlo, hhi, Bool.and_self]

theorem cover {t : Tree} (hSg : specSignsOk N Sp = true)
    (hP : N.plainVals = true) (hL : Dev.layoutOk C N = true)
    (hR : rangesOk R = true) (ht : Dev.checkTree C N Sp Parse.maxSplits t (rootBox R) = true) :
    Dev.checkCover C N R Sp t = true := by
  simp only [hSg, Dev.checkCover, hP, hL, hR, ht, Bool.and_self]

/-! ## Gain (`Dev.checkGTree`, `Dev.checkCoverGain`) -/

section
variable {G : GainSpec n} {g : GainData}

theorem gtree_leaf (h : Dev.checkGLeaf C N B d Sp G g = true) :
    Dev.checkGTree C N Sp G k (.leaf d g) B = true := by
  cases k <;> exact h

theorem gtree_split {lo hi : GTree} (hs : splitOk B dim cut = true)
    (hlo : Dev.checkGTree C N Sp G k lo (lowerBox B dim cut) = true)
    (hhi : Dev.checkGTree C N Sp G k hi (upperBox B dim cut) = true) :
    Dev.checkGTree C N Sp G (k + 1) (.split dim cut lo hi) B = true := by
  simp only [Dev.checkGTree, hs, hlo, hhi, Bool.and_self]

theorem coverGain {t : GTree} (hSg : specSignsOk N Sp = true) (hGm : decide (0 < G.min.num) = true)
    (hP : N.plainVals = true) (hL : Dev.layoutOk C N = true)
    (hM : Dev.gainModelOk C N G = true) (hR : rangesOk R = true)
    (ht : Dev.checkGTree C N Sp G Parse.maxSplits t (rootBox R) = true) :
    Dev.checkCoverGain C N R Sp G t = true := by
  simp only [hSg, hGm, Dev.checkCoverGain, hP, hL, hM, hR, ht, Bool.and_self]

/-! ## Forced gain form (`Dev.checkFTree`, `Dev.checkCoverForced`) -/

theorem ftree_leaf {S : SolveSpec n} (h : Dev.checkForcedLeaf C N Sp G S B d g = true) :
    Dev.checkFTree C N Sp G S k (.leaf d g) B = true := by
  cases k <;> exact h

theorem ftree_split {S : SolveSpec n} {lo hi : GTree} (hs : splitOk B dim cut = true)
    (hlo : Dev.checkFTree C N Sp G S k lo (lowerBox B dim cut) = true)
    (hhi : Dev.checkFTree C N Sp G S k hi (upperBox B dim cut) = true) :
    Dev.checkFTree C N Sp G S (k + 1) (.split dim cut lo hi) B = true := by
  simp only [Dev.checkFTree, hs, hlo, hhi, Bool.and_self]

theorem coverForced {S : SolveSpec n} {t : GTree} (hSg : specSignsOk N Sp = true) (hGm : decide (0 < G.min.num) = true)
    (hP : N.plainVals = true)
    (hL : Dev.layoutOk C N = true) (hF : Dev.modelFree C N S.free = true)
    (hF' : Dev.modelFree C N S.ref = true) (hR : rangesOk R = true)
    (hS : forcedSpecOk N G S = true)
    (ht : Dev.checkFTree C N Sp G S Parse.maxSplits t (forcedRoot R S) = true) :
    Dev.checkCoverForced C N R Sp G S t = true := by
  simp only [hSg, hGm, Dev.checkCoverForced, hP, hL, hF, hF', hR, hS, ht, Bool.and_self]

/-! ## Unity-gain frequency, stage S1 (`Dev.checkUTree`, `Dev.checkCoverUgf`) -/

theorem utree_leaf {U : UgfSpec} {ws : List Nat} (h : Dev.checkULeaf C N B d Sp G U g ws = true) :
    Dev.checkUTree C N Sp G U k (.leaf d g ws) B = true := by
  cases k <;> exact h

theorem utree_split {U : UgfSpec} {lo hi : UTree} (hs : splitOk B dim cut = true)
    (hlo : Dev.checkUTree C N Sp G U k lo (lowerBox B dim cut) = true)
    (hhi : Dev.checkUTree C N Sp G U k hi (upperBox B dim cut) = true) :
    Dev.checkUTree C N Sp G U (k + 1) (.split dim cut lo hi) B = true := by
  simp only [Dev.checkUTree, hs, hlo, hhi, Bool.and_self]

theorem coverUgf {U : UgfSpec} {t : UTree} (hSg : specSignsOk N Sp = true) (hGm : decide (0 < G.min.num) = true)
    (hP : N.plainVals = true)
    (hL : Dev.layoutOk C N = true) (hM : Dev.gainModelOk C N G = true)
    (hS : ugfStructureOk N G U = true) (hR : rangesOk R = true)
    (ht : Dev.checkUTree C N Sp G U Parse.maxSplits t (rootBox R) = true) :
    Dev.checkCoverUgf C N R Sp G U t = true := by
  simp only [hSg, hGm, Dev.checkCoverUgf, hP, hL, hM, hS, hR, ht, Bool.and_self]

/-- The UGF leaf check from the gain leaf check, the slice list check and every slice
(joined with `Join.slicesPass_cons`). -/
theorem uleaf_of_parts {U : UgfSpec} {ws : List Nat} (hg : Dev.checkGLeaf C N B d Sp G g = true)
    (hs : slicesOk U.f ws = true)
    (hp : slicesPass n (tubeLt N) (gainOut N G) (gainSg G) (Dev.gainM C N G B d)
      (Dev.gainR C N G B d) (capC N) 0 ws = true) :
    Dev.checkULeaf C N B d Sp G U g ws = true := by
  simp only [Dev.checkULeaf, Dev.checkUgfLeaf, hg, hs, hp, Bool.and_self]

end

end NetCheck.JoinDev
