import NetCheck.Dev.FitGain
import NetCheck.Dev.Stab
import NetCheck.Join

/-!
# Joining per-leaf facts into the fitted gain and the stability cover checks (kernel sign-off)

As `NetCheck/JoinDev.lean`, for two more checks:

* the gain check over a fit table (spec §18 with §9): `Fit.checkGTree fits`,
  `Fit.checkCoverGain fits`;
* the stability check (spec §19): `Dev.checkYTree C`, `Dev.checkCoverStab C`. A stability leaf
  is also assembled from its DC leaf check and its `Y` stage (`stabLeaf_of_parts`), so that
  `gen.net.signoff` proves each half as its own `decide +kernel` fact.

A leaf node from its leaf check, a split node from `splitOk` and its two children, and the cover
check from its own conjuncts and the tree on its root box. Core only. Not imported by
`NetCheck.lean` (like `Join.lean`); `NetCheckTests.lean` imports it, so acceptance builds it.
-/

namespace NetCheck.JoinFitStab

variable {n r nx : Nat} {N : Netlist n r nx} {Sp : Spec n} {R : Ranges nx}
  {k dim : Nat} {cut : Int} {B : Box} {d : LeafData}

/-! ## Gain over a fit table (`Fit.checkGTree`, `Fit.checkCoverGain`) -/

section
variable {fits : FitTable} {G : GainSpec n} {g : GainData}

theorem fgtree_leaf (h : Dev.Fit.checkGLeaf fits N B d Sp G g = true) :
    Dev.Fit.checkGTree fits N Sp G k (.leaf d g) B = true := by
  cases k <;> exact h

theorem fgtree_split {lo hi : GTree} (hs : splitOk B dim cut = true)
    (hlo : Dev.Fit.checkGTree fits N Sp G k lo (lowerBox B dim cut) = true)
    (hhi : Dev.Fit.checkGTree fits N Sp G k hi (upperBox B dim cut) = true) :
    Dev.Fit.checkGTree fits N Sp G (k + 1) (.split dim cut lo hi) B = true := by
  simp only [Dev.Fit.checkGTree, hs, hlo, hhi, Bool.and_self]

theorem fgleaf_of_parts (hd : Dev.Fit.checkLeaf fits N B d Sp = true)
    (hg : Dev.Fit.checkGainLeaf fits N G B d g = true) :
    Dev.Fit.checkGLeaf fits N B d Sp G g = true := by
  simp only [Dev.Fit.checkGLeaf, hd, hg, Bool.and_self]

theorem coverFitGain {t : GTree} (hSg : specSignsOk N Sp = true) (hP : N.plainVals = true)
    (hT : N.tagsOk (.named "fit") = true) (hR : rangesOk R = true)
    (hF : Dev.Fit.fitsOk fits = true)
    (hW : N.mosList.all (fun M => (Dev.Fit.win fits M.name).isSome) = true)
    (hL : decide (Sp.rads.length = n) = true) (hGm : decide (0 < G.min.num) = true)
    (ht : Dev.Fit.checkGTree fits N Sp G Parse.maxSplits t (rootBox R) = true) :
    Dev.Fit.checkCoverGain fits N R Sp G t = true := by
  simp only [Dev.Fit.checkCoverGain, hSg, hP, hT, hR, hF, hW, hL, hGm, ht, Bool.and_self]

end

/-! ## Stability (`Dev.checkYTree`, `Dev.checkCoverStab`) -/

section
variable {C : Dev.DevCheck} {sg : Rat} {y : YData}

theorem ytree_leaf (h : Dev.checkStabLeaf C N B d Sp sg y = true) :
    Dev.checkYTree C N Sp sg k (.leaf d y) B = true := by
  cases k <;> exact h

theorem ytree_split {lo hi : YTree} (hs : splitOk B dim cut = true)
    (hlo : Dev.checkYTree C N Sp sg k lo (lowerBox B dim cut) = true)
    (hhi : Dev.checkYTree C N Sp sg k hi (upperBox B dim cut) = true) :
    Dev.checkYTree C N Sp sg (k + 1) (.split dim cut lo hi) B = true := by
  simp only [Dev.checkYTree, hs, hlo, hhi, Bool.and_self]

theorem stabLeaf_of_parts (hd : Dev.checkLeaf C N B d Sp = true)
    (hy : Dev.stabLeafOk C N B d sg y = true) :
    Dev.checkStabLeaf C N B d Sp sg y = true := by
  simp only [Dev.checkStabLeaf, hd, hy, Bool.and_self]

theorem coverStab {t : YTree} (hSg : specSignsOk N Sp = true) (hP : N.plainVals = true)
    (hL : Dev.layoutOk C N = true) (hR : rangesOk R = true) (hn : decide (0 < n) = true)
    (hs : decide (0 ≤ sg) = true) (hcn : decide (0 ≤ N.coxN) = true)
    (hcp : decide (0 ≤ N.coxP) = true)
    (ht : Dev.checkYTree C N Sp sg Parse.maxSplits t (rootBox R) = true) :
    Dev.checkCoverStab C N R Sp sg t = true := by
  simp only [Dev.checkCoverStab, hSg, hP, hL, hR, hn, hs, hcn, hcp, ht, Bool.and_self]

end

end NetCheck.JoinFitStab
