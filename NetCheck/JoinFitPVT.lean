import NetCheck.Dev.FitPVTGain

/-!
# Join lemmas for the coordinate-fit checkers (core only)

These play the role of `NetCheck/JoinStates.lean` for `Dev.FitPVT.checkTree`/`checkCover` (DC)
and `checkGTree`/`checkCoverGain` (gain), spec §18.8: a sharded module proves each part of the
cover tree (a subtree on the box its path gives) as its own `native_decide` fact in a part file,
rebuilds the tree with `tree_split`/`gtree_split` (one per split node above the parts, `splitOk`
by `native_decide`) and the root with `cover`/`coverGain` from the cover conditions
(`coverConds`/`coverCondsGain`, one `native_decide`), and the final file applies
`NetSound.FitPVT.checkCover_soundC`/`checkCoverGain_soundC`.

Separate from the checker so that adding it changes no existing olean. -/

namespace NetCheck.JoinFitPVT

variable {n r nx : Nat} {fits : FitTableC nx} {N : Netlist n r nx} {R : Ranges nx}
  {Sp : Spec n} {G : GainSpec n} {k dim : Nat} {cut : Int} {B : Box}

/-- The conditions of `Dev.FitPVT.checkCover` before its tree check. -/
def coverConds (fits : FitTableC nx) (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) :
    Bool :=
  specSignsOk N Sp && N.plainVals && N.tagsOk (.named "fitpvt") && rangesOk R &&
    Dev.FitPVT.fitsOkC fits && Dev.FitPVT.ownOk N fits &&
    N.mosList.all (fun M => (Dev.FitPVT.winC fits M.name).isSome) && decide (Sp.rads.length = n)

/-- The conditions of `Dev.FitPVT.checkCoverGain` before its tree check. -/
def coverCondsGain (fits : FitTableC nx) (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) : Bool :=
  specSignsOk N Sp && N.plainVals && N.tagsOk (.named "fitpvt") && rangesOk R &&
    Dev.FitPVT.fitsOkC fits && Dev.FitPVT.ownOk N fits && Dev.FitPVT.gainModelOkC N G &&
    N.mosList.all (fun M => (Dev.FitPVT.winC fits M.name).isSome) && decide (Sp.rads.length = n) &&
    decide (0 < G.min.num)

theorem tree_split {Sp : Spec n} {lo hi : Tree} (hs : splitOk B dim cut = true)
    (hlo : Dev.FitPVT.checkTree fits N Sp k lo (lowerBox B dim cut) = true)
    (hhi : Dev.FitPVT.checkTree fits N Sp k hi (upperBox B dim cut) = true) :
    Dev.FitPVT.checkTree fits N Sp (k + 1) (.split dim cut lo hi) B = true := by
  simp only [Dev.FitPVT.checkTree, hs, hlo, hhi, Bool.and_self]

theorem gtree_split {lo hi : GTree} (hs : splitOk B dim cut = true)
    (hlo : Dev.FitPVT.checkGTree fits N Sp G k lo (lowerBox B dim cut) = true)
    (hhi : Dev.FitPVT.checkGTree fits N Sp G k hi (upperBox B dim cut) = true) :
    Dev.FitPVT.checkGTree fits N Sp G (k + 1) (.split dim cut lo hi) B = true := by
  simp only [Dev.FitPVT.checkGTree, hs, hlo, hhi, Bool.and_self]

theorem cover {t : Tree} (hS : coverConds fits N R Sp = true)
    (ht : Dev.FitPVT.checkTree fits N Sp Parse.maxSplits t (rootBox R) = true) :
    Dev.FitPVT.checkCover fits N R Sp t = true := by
  simp only [coverConds, Bool.and_eq_true] at hS
  simp only [Dev.FitPVT.checkCover, hS, ht, Bool.and_self]

theorem coverGain {t : GTree} (hS : coverCondsGain fits N R Sp G = true)
    (ht : Dev.FitPVT.checkGTree fits N Sp G Parse.maxSplits t (rootBox R) = true) :
    Dev.FitPVT.checkCoverGain fits N R Sp G t = true := by
  simp only [coverCondsGain, Bool.and_eq_true] at hS
  simp only [Dev.FitPVT.checkCoverGain, hS, ht, Bool.and_self]

end NetCheck.JoinFitPVT
