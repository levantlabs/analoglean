import NetCheck.Dev.DiffX
import NetCheck.Dev.GainX
import NetCheck.Join

/-!
# Joining per-leaf facts into the checks with offsets, diodes and windows (kernel sign-off)

As `NetCheck/JoinDev.lean`, for the checks of spec §16/§17 over a device record:

* the DC check with vt0 and gain-factor offsets, ranged resistors and diodes:
  `Dev.checkTreeX C`, `Dev.checkCoverX C Dc`;
* the same with difference windows (spec §16.8): `Dev.checkTreeXW C`, `Dev.checkCoverXW C Dc`; a
  leaf is assembled from its DC leaf check and its window check (`xwleaf_of_parts`);
* the gain check with offsets (spec §16.9): `Dev.checkGTreeX C`, `Dev.checkCoverGainX C`; a leaf
  is assembled from its DC leaf check and its gain stage (`gxleaf_of_parts`).

`gen.net.signoff` proves each part of a leaf as its own `decide +kernel` fact. A leaf node from its
leaf check, a split node from `splitOk` and its two children, and the cover check from its own
conjuncts and the tree on its root box. Core only. Not imported by `NetCheck.lean` (like
`Join.lean`); `NetCheckTests.lean` imports it, so acceptance builds it.
-/

namespace NetCheck.JoinX

variable {n r nx : Nat} {N : Netlist n r nx} {Sp : Spec n} {R : Ranges nx}
  {k dim : Nat} {cut : Int} {B : Box} {d : LeafData} {C : Dev.DevCheck} {Dc : Dev.DioCheck}

/-! ## DC with offsets and diodes (`Dev.checkTreeX`, `Dev.checkCoverX`) -/

theorem xtree_leaf (h : Dev.checkLeafX C N B d Sp = true) :
    Dev.checkTreeX C N Sp k (.leaf d) B = true := by
  cases k <;> exact h

theorem xtree_split {lo hi : Tree} (hs : splitOk B dim cut = true)
    (hlo : Dev.checkTreeX C N Sp k lo (lowerBox B dim cut) = true)
    (hhi : Dev.checkTreeX C N Sp k hi (upperBox B dim cut) = true) :
    Dev.checkTreeX C N Sp (k + 1) (.split dim cut lo hi) B = true := by
  simp only [Dev.checkTreeX, hs, hlo, hhi, Bool.and_self]

theorem coverX {t : Tree} (hSg : specSignsOk N Sp = true) (hV : vtOffOk N = true)
    (hB : betaOffOk N R = true) (hD : N.diodes.all (fun d => Dc.valsOk d.vals) = true)
    (hL : Dev.layoutOk C N = true) (hR : rangesOk R = true)
    (ht : Dev.checkTreeX C N Sp Parse.maxSplits t (rootBox R) = true) :
    Dev.checkCoverX C Dc N R Sp t = true := by
  simp only [Dev.checkCoverX, hSg, hV, hB, hD, hL, hR, ht, Bool.and_self]

/-! ## DC with difference windows (`Dev.checkTreeXW`, `Dev.checkCoverXW`) -/

section
variable {W : List (DiffWin n r)}

theorem xwtree_leaf (h : Dev.checkLeafXW C N B d Sp W = true) :
    Dev.checkTreeXW C N Sp W k (.leaf d) B = true := by
  cases k <;> exact h

theorem xwtree_split {lo hi : Tree} (hs : splitOk B dim cut = true)
    (hlo : Dev.checkTreeXW C N Sp W k lo (lowerBox B dim cut) = true)
    (hhi : Dev.checkTreeXW C N Sp W k hi (upperBox B dim cut) = true) :
    Dev.checkTreeXW C N Sp W (k + 1) (.split dim cut lo hi) B = true := by
  simp only [Dev.checkTreeXW, hs, hlo, hhi, Bool.and_self]

theorem xwleaf_of_parts (hd : Dev.checkLeafX C N B d Sp = true)
    (hw : Dev.diffsOk N B d W = true) :
    Dev.checkLeafXW C N B d Sp W = true := by
  simp only [Dev.checkLeafXW, hd, hw, Bool.and_self]

theorem coverXW {t : Tree} (hW : (!W.isEmpty) = true) (hWo : W.all diffWinOk = true)
    (hSg : specSignsOk N Sp = true) (hV : vtOffOk N = true)
    (hB : betaOffOk N R = true) (hD : N.diodes.all (fun d => Dc.valsOk d.vals) = true)
    (hL : Dev.layoutOk C N = true) (hR : rangesOk R = true)
    (ht : Dev.checkTreeXW C N Sp W Parse.maxSplits t (rootBox R) = true) :
    Dev.checkCoverXW C Dc N R Sp W t = true := by
  simp only [Dev.checkCoverXW, hW, hWo, hSg, hV, hB, hD, hL, hR, ht, Bool.and_self]

end

/-! ## Gain with offsets (`Dev.checkGTreeX`, `Dev.checkCoverGainX`) -/

section
variable {G : GainSpec n} {g : GainData}

theorem gxtree_leaf (h : Dev.checkGLeafX C N B d Sp G g = true) :
    Dev.checkGTreeX C N Sp G k (.leaf d g) B = true := by
  cases k <;> exact h

theorem gxtree_split {lo hi : GTree} (hs : splitOk B dim cut = true)
    (hlo : Dev.checkGTreeX C N Sp G k lo (lowerBox B dim cut) = true)
    (hhi : Dev.checkGTreeX C N Sp G k hi (upperBox B dim cut) = true) :
    Dev.checkGTreeX C N Sp G (k + 1) (.split dim cut lo hi) B = true := by
  simp only [Dev.checkGTreeX, hs, hlo, hhi, Bool.and_self]

theorem gxleaf_of_parts (hd : Dev.checkLeafX C N B d Sp = true)
    (hg : Dev.checkGainLeafX C N G B d g = true) :
    Dev.checkGLeafX C N B d Sp G g = true := by
  simp only [Dev.checkGLeafX, hd, hg, Bool.and_self]

theorem coverGainX {t : GTree} (hSg : specSignsOk N Sp = true)
    (hGm : decide (0 < G.min.num) = true) (hX : N.resx.isEmpty = true)
    (hD : N.diodes.isEmpty = true) (hV : vtOffOk N = true) (hB : betaOffOk N R = true)
    (hL : Dev.layoutOk C N = true) (hM : Dev.gainModelOk C N G = true)
    (hO : Dev.gainOffOk N G = true) (hR : rangesOk R = true)
    (ht : Dev.checkGTreeX C N Sp G Parse.maxSplits t (rootBox R) = true) :
    Dev.checkCoverGainX C N R Sp G t = true := by
  simp only [Dev.checkCoverGainX, hSg, hGm, hX, hD, hV, hB, hL, hM, hO, hR, ht, Bool.and_self]

end

end NetCheck.JoinX
