import Mathlib
import NetCheck.Cover
import AnalogLean.Net.Sound.Theta

/-!
# Soundness of the cover check (spec §7)

From `checkCover N R Sp t = true`:
* the root box `rootBox R` has `7 + nx` coordinates and contains every parameter point in the
  ranges (`rootBox_mem`: `from_ratio_dn` of each lower end rounds down, `from_ratio_up` of each
  upper end rounds up);
* every leaf of `t`, on the integer box the tree assigns to it (`Net.Tree.AllLeaves`, children
  `IBox.lower` / `IBox.upper`), passes `checkLeaf` (`checkTree_allLeaves`): the checker's list
  boxes (`lowerBox`, `upperBox`) are the integer boxes of `Net.Tree.cover` through `ibox`.

`checkCover_sound_of` is the final theorem relative to the leaf contract
`checkLeaf N B L Sp = true → LeafSem N Sp (ibox (7 + nx) B).toBox (leafCert N B L)`.
-/

namespace NetSound

open NetCheck Net

variable {n r nx : ℕ}

/-! ## Boxes as lists and as integer boxes -/

/-- The checker box (list of `(lo, hi)` pairs) of an integer box. -/
def boxOf {m : ℕ} (IB : IBox m) : NetCheck.Box := List.ofFn fun j => (IB.lo j, IB.hi j)

theorem boxOf_length {m : ℕ} (IB : IBox m) : (boxOf IB).length = m := by simp [boxOf]

theorem ibox_boxOf {m : ℕ} (IB : IBox m) : ibox m (boxOf IB) = IB := by
  cases IB with
  | mk lo hi =>
    simp only [ibox, boxOf, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    congr 1 <;> funext j <;> simp [j.isLt]

theorem boxOf_ibox {m : ℕ} {B : NetCheck.Box} (h : B.length = m) : boxOf (ibox m B) = B := by
  subst h
  apply List.ext_getElem (by simp [boxOf])
  intro j h1 h2
  simp [boxOf, ibox, List.getD_eq_getElem?_getD]

theorem lowerBox_length (B : NetCheck.Box) (dim : ℕ) (cut : ℤ) :
    (lowerBox B dim cut).length = B.length := by simp [lowerBox]

theorem upperBox_length (B : NetCheck.Box) (dim : ℕ) (cut : ℤ) :
    (upperBox B dim cut).length = B.length := by simp [upperBox]

/-- The checker's lower child is `IBox.lower` of the integer box. -/
theorem ibox_lowerBox {m : ℕ} (B : NetCheck.Box) (dim : ℕ) (cut : ℤ) (hd : dim < B.length) :
    ibox m (lowerBox B dim cut) = (ibox m B).lower dim cut := by
  simp only [ibox, lowerBox, IBox.lower, IBox.mk.injEq]
  constructor <;> funext j <;> rcases eq_or_ne j.val dim with hj | hj
  · simp [List.getD_eq_getElem?_getD, hj, hd]
  · simp [List.getD_eq_getElem?_getD, Ne.symm hj]
  · simp [List.getD_eq_getElem?_getD, hj, hd]
  · simp [List.getD_eq_getElem?_getD, hj, Ne.symm hj]

/-- The checker's upper child is `IBox.upper` of the integer box. -/
theorem ibox_upperBox {m : ℕ} (B : NetCheck.Box) (dim : ℕ) (cut : ℤ) (hd : dim < B.length) :
    ibox m (upperBox B dim cut) = (ibox m B).upper dim cut := by
  simp only [ibox, upperBox, IBox.upper, IBox.mk.injEq]
  constructor <;> funext j <;> rcases eq_or_ne j.val dim with hj | hj
  · simp [List.getD_eq_getElem?_getD, hj, hd]
  · simp [List.getD_eq_getElem?_getD, hj, Ne.symm hj]
  · simp [List.getD_eq_getElem?_getD, hj, hd]
  · simp [List.getD_eq_getElem?_getD, Ne.symm hj]

theorem splitOk_dim {B : NetCheck.Box} {dim : ℕ} {cut : ℤ} (h : splitOk B dim cut = true) :
    dim < B.length := by
  unfold splitOk at h
  rcases hB : B[dim]? with _ | p
  · rw [hB] at h; exact absurd h (by simp)
  · exact (List.getElem?_eq_some_iff.mp hB).1

/-! ## The tree -/

/-- Every leaf reached by a passing `checkTree` passes `checkLeaf` on its box, in the form of
`Net.Tree.AllLeaves` over the integer boxes (`ibox`). -/
theorem checkTree_allLeaves (N : Netlist n r nx) (Sp : Spec n) :
    ∀ (k : ℕ) (t : Tree) (B : NetCheck.Box), checkTree N Sp k t B = true →
      B.length = 7 + nx →
      Tree.AllLeaves (fun IB d => checkLeaf N (boxOf IB) d Sp = true) t (ibox (7 + nx) B)
  | _, .leaf d, B, h, hl => by
    simp only [Tree.AllLeaves, boxOf_ibox hl]
    simpa [checkTree] using h
  | 0, .split _ _ _ _, _, h, _ => by simp [checkTree] at h
  | k + 1, .split dim cut lo hi, B, h, hl => by
    simp only [checkTree, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    refine ⟨hl ▸ hd, ?_, ?_⟩
    · rw [← ibox_lowerBox B dim cut hd]
      exact checkTree_allLeaves N Sp k lo _ hlo (by rw [lowerBox_length, hl])
    · rw [← ibox_upperBox B dim cut hd]
      exact checkTree_allLeaves N Sp k hi _ hhi (by rw [upperBox_length, hl])

/-! ## Sharding: the cover check from per-subtree checks -/

/-- A split passes iff the split is valid and both children pass on their boxes. -/
theorem checkTree_split_iff (N : Netlist n r nx) (Sp : Spec n) (k dim : ℕ) (cut : ℤ)
    (lo hi : Tree) (B : NetCheck.Box) :
    checkTree N Sp (k + 1) (.split dim cut lo hi) B = true ↔
      splitOk B dim cut = true ∧ checkTree N Sp k lo (lowerBox B dim cut) = true ∧
        checkTree N Sp k hi (upperBox B dim cut) = true := by
  simp only [checkTree, Bool.and_eq_true, and_assoc]

/-- A split from the checks of its two subtrees. -/
theorem checkTree_split_of (N : Netlist n r nx) (Sp : Spec n) {k dim : ℕ} {cut : ℤ}
    {lo hi : Tree} {B : NetCheck.Box} (hs : splitOk B dim cut = true)
    (hlo : checkTree N Sp k lo (lowerBox B dim cut) = true)
    (hhi : checkTree N Sp k hi (upperBox B dim cut) = true) :
    checkTree N Sp (k + 1) (.split dim cut lo hi) B = true :=
  (checkTree_split_iff N Sp k dim cut lo hi B).mpr ⟨hs, hlo, hhi⟩

/-- The cover check from the ranges check and the tree check on the root box. -/
theorem checkCover_of (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (t : Tree)
    (hSg : specSignsOk N Sp = true) (hP : N.plainVals = true) (hR : rangesOk R = true)
    (ht : checkTree N Sp Parse.maxSplits t (rootBox R) = true) :
    checkCover N R Sp t = true := by
  simp only [checkCover, Bool.and_eq_true]; exact ⟨⟨⟨hSg, hP⟩, hR⟩, ht⟩

/-! ## The root box -/

theorem rangesOk_length {R : Ranges nx} (h : rangesOk R = true) :
    R.params.length = 7 + nx := by
  simp only [rangesOk, Bool.and_eq_true, beq_iff_eq] at h
  simp [Ranges.params, h.1]; omega

theorem rootBox_length {R : Ranges nx} (h : rangesOk R = true) :
    (rootBox R).length = 7 + nx := by
  simp [rootBox, rangesOk_length h]

theorem rootBox_getD (R : Ranges nx) (j : Fin (7 + nx)) (h : rangesOk R = true) :
    (rootBox R).getD j.val (0, 0) =
      (fromRatioDn (R.param j).lo.num (R.param j).lo.den,
        fromRatioUp (R.param j).hi.num (R.param j).hi.den) := by
  have hj : j.val < R.params.length := by rw [rangesOk_length h]; exact j.isLt
  simp [rootBox, Ranges.param, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem rat_cast_eq (q : ℚ) : ((q : ℚ) : ℝ) = (q.num : ℝ) / (q.den : ℤ) := by
  rw [Rat.cast_def]; push_cast; rfl

/-- The root box contains every parameter point in the ranges. -/
theorem rootBox_mem {R : Ranges nx} (h : rangesOk R = true) (p : Params nx) (hp : p.In R) :
    (ibox (7 + nx) (rootBox R)).toBox.Mem p.toVec := by
  intro j
  obtain ⟨h1, h2⟩ := hp.toVec j
  have hden : ∀ q : ℚ, (0 : ℤ) < (q.den : ℤ) := fun q => by exact_mod_cast q.den_pos
  simp only [IBox.toBox, ibox, rootBox_getD R j h]
  rw [rat_cast_eq] at h1 h2
  exact ⟨(fromRatioDn_le _ (hden _)).trans h1, h2.trans (le_fromRatioUp _ (hden _))⟩

/-! ## The cover theorem relative to the leaf contract -/

/-- The final theorem, given that every passing leaf meets the leaf contract `LeafSem` on its
integer box with the certificate `leafCert`. -/
theorem checkCover_sound_of {N : Netlist n r nx} {R : Ranges nx} {Sp : Spec n} {t : Tree}
    (hleaf : ∀ (B : NetCheck.Box) (L : LeafData), checkLeaf N B L Sp = true →
      LeafSem N Sp (ibox (7 + nx) B).toBox (leafCert N B L))
    (h : checkCover N R Sp t = true) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      ∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v := by
  simp only [checkCover, Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, -⟩, hR⟩, ht⟩ := h
  refine dc_solution_isolated_of_check N R Sp
    (fun N' IB d Sp' => checkLeaf N' (boxOf IB) d Sp') (fun IB d => leafCert N (boxOf IB) d)
    (fun IB d hc => ?_) (ibox (7 + nx) (rootBox R)) (rootBox_mem hR) t
    (checkTree_allLeaves N Sp _ t _ ht (rootBox_length hR))
  have := hleaf _ _ hc
  rwa [ibox_boxOf] at this

end NetSound
