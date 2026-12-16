import AnalogLean.Net.Sound.Leaf
import AnalogLean.Net.Sound.GainRHS
import AnalogLean.Net.ForcedLeaf
import NetCheck.Forced

/-!
# Soundness of the forced checker (spec §12): inputs, swapped `J`, root box, tree

* `InputsOK.swap`: the swapped inputs (`NetCheck.swapInputs`: node `o` gets the form of
  parameter `7 + k`, parameter `7 + k` the form of node `o`) enclose the forced point
  (`forcedP k o p x`, `forcedV k o p x`) wherever the original inputs enclose `(p, x)`. One lemma
  for both passes (any arithmetic `ar`, any enclosure predicate `G`).
* `JOK.swap`: `swapJ` (spec §12.5) encloses the swapped Jacobian `jacSw` when `J` encloses
  the tagged Jacobian and the `extR` entries enclose `−∂F/∂u`.
* `forcedSpecOk_spec`, `forcedRoot_mem`, `checkFTree_allLeaves`: the spec checks, the root box,
  and the tree, as for the DC and gain covers.
-/

namespace NetSound

open NetCheck Net Matrix

variable {n r nx : ℕ}

/-! ## Lists -/

theorem getD_set_self {α : Type} {l : List α} {i : ℕ} (a d : α) (h : i < l.length) :
    (l.set i a).getD i d = a := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self h]

theorem getD_set_ne {α : Type} (l : List α) {i j : ℕ} (a d : α) (h : j ≠ i) :
    (l.set i a).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem sum_map_filter_ite {α : Type} (p : α → Bool) (f : α → ℝ) :
    ∀ l : List α, ((l.filter p).map f).sum = (l.map (fun e => if p e then f e else 0)).sum
  | [] => by simp
  | a :: l => by
    by_cases h : p a <;> simp [h, sum_map_filter_ite p f l]

/-! ## Parameters at the forced point -/

theorem pvec_setExt (p : Params nx) (k : Fin nx) (u : ℝ) (j : ℕ) :
    pvec (p.setExt k u) j = if j = 7 + k.val then u else pvec p j := by
  by_cases h1 : j < 7 + nx
  · by_cases h7 : j < 7
    · have hne : j ≠ 7 + k.val := by omega
      have e : (⟨j, h1⟩ : Fin (7 + nx)) = Fin.castAdd nx ⟨j, h7⟩ := rfl
      simp only [pvec, h1, ↓reduceDIte, hne, ↓reduceIte, e, Params.toVec, Fin.append_left]
      rfl
    · have e : (⟨j, h1⟩ : Fin (7 + nx)) = Fin.natAdd 7 ⟨j - 7, by omega⟩ :=
        Fin.ext (by simp; omega)
      simp only [pvec, h1, ↓reduceDIte, e, Params.toVec, Fin.append_right, Params.setExt]
      by_cases hj : j = 7 + k.val
      · simp only [hj, ↓reduceIte]
        rw [Function.update_apply]; simp
      · have hk : (⟨j - 7, by omega⟩ : Fin nx) ≠ k := fun h => hj (by
          have := congrArg Fin.val h; simp at this; omega)
        simp only [hj, ↓reduceIte]
        rw [Function.update_of_ne hk]
  · have hne : j ≠ 7 + k.val := by omega
    simp [pvec, h1, hne]

/-! ## The swapped inputs -/

/-- **Swapped inputs** (spec §12.4): wherever the inputs `I` enclose `p` and `x`, the swapped
inputs enclose the forced point: parameter `7 + k` is `x o` (the free input `u`) and node `o`
is `p.ext k` (the output voltage `Vo`); everything else is unchanged. -/
theorem InputsOK.swap {α : Type} {ar : Ar α} {G : α → ℝ → Prop} {I : Inputs α}
    {N : Netlist n r nx} {p : Params nx} {x : Fin n → ℝ} (hI : InputsOK ar G I N p x)
    (hP : I.P.length = 7 + nx) (hX : I.X.length = n) (z : α) (k : Fin nx) (o : Fin n) :
    InputsOK ar G (swapInputs z k.val o.val I) N (forcedP k o p x) (forcedV k o p x) where
  P j := by
    simp only [swapInputs]
    by_cases hj : j = 7 + k.val
    · subst hj
      rw [getD_set_self _ _ (by rw [hP]; omega),
        getD_eq_of_lt z ar.zero (by rw [hX]; exact o.isLt)]
      refine G_congr (hI.X o) ?_
      simp [forcedP, pvec_setExt]
    · rw [getD_set_ne _ _ _ hj]
      refine G_congr (hI.P j) ?_
      simp [forcedP, pvec_setExt, hj]
  TH := G_congr hI.TH rfl
  X i := by
    simp only [swapInputs]
    by_cases hi : i = o
    · subst hi
      rw [getD_set_self _ _ (by rw [hX]; exact i.isLt),
        getD_eq_of_lt z ar.zero (by rw [hP]; omega)]
      refine G_congr (hI.P (7 + k.val)) ?_
      simp [forcedV, pvec_ext]
    · rw [getD_set_ne _ _ _ (fun h => hi (Fin.ext h))]
      refine G_congr (hI.X i) ?_
      simp [forcedV, hi]
  Tm := G_congr hI.Tm rfl

/-! ## The swapped Jacobian -/

/-- **`J_s` encloses the swapped Jacobian** (spec §12.5): the `J` entries outside column `o`,
and the negated `extR` entries (which enclose `−b`) in column `o`. -/
theorem JOK.swap {Lt : ℕ} {σ : ℕ → ℝ} {J : List (ℕ × ℕ × NetCheck.Form)}
    {Mv : Matrix (Fin n) (Fin n) ℝ} {R : List (ℕ × NetCheck.Form)} {b : Fin n → ℝ}
    (hJ : JOK Lt σ J Mv) (hR : ROK (n := n) Lt σ R (fun i => -b i)) (o : Fin n) :
    JOK Lt σ (swapJ o.val J R) (fun i k' => if k' = o then b i else Mv i k') := by
  obtain ⟨ent, hmap, hent, hsum⟩ := hJ
  obtain ⟨er, hrmap, hrent, hrsum⟩ := hR
  refine ⟨ent.filter (fun e => e.2.1 != o.val) ++
    er.map (fun e => (e.1, o.val, NetCheck.Form.neg e.2.1, -e.2.2)), ?_, ?_, ?_⟩
  · rw [swapJ, ← hmap, ← hrmap, List.filter_map, List.map_append, List.map_map, List.map_map]
    rfl
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hent e (List.mem_of_mem_filter he)
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      obtain ⟨h1, h2, h3⟩ := hrent e' he'
      exact ⟨h1, o.isLt, Form.neg_encl h2, Form.neg_wf h3⟩
  · intro i k'
    rw [List.map_append, List.sum_append, sum_map_filter_ite, List.map_map]
    by_cases hk : k' = o
    · subst hk
      have h0 : (fun e : ℕ × ℕ × NetCheck.Form × ℝ => if (e.2.1 != k'.val) = true then
          (if e.1 = i.val ∧ e.2.1 = k'.val then e.2.2.2 else 0) else 0) = fun _ => 0 := by
        funext e
        by_cases he : e.2.1 = k'.val <;> simp [he]
      have h1 : ((fun e : ℕ × ℕ × NetCheck.Form × ℝ =>
          if e.1 = i.val ∧ e.2.1 = k'.val then e.2.2.2 else 0) ∘
          fun e : ℕ × NetCheck.Form × ℝ => (e.1, k'.val, NetCheck.Form.neg e.2.1, -e.2.2)) =
          fun e => -(if e.1 = i.val then e.2.2 else 0) := by
        funext e
        by_cases he : e.1 = i.val <;> simp [he]
      rw [h0, h1, list_sum_map_neg, hrsum i]
      simp
    · have h0 : (fun e : ℕ × ℕ × NetCheck.Form × ℝ => if (e.2.1 != o.val) = true then
          (if e.1 = i.val ∧ e.2.1 = k'.val then e.2.2.2 else 0) else 0) =
          fun e => if e.1 = i.val ∧ e.2.1 = k'.val then e.2.2.2 else 0 := by
        funext e
        by_cases he : e.2.1 = o.val
        · have : o.val ≠ k'.val := fun h => hk (Fin.ext h.symm)
          simp [he, this]
        · simp [he]
      have h1 : ((fun e : ℕ × ℕ × NetCheck.Form × ℝ =>
          if e.1 = i.val ∧ e.2.1 = k'.val then e.2.2.2 else 0) ∘
          fun e : ℕ × NetCheck.Form × ℝ => (e.1, o.val, NetCheck.Form.neg e.2.1, -e.2.2)) =
          fun _ => 0 := by
        funext e
        have : o.val ≠ k'.val := fun h => hk (Fin.ext h.symm)
        simp [this]
      rw [h0, h1, hsum i k']
      simp [hk]

/-! ## The spec checks, the root box, the tree -/

/-- What `forcedSpecOk` (spec §12.2 items 2–7) gives. -/
theorem forcedSpecOk_spec {N : Netlist n r nx} {G : GainSpec n} {S : SolveSpec n}
    (h : forcedSpecOk N G S = true) :
    S.lo ≤ S.hi ∧ S.free ≠ S.ref ∧ S.free < nx ∧ S.ref < nx ∧
      G.kind = .transfer S.free S.node ∧ lamExt N S.free = false ∧ lamExt N S.ref = false := by
  simp only [forcedSpecOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hle, -⟩, -⟩, hne⟩, hk⟩, hj⟩, hG⟩, hlf⟩, hlr⟩ := h
  have : ((S.lo : ℚ) : ℝ) ≤ ((S.hi : ℚ) : ℝ) := intervalOk_le (I := ⟨S.lo, S.hi⟩) hle
  exact ⟨by exact_mod_cast this, hne, hk, hj, hG, hlf, hlr⟩

theorem forcedRoot_length {R : Ranges nx} (S : SolveSpec n) (h : rangesOk R = true) :
    (forcedRoot R S).length = 7 + nx := by
  simp [forcedRoot, rootBox_length h]

/-- The forced root box contains `p` with the free source's slot at every output voltage of
the swing: coordinate `7 + free` is `[lo, hi]` rounded outward. -/
theorem forcedRoot_mem {R : Ranges nx} {S : SolveSpec n} (h : rangesOk R = true)
    (hk : S.free < nx) (p : Params nx) (hp : p.In R) (Vo : ℝ) (h1 : ((S.lo : ℚ) : ℝ) ≤ Vo)
    (h2 : Vo ≤ ((S.hi : ℚ) : ℝ)) :
    (ibox (7 + nx) (forcedRoot R S)).toBox.Mem (p.setExt ⟨S.free, hk⟩ Vo).toVec := by
  intro j
  have hden : ∀ q : ℚ, (0 : ℤ) < (q.den : ℤ) := fun q => by exact_mod_cast q.den_pos
  simp only [IBox.toBox, ibox, forcedRoot]
  rw [← pvec_fin, pvec_setExt]
  by_cases hj : j.val = 7 + S.free
  · rw [hj, getD_set_self _ _ (by rw [rootBox_length h]; omega)]
    simp only [↓reduceIte]
    rw [rat_cast_eq] at h1 h2
    exact ⟨(fromRatioDn_le _ (hden _)).trans h1, h2.trans (le_fromRatioUp _ (hden _))⟩
  · rw [getD_set_ne _ _ _ hj, rootBox_getD R j h]
    simp only [hj, ↓reduceIte, pvec_fin]
    obtain ⟨h1, h2⟩ := hp.toVec j
    rw [rat_cast_eq] at h1 h2
    exact ⟨(fromRatioDn_le _ (hden _)).trans h1, h2.trans (le_fromRatioUp _ (hden _))⟩

/-- Every leaf reached by a passing `checkFTree` passes `checkForcedLeaf` on its box. -/
theorem checkFTree_allLeaves (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n)
    (S : SolveSpec n) :
    ∀ (k : ℕ) (t : GTree) (B : NetCheck.Box), checkFTree N Sp G S k t B = true →
      B.length = 7 + nx →
      GTree.AllLeaves (fun IB d g => checkForcedLeaf N Sp G S (boxOf IB) d g = true) t
        (ibox (7 + nx) B)
  | _, .leaf d g, B, h, hl => by
    simp only [GTree.AllLeaves, boxOf_ibox hl]
    simpa [checkFTree] using h
  | 0, .split _ _ _ _, _, h, _ => by simp [checkFTree] at h
  | k + 1, .split dim cut lo hi, B, h, hl => by
    simp only [checkFTree, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    refine ⟨hl ▸ hd, ?_, ?_⟩
    · rw [← ibox_lowerBox B dim cut hd]
      exact checkFTree_allLeaves N Sp G S k lo _ hlo (by rw [lowerBox_length, hl])
    · rw [← ibox_upperBox B dim cut hd]
      exact checkFTree_allLeaves N Sp G S k hi _ hhi (by rw [upperBox_length, hl])

end NetSound
