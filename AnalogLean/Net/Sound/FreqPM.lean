import AnalogLean.Net.Sound.FreqS2
import NetCheck.FreqPM
import AnalogLean.Net.FreqPM2

/-!
# Soundness of the phase-margin checker, stage S3 (spec §13.11)

S2 below is the stage with intrinsic gate capacitances (`AnalogLean/Net/FreqS2.lean`).

Layout:
* the `μ` arithmetic: `muMulF` encloses `μ·x` for `μ = mc + mr·σ_Lt` (`muMulF_encl`);
* the rotation: `rotB` encloses `(a − jb)·z` (exact, `Form.scale k 1`);
* the `μ` system encloses `blkF C (−M) μ` for every `C` of the capacitance box;
* the verdicts: `pmAxisOk` gives `PMVerdict`, `pmRotOk` the rotated verdict;
* slices, lists, leaf, tree, cover, certificate.
-/

namespace NetSound

open NetCheck Net Matrix

variable {n r nx : ℕ}

/-! ## The `μ` arithmetic -/

theorem roundList_fst_getD (den : ℤ) :
    ∀ (l : List ℤ) (j : ℕ), j < l.length → (roundList den l).1.getD j 0 = (rnd (l.getD j 0) den).1
  | [], j, h => absurd h (by simp)
  | x :: xs, 0, _ => by simp [roundList]
  | x :: xs, j + 1, h => by
    simp only [roundList, List.getD_cons_succ]
    exact roundList_fst_getD den xs j (by simpa using h)

theorem rnd_zero_fst {den : ℤ} (hd : 0 < den) : (rnd 0 den).1 = 0 := by
  simp only [rnd, mul_zero, zero_add]
  exact Int.ediv_eq_zero_of_lt hd.le (by omega)

theorem mulList_getD (k : ℤ) (l : List ℤ) (j : ℕ) : (mulList k l).getD j 0 = k * l.getD j 0 := by
  simp only [mulList, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> simp

/-- The coefficient of the fresh symbol `Lt` after `lift1` and `scale` is `0`. -/
theorem scale_lift1_getD {F : NetCheck.Form} {Lt : ℕ} (hw : Form.WF Lt F) (num : ℤ) {den : ℤ}
    (hd : 0 < den) : ((lift1 F (Lt + 1)).scale num den).a.getD Lt 0 = 0 := by
  have hl : (lift1 F (Lt + 1)).a.length = Lt + 1 := (Form.lift_wf none hw (Nat.le_succ Lt))
  have h0 : (lift1 F (Lt + 1)).a.getD Lt 0 = 0 := by
    unfold Form.WF at hw
    simp only [lift1, NetCheck.Form.lift, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega)]
    simp [hw]
  simp only [NetCheck.Form.scale]
  rw [roundList_fst_getD den _ Lt (by simp [mulList, hl]), mulList_getD, h0, mul_zero,
    rnd_zero_fst hd]

theorem muMulF_wf {F : NetCheck.Form} {Lt : ℕ} (hw : Form.WF Lt F) (mc mr : ℚ) :
    Form.WF (Lt + 1) (muMulF Lt mc mr F) := by
  have h := Form.scale_wf mc.num (mc.den : ℤ) (Form.lift_wf (A := F) none hw (Nat.le_succ Lt))
  unfold Form.WF at h ⊢
  simp only [muMulF, List.length_set]
  exact h

/-- **`μ·F` encloses `μ·x`** for `μ = mc + mr·σ_Lt`, `mr ≥ 0`, `F` reading symbols below `Lt`. -/
theorem muMulF_encl {F : NetCheck.Form} {Lt : ℕ} (hw : Form.WF Lt F) {σ : ℕ → ℝ}
    (hσ : Val σ) (mc mr : ℚ) (hmr : 0 ≤ mr) {x : ℝ} (hF : Form.Encl F σ x) :
    Form.Encl (muMulF Lt mc mr F) σ (((mc : ℝ) + (mr : ℝ) * σ Lt) * x) := by
  have hdc : (0 : ℤ) < (mc.den : ℤ) := by exact_mod_cast mc.den_pos
  have hdr : (0 : ℤ) < (mr.den : ℤ) := by exact_mod_cast mr.den_pos
  have hdr' : (0 : ℝ) < (mr.den : ℝ) := by exact_mod_cast mr.den_pos
  have hnr : (0 : ℤ) ≤ mr.num := Rat.num_nonneg.mpr hmr
  set P := (lift1 F (Lt + 1)).scale mc.num (mc.den : ℤ) with hPdef
  have hP : Form.Encl P σ (x * mc.num / (mc.den : ℤ)) :=
    Form.scale_encl hσ mc.num hdc (lift1_encl hF hw (fun _ _ => rfl)).1
  have hPl : P.a.length = Lt + 1 :=
    Form.scale_wf mc.num (mc.den : ℤ) (Form.lift_wf (A := F) none hw (Nat.le_succ Lt))
  have hP0 : P.a.getD Lt 0 = 0 := scale_lift1_getD hw mc.num hdc
  set v := rnd (mr.num * F.c) (mr.den : ℤ) with hv
  have hv1 := rnd_real (mr.num * F.c) (mr.den : ℤ)
  have hv2 := rnd_err_le (mr.num * F.c) hdr
  rw [← hv] at hv1 hv2
  rw [Form.encl_iff] at hP hF ⊢
  simp only [muMulF, ← hPdef, ← hv]
  rw [lin_set _ _ _ _ (by rw [hPl]; omega), hP0]
  -- the pieces
  have hmc : (mc : ℝ) = (mc.num : ℝ) / (mc.den : ℝ) := Rat.cast_def mc
  have hmrc : (mr : ℝ) = (mr.num : ℝ) / (mr.den : ℝ) := Rat.cast_def mr
  have hmr0 : (0 : ℝ) ≤ mr := by exact_mod_cast hmr
  have hlin := abs_lin_le hσ F.a
  have hs := hσ Lt
  -- `|mr·F.c − v| ≤ (if v.2 = 0 then 0 else 1)`
  have hround : |(mr : ℝ) * F.c - v.1| ≤ ((if v.2 = 0 then 0 else 1 : ℤ) : ℝ) := by
    have e : (mr : ℝ) * F.c - v.1 = ((mr.num * F.c : ℤ) - (v.1 : ℝ) * (mr.den : ℤ)) / mr.den := by
      rw [hmrc]; push_cast; field_simp
    rw [e, abs_div, abs_of_pos hdr']
    push_cast at hv1 ⊢
    rw [hv1]
    split_ifs with h0
    · rw [h0]; simp
    · rw [div_le_iff₀ hdr']
      have : (2 : ℝ) * v.2 ≤ mr.den := by exact_mod_cast hv2
      have h0' : (0 : ℝ) ≤ v.2 := by exact_mod_cast rnd_err_nonneg _ _
      linarith
  -- `mr·(F.r + Σ|F.a|) ≤ ⌈mr.num·(Σ|F.a| + F.r)/mr.den⌉`
  have hceil := div_le_ceilDiv (mr.num * (sumAbs F.a + F.r)) hdr
  set E1 := 10 ^ 12 * x - ((F.c : ℝ) + lin F.a σ) with hE1
  have hmrF : |(mr : ℝ) * (E1 + lin F.a σ)| ≤
      (((mr.num * (sumAbs F.a + F.r) : ℤ) : ℝ) / ((mr.den : ℤ) : ℝ)) := by
    rw [abs_mul, abs_of_nonneg hmr0, hmrc]
    push_cast
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hdr']
    have h1 : |E1 + lin F.a σ| ≤ F.r + sumAbs F.a := (abs_add_le _ _).trans (add_le_add hF hlin)
    have hn : (0 : ℝ) ≤ mr.num := by exact_mod_cast hnr
    nlinarith [mul_le_mul_of_nonneg_left h1 hn]
  -- assemble
  have key : 10 ^ 12 * (((mc : ℝ) + (mr : ℝ) * σ Lt) * x) -
      ((P.c : ℝ) + (lin P.a σ + ((v.1 : ℝ) - ((0 : ℤ) : ℝ)) * σ Lt)) =
      (10 ^ 12 * (x * mc.num / (mc.den : ℤ)) - ((P.c : ℝ) + lin P.a σ)) +
        σ Lt * ((mr : ℝ) * (E1 + lin F.a σ) + ((mr : ℝ) * F.c - v.1)) := by
    rw [hmc, hE1]; push_cast; ring
  rw [key]
  have hY : |σ Lt * ((mr : ℝ) * (E1 + lin F.a σ) + ((mr : ℝ) * F.c - v.1))| ≤
      ((mr.num * (sumAbs F.a + F.r) : ℤ) : ℝ) / ((mr.den : ℤ) : ℝ) +
        ((if v.2 = 0 then 0 else 1 : ℤ) : ℝ) := by
    rw [abs_mul]
    have h2 := (abs_add_le _ _).trans (add_le_add hmrF hround)
    calc |σ Lt| * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h2
  calc _ ≤ |10 ^ 12 * (x * mc.num / (mc.den : ℤ)) - ((P.c : ℝ) + lin P.a σ)| +
        |σ Lt * ((mr : ℝ) * (E1 + lin F.a σ) + ((mr : ℝ) * F.c - v.1))| := abs_add_le _ _
    _ ≤ _ := by push_cast at hP hY hceil ⊢; linarith

/-! ## The `C` entries of a `μ` slice -/

/-- The checker's `C` entry form of a `μ` slice (`qc(c)`, remainder `+⌈cr·D⌉` when `cr ≠ 0`). -/
def muCapW (Lt : ℕ) (c cr : ℚ) : NetCheck.Form :=
  if cr = 0 then qc c (Lt + 1)
  else ⟨(qc c (Lt + 1)).c, (qc c (Lt + 1)).a, (qc c (Lt + 1)).r + ceilDiv (cr.num * NetCheck.D) (cr.den : ℤ)⟩

theorem muCapW_encl (c cr : ℚ) (Lt : ℕ) (σ : ℕ → ℝ) {x : ℝ} (hx : |x - c| ≤ cr) :
    Form.Encl (muCapW Lt c cr) σ x ∧ Form.WF (Lt + 1) (muCapW Lt c cr) := by
  have hE := qc_encl c (Lt + 1) σ
  have hW := qc_wf c (Lt + 1)
  unfold muCapW
  split_ifs with hcr
  · have : x = c := by
      rw [hcr] at hx; simp only [Rat.cast_zero] at hx
      have h0 : |x - (c : ℝ)| = 0 := le_antisymm hx (abs_nonneg _)
      rw [abs_eq_zero, sub_eq_zero] at h0; exact h0
    rw [this]; exact ⟨hE, hW⟩
  · refine ⟨?_, hW⟩
    unfold Form.Encl at hE ⊢
    simp only
    rw [ofFx_add]
    have hden : (0 : ℤ) < (cr.den : ℤ) := by exact_mod_cast cr.den_pos
    have hceil := NetSound.div_le_ceilDiv (cr.num * NetCheck.D) hden
    have hcrv : (cr : ℝ) = (cr.num : ℝ) / (cr.den : ℝ) := by rw [Rat.cast_def]
    have hcr' : (cr : ℝ) ≤ ofFx (ceilDiv (cr.num * NetCheck.D) (cr.den : ℤ)) := by
      rw [ofFx, le_div_iff₀ (by norm_num)]
      refine le_trans (le_of_eq ?_) hceil
      rw [hcrv]; push_cast; rw [D_cast]; ring
    calc |x - (ofFx (qc c (Lt + 1)).c + lin (qc c (Lt + 1)).a σ / 10 ^ 12)|
        ≤ |x - c| + |(c : ℝ) - (ofFx (qc c (Lt + 1)).c + lin (qc c (Lt + 1)).a σ / 10 ^ 12)| := by
          have := abs_add_le (x - c) ((c : ℝ) - (ofFx (qc c (Lt + 1)).c +
            lin (qc c (Lt + 1)).a σ / 10 ^ 12))
          rw [show x - (c : ℝ) + ((c : ℝ) - (ofFx (qc c (Lt + 1)).c + lin (qc c (Lt + 1)).a σ /
            10 ^ 12)) = x - (ofFx (qc c (Lt + 1)).c + lin (qc c (Lt + 1)).a σ / 10 ^ 12) by ring]
            at this
          exact this
      _ ≤ ofFx (ceilDiv (cr.num * NetCheck.D) (cr.den : ℤ)) + ofFx (qc c (Lt + 1)).r := by
          linarith [hx, hE, hcr']
      _ = _ := by ring

/-- The `C` entries of one `(i, k)` with their values `Cm i k`. -/
noncomputable def muCapEnt (n Lt : ℕ) (Cc Cr : List (List ℚ)) (Cm : Matrix (Fin n) (Fin n) ℝ)
    (i k : ℕ) : List (ℕ × ℕ × NetCheck.Form × ℝ) :=
  let c := (Cc.getD i []).getD k 0
  let cr := (Cr.getD i []).getD k 0
  if c = 0 ∧ cr = 0 then []
  else [(i, k, muCapW Lt c cr, matN Cm i k), (n + i, n + k, muCapW Lt c cr, matN Cm i k)]

theorem muCapEnt_map (n Lt : ℕ) (Cc Cr : List (List ℚ)) (Cm : Matrix (Fin n) (Fin n) ℝ) :
    ((List.range n).flatMap fun i => (List.range n).flatMap fun k =>
        muCapEnt n Lt Cc Cr Cm i k).map (fun e => (e.1, e.2.1, e.2.2.1)) =
      muCapEntries n Lt Cc Cr := by
  simp only [muCapEntries, List.map_flatMap]
  congr 1; funext i; congr 1; funext k
  unfold muCapEnt muCapW
  dsimp only
  split_ifs <;> rfl

theorem muCapEnt_val (n Lt : ℕ) (Cc Cr : List (List ℚ)) (Cm : Matrix (Fin n) (Fin n) ℝ)
    (i k a b : ℕ)
    (hz : (Cc.getD i []).getD k 0 = 0 ∧ (Cr.getD i []).getD k 0 = 0 → matN Cm i k = 0) :
    ((muCapEnt n Lt Cc Cr Cm i k).map
        (fun e => if e.1 = a ∧ e.2.1 = b then e.2.2.2 else 0)).sum =
      (if i = a ∧ k = b then matN Cm i k else 0) +
        (if n + i = a ∧ n + k = b then matN Cm i k else 0) := by
  unfold muCapEnt
  dsimp only
  by_cases hc : (Cc.getD i []).getD k 0 = 0 ∧ (Cr.getD i []).getD k 0 = 0
  · rw [if_pos hc, hz hc]; simp
  · rw [if_neg hc]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem sum_map_ite_mul {α : Type} (c : ℝ) (P : α → Prop) [DecidablePred P] (f : α → ℝ)
    (l : List α) :
    (l.map fun e => if P e then c * f e else 0).sum = c * (l.map fun e => if P e then f e else 0).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    split_ifs <;> ring

/-! ## Merging the entries per position (the `μ` products are formed from the sums) -/

/-- The value sum of the entries at `(i, k)`. -/
noncomputable def valAt (ent : List (ℕ × ℕ × NetCheck.Form × ℝ)) (i k : ℕ) : ℝ :=
  (ent.map fun e => if e.1 = i ∧ e.2.1 = k then e.2.2.2 else 0).sum

theorem mergeAt_encl {Lt : ℕ} {σ : ℕ → ℝ} (i k : ℕ) : ∀ ent : List (ℕ × ℕ × NetCheck.Form × ℝ),
    (∀ e ∈ ent, Form.Encl e.2.2.1 σ e.2.2.2 ∧ Form.WF Lt e.2.2.1) →
    Form.Encl (mergeAt Lt (ent.map fun e => (e.1, e.2.1, e.2.2.1)) i k) σ (valAt ent i k) ∧
      Form.WF Lt (mergeAt Lt (ent.map fun e => (e.1, e.2.1, e.2.2.1)) i k)
  | [], _ => by
    simp only [mergeAt, valAt, List.map_nil, List.foldr_nil, List.sum_nil]
    have := Form.const_encl 0 Lt σ
    simp only [ofFx, Int.cast_zero, zero_div] at this
    exact ⟨this, Form.const_wf 0 Lt⟩
  | e :: l, h => by
    obtain ⟨ih1, ih2⟩ := mergeAt_encl i k l (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    obtain ⟨hE, hW⟩ := h e (List.mem_cons_self ..)
    have hv : valAt (e :: l) i k = (if e.1 = i ∧ e.2.1 = k then e.2.2.2 else 0) + valAt l i k := by
      simp [valAt]
    have hm : mergeAt Lt ((e :: l).map fun e => (e.1, e.2.1, e.2.2.1)) i k =
        if e.1 = i ∧ e.2.1 = k then NetCheck.Form.add e.2.2.1
          (mergeAt Lt (l.map fun e => (e.1, e.2.1, e.2.2.1)) i k)
        else mergeAt Lt (l.map fun e => (e.1, e.2.1, e.2.2.1)) i k := by
      simp only [mergeAt, List.map_cons, List.foldr_cons]
    rw [hv, hm]
    split_ifs
    · refine ⟨Form.add_encl (by rw [hW, ih2]) hE ih1, Form.add_wf hW ih2⟩
    · rw [zero_add]; exact ⟨ih1, ih2⟩

theorem valAt_zero {ent : List (ℕ × ℕ × NetCheck.Form × ℝ)} {i k : ℕ}
    (h : (ent.map fun e => (e.1, e.2.1, e.2.2.1)).any (fun e => e.1 = i ∧ e.2.1 = k) = false) :
    valAt ent i k = 0 := by
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
  rw [if_neg]
  intro hc
  have : (ent.map fun e => (e.1, e.2.1, e.2.2.1)).any (fun e => e.1 = i ∧ e.2.1 = k) = true :=
    List.any_eq_true.mpr ⟨(e.1, e.2.1, e.2.2.1), List.mem_map.mpr ⟨e, he, rfl⟩, by simpa using hc⟩
  rw [h] at this; exact absurd this (by decide)

/-- **Merging keeps `JOK`.** -/
theorem mergeM_jok {Lt : ℕ} {σ : ℕ → ℝ} {M : List (ℕ × ℕ × NetCheck.Form)}
    {Mv : Matrix (Fin n) (Fin n) ℝ} (hJ : JOK Lt σ M Mv) : JOK Lt σ (mergeM n Lt M) Mv := by
  obtain ⟨ent, hmap, hent, hsum⟩ := hJ
  subst hmap
  let P := ent.map fun e => (e.1, e.2.1, e.2.2.1)
  let L : ℕ → ℕ → List (ℕ × ℕ × NetCheck.Form × ℝ) := fun i k =>
    if P.any (fun e => e.1 = i ∧ e.2.1 = k) then [(i, k, mergeAt Lt P i k, valAt ent i k)] else []
  have hEW : ∀ e ∈ ent, Form.Encl e.2.2.1 σ e.2.2.2 ∧ Form.WF Lt e.2.2.1 :=
    fun e he => ⟨(hent e he).2.2.1, (hent e he).2.2.2⟩
  refine ⟨(List.range n).flatMap fun i => (List.range n).flatMap fun k => L i k, ?_, ?_, ?_⟩
  · simp only [mergeM, List.map_flatMap]
    congr 1; funext i; congr 1; funext k
    simp only [L]
    split_ifs <;> rfl
  · intro e he
    obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp he
    obtain ⟨k, hk, he⟩ := List.mem_flatMap.mp he
    simp only [L] at he
    split_ifs at he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      exact ⟨List.mem_range.mp hi, List.mem_range.mp hk, mergeAt_encl i k ent hEW⟩
    · simp at he
  · intro I K
    rw [sum_flatMap_range_eq _ _ (fun i => ((List.range n).map fun k =>
        if i = I.val ∧ k = K.val then valAt ent I.val K.val else 0).sum) n
      (fun i _ => sum_flatMap_range_eq _ _ _ n (fun k _ => ?_))]
    · rw [sum2_single _ I.val K.val I.isLt K.isLt (valAt ent I.val K.val) (fun _ _ _ _ => rfl)]
      exact hsum I K
    · simp only [L]
      by_cases hc : i = I.val ∧ k = K.val
      · obtain ⟨rfl, rfl⟩ := hc
        simp only [and_self, ite_true]
        by_cases ha : (P.any fun e => decide (e.1 = (I : ℕ) ∧ e.2.1 = (K : ℕ))) = true
        · rw [if_pos ha]; simp
        · rw [if_neg ha]
          simp only [List.map_nil, List.sum_nil]
          exact (valAt_zero (Bool.eq_false_iff.mpr ha)).symm
      · rw [if_neg hc]
        split_ifs
        · simp [hc]
        · simp

/-- The value sum of the entries at row `i`. -/
noncomputable def valR (ent : List (ℕ × NetCheck.Form × ℝ)) (i : ℕ) : ℝ :=
  (ent.map fun e => if e.1 = i then e.2.2 else 0).sum

theorem mergeRAt_encl {Lt : ℕ} {σ : ℕ → ℝ} (i : ℕ) : ∀ ent : List (ℕ × NetCheck.Form × ℝ),
    (∀ e ∈ ent, Form.Encl e.2.1 σ e.2.2 ∧ Form.WF Lt e.2.1) →
    Form.Encl (mergeRAt Lt (ent.map fun e => (e.1, e.2.1)) i) σ (valR ent i) ∧
      Form.WF Lt (mergeRAt Lt (ent.map fun e => (e.1, e.2.1)) i)
  | [], _ => by
    simp only [mergeRAt, valR, List.map_nil, List.foldr_nil, List.sum_nil]
    have := Form.const_encl 0 Lt σ
    simp only [ofFx, Int.cast_zero, zero_div] at this
    exact ⟨this, Form.const_wf 0 Lt⟩
  | e :: l, h => by
    obtain ⟨ih1, ih2⟩ := mergeRAt_encl i l (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    obtain ⟨hE, hW⟩ := h e (List.mem_cons_self ..)
    have hv : valR (e :: l) i = (if e.1 = i then e.2.2 else 0) + valR l i := by simp [valR]
    have hm : mergeRAt Lt ((e :: l).map fun e => (e.1, e.2.1)) i =
        if e.1 = i then NetCheck.Form.add e.2.1 (mergeRAt Lt (l.map fun e => (e.1, e.2.1)) i)
        else mergeRAt Lt (l.map fun e => (e.1, e.2.1)) i := by
      simp only [mergeRAt, List.map_cons, List.foldr_cons]
    rw [hv, hm]
    split_ifs
    · exact ⟨Form.add_encl (by rw [hW, ih2]) hE ih1, Form.add_wf hW ih2⟩
    · rw [zero_add]; exact ⟨ih1, ih2⟩

theorem valR_zero {ent : List (ℕ × NetCheck.Form × ℝ)} {i : ℕ}
    (h : (ent.map fun e => (e.1, e.2.1)).any (fun e => e.1 = i) = false) : valR ent i = 0 := by
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
  rw [if_neg]
  intro hc
  have : (ent.map fun e => (e.1, e.2.1)).any (fun e => e.1 = i) = true :=
    List.any_eq_true.mpr ⟨(e.1, e.2.1), List.mem_map.mpr ⟨e, he, rfl⟩, by simpa using hc⟩
  rw [h] at this; exact absurd this (by decide)

/-- **Merging keeps `ROK`.** -/
theorem mergeR_rok {Lt : ℕ} {σ : ℕ → ℝ} {r : List (ℕ × NetCheck.Form)} {b : Fin n → ℝ}
    (hR : ROK Lt σ r b) : ROK Lt σ (mergeR n Lt r) b := by
  obtain ⟨ent, hmap, hent, hsum⟩ := hR
  subst hmap
  let P := ent.map fun e => (e.1, e.2.1)
  let L : ℕ → List (ℕ × NetCheck.Form × ℝ) := fun i =>
    if P.any (fun e => e.1 = i) then [(i, mergeRAt Lt P i, valR ent i)] else []
  have hEW : ∀ e ∈ ent, Form.Encl e.2.1 σ e.2.2 ∧ Form.WF Lt e.2.1 :=
    fun e he => ⟨(hent e he).2.1, (hent e he).2.2⟩
  refine ⟨(List.range n).flatMap L, ?_, ?_, ?_⟩
  · simp only [mergeR, List.map_flatMap]
    congr 1; funext i
    simp only [L]
    split_ifs <;> rfl
  · intro e he
    obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp he
    simp only [L] at he
    split_ifs at he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      exact ⟨List.mem_range.mp hi, mergeRAt_encl i ent hEW⟩
    · simp at he
  · intro I
    rw [sum_flatMap_range_eq _ _ (fun i => if i = I.val then valR ent I.val else 0) n
      (fun i _ => ?_)]
    · rw [sum_range_single n I.val I.isLt]
      exact hsum I
    · simp only [L]
      by_cases hc : i = I.val
      · subst hc
        simp only [ite_true]
        by_cases ha : (P.any fun e => decide (e.1 = (I : ℕ))) = true
        · rw [if_pos ha]; simp
        · rw [if_neg ha]
          simp only [List.map_nil, List.sum_nil]
          exact (valR_zero (Bool.eq_false_iff.mpr ha)).symm
      · rw [if_neg hc]
        split_ifs
        · simp [hc]
        · simp

/-- **`muA2` encloses `blkF Cm (−Mv) μ`** for every `Cm` in the box `Cc ± Cr`, at a valuation
with `σ'' Lt = (μ − mc)/mr`. -/
theorem muA2_jok {Lt : ℕ} {σ' σ'' : ℕ → ℝ} {M : List (ℕ × ℕ × NetCheck.Form)}
    {Mv : Matrix (Fin n) (Fin n) ℝ} (hJ : JOK Lt σ' M Mv) {Cc Cr : List (List ℚ)}
    {Ccr Crr Cm : Matrix (Fin n) (Fin n) ℝ}
    (hCc : ∀ i k : Fin n, (((Cc.getD i.val []).getD k.val 0 : ℚ) : ℝ) = Ccr i k)
    (hCr : ∀ i k : Fin n, (((Cr.getD i.val []).getD k.val 0 : ℚ) : ℝ) = Crr i k)
    (hbox : InCapBox Ccr Crr Cm) (ma mb : ℕ) (hab : ma < mb) (μ : ℝ)
    (hσ'' : Val σ'') (hag : ∀ i < Lt, σ'' i = σ' i)
    (hε : (((((ma + mb : ℕ) : ℚ) / (2 * muScale) : ℚ)) : ℝ) +
      (((((mb - ma : ℕ) : ℚ) / (2 * muScale) : ℚ)) : ℝ) * σ'' Lt = μ) :
    JOK (n := n + n) (Lt + 1) σ'' (muA2 n Lt M Cc Cr ma mb) (blkF Cm (-Mv) μ) := by
  obtain ⟨ent, hmap, hent, hsum⟩ := mergeM_jok (n := n) hJ
  set mc : ℚ := ((ma + mb : ℕ) : ℚ) / (2 * muScale)
  set mr : ℚ := ((mb - ma : ℕ) : ℚ) / (2 * muScale)
  have hmr : 0 ≤ mr := by simp only [mr]; positivity
  have hboxN : ∀ i < n, ∀ k < n, |matN Cm i k - (((Cc.getD i []).getD k 0 : ℚ) : ℝ)| ≤
      (((Cr.getD i []).getD k 0 : ℚ) : ℝ) := fun i hi k hk => by
    have := hbox ⟨i, hi⟩ ⟨k, hk⟩
    rw [matN_fin Cm ⟨i, hi⟩ ⟨k, hk⟩, hCc ⟨i, hi⟩ ⟨k, hk⟩, hCr ⟨i, hi⟩ ⟨k, hk⟩]
    exact this
  have hzN : ∀ i < n, ∀ k < n, (Cc.getD i []).getD k 0 = 0 ∧ (Cr.getD i []).getD k 0 = 0 →
      matN Cm i k = 0 := fun i hi k hk hc => by
    have h := hboxN i hi k hk
    rw [hc.1, hc.2] at h
    simp only [Rat.cast_zero, sub_zero] at h
    exact abs_nonpos_iff.mp h
  -- the `μ·F` entries
  have hmu : ∀ e ∈ ent, Form.Encl (muMulF Lt mc mr e.2.2.1) σ'' (μ * e.2.2.2) ∧
      Form.WF (Lt + 1) (muMulF Lt mc mr e.2.2.1) := fun e he => by
    obtain ⟨-, -, hE, hW⟩ := hent e he
    have hE' : Form.Encl e.2.2.1 σ'' e.2.2.2 :=
      (Form.encl_congr_length (fun i hi => (hag i (hW ▸ hi)).symm)).mp hE
    have := muMulF_encl hW hσ'' mc mr hmr hE'
    rw [hε] at this
    exact ⟨this, muMulF_wf hW mc mr⟩
  let e1 := (List.range n).flatMap fun i => (List.range n).flatMap fun k =>
    muCapEnt n Lt Cc Cr Cm i k
  let e2 := ent.map fun e => (e.1, n + e.2.1, muMulF Lt mc mr e.2.2.1, μ * e.2.2.2)
  let e3 := ent.map fun e => (n + e.1, e.2.1, (muMulF Lt mc mr e.2.2.1).neg, -(μ * e.2.2.2))
  refine ⟨e1 ++ e2 ++ e3, ?_, ?_, ?_⟩
  · simp only [muA2, List.map_append, e1, e2, e3, List.map_map, ← hmap]
    rw [muCapEnt_map]
    rfl
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp he
        obtain ⟨k, hk, he⟩ := List.mem_flatMap.mp he
        have hi := List.mem_range.mp hi
        have hk := List.mem_range.mp hk
        unfold muCapEnt at he
        simp only at he
        split_ifs at he with hc
        · simp at he
        · have hW := muCapW_encl ((Cc.getD i []).getD k 0) ((Cr.getD i []).getD k 0) Lt σ''
            (hboxN i hi k hk)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact ⟨by simp only; omega, by simp only; omega, hW⟩
          · exact ⟨by simp only; omega, by simp only; omega, hW⟩
      · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
        obtain ⟨hi, hk, -, -⟩ := hent e0 he0
        exact ⟨by simp only; omega, by simp only; omega, hmu e0 he0⟩
    · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      obtain ⟨hi, hk, -, -⟩ := hent e0 he0
      exact ⟨by simp only; omega, by simp only; omega, Form.neg_encl (hmu e0 he0).1,
        Form.neg_wf (hmu e0 he0).2⟩
  · intro I K
    have hz : ∀ (P : ℕ × ℕ × NetCheck.Form × ℝ → Prop) [DecidablePred P] (f : ℕ × ℕ × NetCheck.Form × ℝ → ℝ),
        (∀ e ∈ ent, ¬ P e) → (ent.map fun e => if P e then f e else 0).sum = 0 := by
      intro P _ f hP
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      simp [hP e he]
    have hsplit : ∀ a b : ℕ,
        ((e1 ++ e2 ++ e3).map fun e => if e.1 = a ∧ e.2.1 = b then e.2.2.2 else 0).sum =
          ((List.range n).map fun i => ((List.range n).map fun k =>
            (if i = a ∧ k = b then matN Cm i k else 0) +
            (if n + i = a ∧ n + k = b then matN Cm i k else 0)).sum).sum +
          (ent.map fun e => if e.1 = a ∧ n + e.2.1 = b then μ * e.2.2.2 else 0).sum +
          (ent.map fun e => if n + e.1 = a ∧ e.2.1 = b then -(μ * e.2.2.2) else 0).sum := by
      intro a b
      simp only [List.map_append, List.sum_append, e1, e2, e3, List.map_map]
      congr 2
      refine sum_flatMap_range_eq _ _ _ n fun i hi => ?_
      refine sum_flatMap_range_eq _ _ _ n fun k hk => ?_
      exact muCapEnt_val n Lt Cc Cr Cm i k a b (hzN i hi k hk)
    rw [hsplit]
    induction I using Fin.addCases with
    | left i =>
      induction K using Fin.addCases with
      | left k =>
        simp only [Fin.val_castAdd]
        rw [blkF_ll,
          hz (fun e => e.1 = i.val ∧ n + e.2.1 = k.val) _ (fun e _ h => by omega),
          hz (fun e => n + e.1 = i.val ∧ e.2.1 = k.val) _ (fun e _ h => by omega),
          sum2_single _ i.val k.val i.isLt k.isLt (matN Cm i.val k.val)
            (fun i' _ k' _ => by split_ifs <;> (try simp only [add_zero, zero_add]) <;> first | rfl | (exfalso; omega) | (congr <;> omega)),
          matN_fin]
        ring
      | right k =>
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        rw [blkF_lr,
          sum2_zero _ (fun i' _ k' _ => by split_ifs <;> (try simp only [add_zero, zero_add]) <;> first | rfl | (exfalso; omega) | (congr <;> omega)),
          hz (fun e => n + e.1 = i.val ∧ e.2.1 = n + k.val) _ (fun e _ h => by omega)]
        have hsh : (ent.map fun e => if e.1 = i.val ∧ n + e.2.1 = n + k.val then μ * e.2.2.2
            else 0) = (ent.map fun e => if e.1 = i.val ∧ e.2.1 = k.val then μ * e.2.2.2 else 0) := by
          apply List.map_congr_left
          intro e _
          congr 1
          apply propext; omega
        rw [hsh]
        simp only [sum_map_ite_mul]
        rw [hsum i k, Matrix.neg_apply]
        ring
    | right i =>
      induction K using Fin.addCases with
      | left k =>
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        rw [blkF_rl,
          sum2_zero _ (fun i' _ k' _ => by split_ifs <;> (try simp only [add_zero, zero_add]) <;> first | rfl | (exfalso; omega) | (congr <;> omega)),
          hz (fun e => e.1 = n + i.val ∧ n + e.2.1 = k.val) _ (fun e _ h => by omega)]
        have hsh : (ent.map fun e => if n + e.1 = n + i.val ∧ e.2.1 = k.val then -(μ * e.2.2.2)
            else 0) = (ent.map fun e => if e.1 = i.val ∧ e.2.1 = k.val then (-μ) * e.2.2.2
              else 0) := by
          apply List.map_congr_left
          intro e _
          have : (n + e.1 = n + i.val ∧ e.2.1 = k.val) ↔ (e.1 = i.val ∧ e.2.1 = k.val) := by omega
          by_cases h : e.1 = i.val ∧ e.2.1 = k.val
          · rw [if_pos (this.mpr h), if_pos h]; ring
          · rw [if_neg (fun h' => h (this.mp h')), if_neg h]
        rw [hsh]
        simp only [sum_map_ite_mul]
        rw [hsum i k, Matrix.neg_apply]
        ring
      | right k =>
        simp only [Fin.val_natAdd]
        rw [blkF_rr,
          hz (fun e => e.1 = n + i.val ∧ n + e.2.1 = n + k.val) _ (fun e he h => by
            have := (hent e he).1; omega),
          hz (fun e => n + e.1 = n + i.val ∧ e.2.1 = n + k.val) _ (fun e he h => by
            have := (hent e he).2.1; omega),
          sum2_single _ i.val k.val i.isLt k.isLt (matN Cm i.val k.val)
            (fun i' _ k' _ => by split_ifs <;> (try simp only [add_zero, zero_add]) <;> first | rfl | (exfalso; omega) | (congr <;> omega)),
          matN_fin]
        ring

/-- **`muB` encloses `−blkRmu b μ`** (rows `n + i`: `μ·b_i`; rows `< n`: `0`). -/
theorem muB_rok {Lt : ℕ} {σ' σ'' : ℕ → ℝ} {R : List (ℕ × NetCheck.Form)} {b : Fin n → ℝ}
    (hR : ROK Lt σ' R (fun i => -b i)) (ma mb : ℕ) (μ : ℝ) (hσ'' : Val σ'')
    (hag : ∀ i < Lt, σ'' i = σ' i)
    (hε : (((((ma + mb : ℕ) : ℚ) / (2 * muScale) : ℚ)) : ℝ) +
      (((((mb - ma : ℕ) : ℚ) / (2 * muScale) : ℚ)) : ℝ) * σ'' Lt = μ) :
    ROK (n := n + n) (Lt + 1) σ'' (muB n Lt R ma mb) (fun I => -blkRmu b μ I) := by
  obtain ⟨ent, hmap, hent, hsum⟩ := mergeR_rok (n := n) hR
  set mc : ℚ := ((ma + mb : ℕ) : ℚ) / (2 * muScale)
  set mr : ℚ := ((mb - ma : ℕ) : ℚ) / (2 * muScale)
  have hmr : 0 ≤ mr := by simp only [mr]; positivity
  refine ⟨ent.map fun e => (n + e.1, (muMulF Lt mc mr e.2.1).neg, -(μ * e.2.2)), ?_,
    fun e he => ?_, fun I => ?_⟩
  · simp only [muB, ← hmap, List.map_map]; rfl
  · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    obtain ⟨hi, hE, hW⟩ := hent e0 he0
    have hE' : Form.Encl e0.2.1 σ'' e0.2.2 :=
      (Form.encl_congr_length (fun i hi => (hag i (hW ▸ hi)).symm)).mp hE
    have := muMulF_encl hW hσ'' mc mr hmr hE'
    rw [hε] at this
    exact ⟨by simp only; omega, Form.neg_encl this, Form.neg_wf (muMulF_wf hW mc mr)⟩
  · simp only [List.map_map]
    induction I using Fin.addCases with
    | left i =>
      simp only [blkRmu, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl,
        Pi.zero_apply, neg_zero]
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      simp only [Function.comp_apply, Fin.val_castAdd]
      rw [ite_eq_right (by omega)]
    | right i =>
      simp only [blkRmu, Function.comp_apply, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr,
        neg_neg, Fin.val_natAdd, Function.comp_def]
      have h := hsum i
      have hsh : (ent.map fun e => if n + e.1 = n + i.val then -(μ * e.2.2) else 0) =
          (ent.map fun e => if e.1 = i.val then (-μ) * e.2.2 else 0) := by
        apply List.map_congr_left
        intro e _
        by_cases hh : e.1 = i.val
        · rw [if_pos (by omega), if_pos hh]; ring
        · rw [if_neg (by omega), if_neg hh]
      rw [hsh]
      simp only [sum_map_ite_mul]
      rw [h]
      ring

/-! ## The rotated right-hand side -/

theorem sum_map_flatMap {α β : Type} (f : α → List β) (g : β → ℝ) :
    ∀ l : List α, ((l.flatMap f).map g).sum = (l.map fun e => ((f e).map g).sum).sum
  | [] => by simp
  | e :: l => by simp [List.flatMap_cons, List.sum_append, sum_map_flatMap f g l]

/-- One entry of `rotB` with its value. -/
noncomputable def rotEnt (n : ℕ) (a b : ℤ) (e : ℕ × NetCheck.Form × ℝ) : List (ℕ × NetCheck.Form × ℝ) :=
  if e.1 < n then [(e.1, NetCheck.Form.smul a e.2.1, a * e.2.2), (n + e.1, NetCheck.Form.smul (-b) e.2.1, (-b : ℤ) * e.2.2)]
  else [(e.1 - n, NetCheck.Form.smul b e.2.1, b * e.2.2), (e.1, NetCheck.Form.smul a e.2.1, a * e.2.2)]

/-- **`rotB` encloses `−rotR a b v`** when the right-hand side encloses `−v`. -/
theorem rotB_rok {Lt : ℕ} {σ : ℕ → ℝ} {R : List (ℕ × NetCheck.Form)} {v : Fin (n + n) → ℝ}
    (hR : ROK (n := n + n) Lt σ R (fun I => -v I)) (a b : ℤ) :
    ROK (n := n + n) Lt σ (rotB n a b R) (fun I => -rotR (a : ℝ) (b : ℝ) v I) := by
  obtain ⟨ent, hmap, hent, hsum⟩ := hR
  refine ⟨ent.flatMap (rotEnt n a b), ?_, fun e he => ?_, fun I => ?_⟩
  · rw [← hmap, rotB, List.map_flatMap, List.flatMap_map]
    congr 1; funext e
    unfold rotEnt
    split_ifs <;> rfl
  · obtain ⟨e0, he0, he⟩ := List.mem_flatMap.mp he
    obtain ⟨hi, hE, hW⟩ := hent e0 he0
    unfold rotEnt at he
    split_ifs at he with h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨by simp only; omega, smul_encl a hE, smul_wf a hW⟩
      · exact ⟨by simp only; omega, smul_encl (-b) hE, smul_wf (-b) hW⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨by simp only; omega, smul_encl b hE, smul_wf b hW⟩
      · exact ⟨by simp only; omega, smul_encl a hE, smul_wf a hW⟩
  · -- the sum, element by element
    rw [sum_map_flatMap]
    induction I using Fin.addCases with
    | left i =>
      have key : ∀ e ∈ ent, ((rotEnt n a b e).map fun e => if e.1 = (Fin.castAdd n i).val then e.2.2 else 0).sum =
          (a : ℝ) * (if e.1 = i.val then e.2.2 else 0) + (b : ℝ) * (if e.1 = n + i.val then e.2.2 else 0) := by
        intro e he
        have hlt := (hent e he).1
        have hi := i.isLt
        unfold rotEnt
        by_cases h1 : e.1 < n
        · rw [if_pos h1]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.val_castAdd]
          split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
        · rw [if_neg h1]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.val_castAdd]
          split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
      rw [List.map_congr_left key]
      rw [List.sum_map_add, list_sum_map_mul_left, list_sum_map_mul_left]
      have h1 := hsum (Fin.castAdd n i)
      have h2 := hsum (Fin.natAdd n i)
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h1 h2
      rw [h1, h2]
      show _ = -(rotR (a : ℝ) (b : ℝ) v (reIx i))
      rw [rotR_re]
      ring
    | right i =>
      have key : ∀ e ∈ ent, ((rotEnt n a b e).map fun e => if e.1 = (Fin.natAdd n i).val then e.2.2 else 0).sum =
          (a : ℝ) * (if e.1 = n + i.val then e.2.2 else 0) + (-(b : ℝ)) * (if e.1 = i.val then e.2.2 else 0) := by
        intro e he
        have hlt := (hent e he).1
        have hi := i.isLt
        unfold rotEnt
        by_cases h1 : e.1 < n
        · rw [if_pos h1]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.val_natAdd]
          split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
        · rw [if_neg h1]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.val_natAdd]
          split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
      rw [List.map_congr_left key]
      rw [List.sum_map_add, list_sum_map_mul_left, list_sum_map_mul_left]
      have h1 := hsum (Fin.castAdd n i)
      have h2 := hsum (Fin.natAdd n i)
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h1 h2
      rw [h1, h2]
      show _ = -(rotR (a : ℝ) (b : ℝ) v (imIx i))
      rw [rotR_im]
      ring

/-! ## The verdicts in real numbers -/

theorem magHi_cast (lo hi : ℤ) :
    magHi (ofFx lo) (ofFx hi) = ((sqHi lo hi : ℤ) : ℝ) / 10 ^ 24 := by
  unfold magHi sqHi
  simp only [ofFx]
  push_cast
  rw [div_pow, div_pow, ← max_div_div_right (by positivity)]
  congr 1 <;> ring

theorem sector_cast (A B : ℤ) (t : ℚ) (h : 0 < A * t.num + B * (t.den : ℤ)) :
    0 < (A : ℝ) / 10 ^ 12 * (t : ℝ) + (B : ℝ) / 10 ^ 12 := by
  have hd : (0 : ℝ) < t.den := by exact_mod_cast t.den_pos
  rw [Rat.cast_def]
  have h' : (0 : ℝ) < (A : ℝ) * t.num + B * t.den := by exact_mod_cast h
  have : (A : ℝ) / 10 ^ 12 * ((t.num : ℝ) / t.den) + (B : ℝ) / 10 ^ 12 =
      ((A : ℝ) * t.num + B * t.den) / (10 ^ 12 * t.den) := by field_simp
  rw [this]; positivity

theorem sector_cast' (A B : ℤ) (t : ℚ) (h : 0 < A * t.num - B * (t.den : ℤ)) :
    0 < (A : ℝ) / 10 ^ 12 * (t : ℝ) - (B : ℝ) / 10 ^ 12 := by
  have h2 := sector_cast A (-B) t (by linarith)
  push_cast at h2
  linarith [show (-(B : ℝ)) / 10 ^ 12 = -((B : ℝ) / 10 ^ 12) by ring]

/-- `pmAxisOk` (with `σ = −1`) gives `PMVerdict` on the box of `T = −x̃ ± u`. -/
theorem pmAxisOk_sound {g : ℕ} {t : ℚ} {x u : List ℤ} (h : pmAxisOk n g (-1) t x u = true) :
    PMVerdict t (-ofFx (x.getD g 0) - ofFx (u.getD g 0)) (-ofFx (x.getD g 0) + ofFx (u.getD g 0))
      (-ofFx (x.getD (n + g) 0) - ofFx (u.getD (n + g) 0))
      (-ofFx (x.getD (n + g) 0) + ofFx (u.getD (n + g) 0)) := by
  simp only [pmAxisOk, Bool.or_eq_true, decide_eq_true_eq] at h
  have e : ∀ c w : ℤ, -ofFx c - ofFx w = ofFx (-1 * c - w) ∧ -ofFx c + ofFx w = ofFx (-1 * c + w) :=
    fun c w => by constructor <;> simp only [ofFx] <;> push_cast <;> ring
  rw [(e _ _).1, (e _ _).2, (e (x.getD (n + g) 0) _).1, (e (x.getD (n + g) 0) _).2]
  unfold PMVerdict
  rcases h with (h | h) | h
  · left
    rw [magHi_cast, magHi_cast, ← add_div, div_lt_one (by positivity)]
    have : ((sqHi (-1 * x.getD g 0 - u.getD g 0) (-1 * x.getD g 0 + u.getD g 0) +
        sqHi (-1 * x.getD (n + g) 0 - u.getD (n + g) 0) (-1 * x.getD (n + g) 0 + u.getD (n + g) 0)
        : ℤ) : ℝ) < ((NetCheck.D * NetCheck.D : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at this; rw [D_cast] at this
    linarith
  · right; left
    simpa only [ofFx] using sector_cast _ _ t h
  · right; right
    simpa only [ofFx] using sector_cast' _ _ t h

/-- `pmRotOk` (with `σ = −1`) gives `PMVerdictRot` on the box of `T' = −ỹ ± v`. -/
theorem pmRotOk_sound {g : ℕ} {t : ℚ} {a b : ℤ} {y v : List ℤ}
    (h : pmRotOk n g (-1) a b t y v = true) :
    PMVerdictRot t a b (-ofFx (y.getD g 0) - ofFx (v.getD g 0))
      (-ofFx (y.getD g 0) + ofFx (v.getD g 0))
      (-ofFx (y.getD (n + g) 0) - ofFx (v.getD (n + g) 0))
      (-ofFx (y.getD (n + g) 0) + ofFx (v.getD (n + g) 0)) := by
  simp only [pmRotOk, Bool.or_eq_true, decide_eq_true_eq, List.map_cons, List.map_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  have e : ∀ c w : ℤ, -ofFx c - ofFx w = ofFx (-1 * c - w) ∧ -ofFx c + ofFx w = ofFx (-1 * c + w) :=
    fun c w => by constructor <;> simp only [ofFx] <;> push_cast <;> ring
  rw [(e _ _).1, (e _ _).2, (e (y.getD (n + g) 0) _).1, (e (y.getD (n + g) 0) _).2]
  set X1 := -1 * y.getD g 0 - v.getD g 0
  set X2 := -1 * y.getD g 0 + v.getD g 0
  set Y1 := -1 * y.getD (n + g) 0 - v.getD (n + g) 0
  set Y2 := -1 * y.getD (n + g) 0 + v.getD (n + g) 0
  have hc : ∀ X Y : ℤ, ((a : ℝ) * ofFx X - b * ofFx Y) = ((a * X - b * Y : ℤ) : ℝ) / 10 ^ 12 ∧
      ((a : ℝ) * ofFx Y + b * ofFx X) = ((a * Y + b * X : ℤ) : ℝ) / 10 ^ 12 := fun X Y => by
    constructor <;> simp only [ofFx] <;> push_cast <;> ring
  unfold PMVerdictRot
  rcases h with (h | ⟨c1, c2, c3, c4⟩) | ⟨c1, c2, c3, c4⟩
  · left
    rw [magHi_cast, magHi_cast, ← add_div, div_lt_iff₀ (by positivity)]
    have : ((sqHi X1 X2 + sqHi Y1 Y2 : ℤ) : ℝ) <
        (((a * a + b * b) * (NetCheck.D * NetCheck.D) : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at this; rw [D_cast] at this
    nlinarith
  · right; left
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      first
      | (rw [(hc X1 Y1).1, (hc X1 Y1).2]; exact sector_cast _ _ t (by simpa using c1))
      | (rw [(hc X1 Y2).1, (hc X1 Y2).2]; exact sector_cast _ _ t (by simpa using c2))
      | (rw [(hc X2 Y1).1, (hc X2 Y1).2]; exact sector_cast _ _ t (by simpa using c3))
      | (rw [(hc X2 Y2).1, (hc X2 Y2).2]; exact sector_cast _ _ t (by simpa using c4))
  · right; right
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      first
      | (rw [(hc X1 Y1).1, (hc X1 Y1).2]; exact sector_cast' _ _ t (by simpa using c1))
      | (rw [(hc X1 Y2).1, (hc X1 Y2).2]; exact sector_cast' _ _ t (by simpa using c2))
      | (rw [(hc X2 Y1).1, (hc X2 Y1).2]; exact sector_cast' _ _ t (by simpa using c3))
      | (rw [(hc X2 Y2).1, (hc X2 Y2).2]; exact sector_cast' _ _ t (by simpa using c4))

/-! ## One slice -/

/-- The real slice certificate of the checker's `(K, x̃, u)` on `[lo, hi]`. -/
noncomputable def encCert (K : List (List ℤ)) (x u : List ℤ) (lo hi : ℝ) : FreqCert n :=
  { C := (GainCert.ofData (n := n + n) ⟨K, x, u⟩).C, xt := (GainCert.ofData (n := n + n) ⟨K, x, u⟩).xt,
    w := (GainCert.ofData (n := n + n) ⟨K, x, u⟩).w, q := 9 / 10, lo := lo, hi := hi }

/-- The certificate of a slice from the checker's data (axis enclosure). -/
noncomputable def pmCert (n Lt : ℕ) (A : List (ℕ × ℕ × NetCheck.Form)) (bv : List (ℕ × NetCheck.Form))
    (lo hi : ℝ) : FreqCert n :=
  match gaussJordan (n + n) (centreMat (n + n) A) with
  | none => encCert [] [] [] lo hi
  | some K =>
    match pmEncl (n + n) Lt K (boundBOf (n + n) (Lt + 1) K A) A bv with
    | none => encCert K [] [] lo hi
    | some xu => encCert K xu.1 xu.2 lo hi

theorem pmCert_lo (n Lt : ℕ) (A : List (ℕ × ℕ × NetCheck.Form)) (bv : List (ℕ × NetCheck.Form))
    (lo hi : ℝ) : (pmCert n Lt A bv lo hi).lo = lo ∧ (pmCert n Lt A bv lo hi).hi = hi := by
  unfold pmCert
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

theorem pmEncl_spec {m Lt : ℕ} {K B2 : List (List ℤ)} {A : List (ℕ × ℕ × NetCheck.Form)}
    {b : List (ℕ × NetCheck.Form)} {x u : List ℤ} (h : pmEncl m Lt K B2 A b = some (x, u)) :
    x = xTilde m K b ∧ u.length = m ∧ (∀ i < m, 0 < u.getD i 0) ∧
      gainRowsOk m B2 (gainRg m (Lt + 1) ⟨K, x, []⟩ A b) u = true := by
  unfold pmEncl at h
  simp only at h
  split at h
  · exact absurd h (by simp)
  · rename_i u' hu'
    split_ifs at h with hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hl, hpos⟩, hrows⟩ := hc
      refine ⟨rfl, hl, fun i hi => ?_, hrows⟩
      have hi' : i < u'.length := hl ▸ hi
      rw [List.getD_eq_getElem _ _ hi']
      exact hpos _ (List.getElem_mem hi')

/-- The bounds of one enclosure, at every point where the entries enclose. -/
theorem encl_bounds {Lt : ℕ} {σ : ℕ → ℝ} (hσ : Val σ) (K : List (List ℤ)) (x u : List ℤ) (lo hi : ℝ)
    {A : List (ℕ × ℕ × NetCheck.Form)} {b : List (ℕ × NetCheck.Form)}
    {Mv : Matrix (Fin (n + n)) (Fin (n + n)) ℝ} {rv : Fin (n + n) → ℝ}
    (hJ : JOK (n := n + n) (Lt + 1) σ A Mv) (hR : ROK (n := n + n) (Lt + 1) σ b (fun I => -rv I)) :
    EnclBounds Mv rv (encCert (n := n) K x u lo hi).C (encCert (n := n) K x u lo hi).xt
      (bmOf (n + n) (Lt + 1) K A) (rOf (gainRg (n + n) (Lt + 1) ⟨K, x, u⟩ A b)) :=
  ⟨fun i k => bm_bound (n := n + n) hσ ⟨K, x, u⟩ hJ i k,
    fun i => gainRg_sound (n := n + n) hσ ⟨K, x, u⟩ hJ hR i⟩

/-- The row comparisons of one enclosure. -/
theorem encl_rows {Lt : ℕ} (K : List (List ℤ)) (x u : List ℤ) (lo hi : ℝ)
    (A : List (ℕ × ℕ × NetCheck.Form)) (b : List (ℕ × NetCheck.Form)) (hl : u.length = n + n)
    (hrows : gainRowsOk (n + n) (boundBOf (n + n) (Lt + 1) K A)
      (gainRg (n + n) (Lt + 1) ⟨K, x, []⟩ A b) u = true) :
    (∀ i, (bmOf (n + n) (Lt + 1) K A *ᵥ (encCert (n := n) K x u lo hi).w) i ≤
        (encCert (n := n) K x u lo hi).q * (encCert (n := n) K x u lo hi).w i) ∧
      ∀ i, rOf (gainRg (n + n) (Lt + 1) ⟨K, x, u⟩ A b) i +
        (bmOf (n + n) (Lt + 1) K A *ᵥ (encCert (n := n) K x u lo hi).w) i ≤
          (encCert (n := n) K x u lo hi).w i := by
  have hRg : gainRg (n + n) (Lt + 1) ⟨K, x, []⟩ A b = gainRg (n + n) (Lt + 1) ⟨K, x, u⟩ A b := rfl
  rw [hRg] at hrows
  exact gainRows_sound (n := n + n) (Lt + 1) ⟨K, x, u⟩ A _ hl (gainRowsOk_spec hrows)

/-- **Slice soundness, generic in the slice kind.** If at every point of the leaf and the slice
(and every `C` of the box) the checker's entries `A`, `bv` enclose the slice's matrix and
right-hand side, a passing `pmSliceOk` (break at `g`, `σ = −1`) meets `PMSliceSem2` with the
checker's certificate, and, when `ugf`, the UGF bound of `FreqLeafSem2`. -/
theorem pmSliceOk_sound {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {dev : String}
    {g : Fin n} (hb : N.brkGate dev = some g) {Ccr Crr : Matrix (Fin n) (Fin n) ℝ} (t : ℚ)
    (ugf : Bool) (kind : SliceKind) (lo hi : ℝ) (A : List (ℕ × ℕ × NetCheck.Form))
    (bv : List (ℕ × NetCheck.Form))
    (hpt : ∀ p : Params nx, (ibox (7 + nx) B).toBox.Mem p.toVec → ∀ y ∈ tube (leafCert N B L).w,
      ∀ s, lo ≤ s → s ≤ hi → ∀ Cm, InCapBox Ccr Crr Cm → ∃ σ'' : ℕ → ℝ, Val σ'' ∧
        JOK (n := n + n) (tubeLt N + 1) σ'' A
          (pmK kind (jacM (N.breakAt dev) (p.snocExt (((leafCert N B L).centre N.T0 p + y) g))
            (leafCert N B L).regs ((leafCert N B L).centre N.T0 p + y)) Cm s) ∧
        ROK (n := n + n) (tubeLt N + 1) σ'' bv
          (fun I => -(pmR kind (extDer (N.breakAt dev) (p.snocExt (((leafCert N B L).centre N.T0 p + y) g))
            (leafCert N B L).regs ((leafCert N B L).centre N.T0 p + y) (Fin.last nx)) s) I))
    (h : pmSliceOk n (tubeLt N) g.val (-1) t ugf A bv = true) :
    PMSliceSem2 N dev (ibox (7 + nx) B).toBox (leafCert N B L) t kind
        (pmCert n (tubeLt N) A bv lo hi) Ccr Crr ∧
      (ugf = true → 1 ≤ magLo (-(pmCert n (tubeLt N) A bv lo hi).xt (reIx g) -
          (pmCert n (tubeLt N) A bv lo hi).w (reIx g))
          (-(pmCert n (tubeLt N) A bv lo hi).xt (reIx g) + (pmCert n (tubeLt N) A bv lo hi).w (reIx g)) ^ 2 +
        magLo (-(pmCert n (tubeLt N) A bv lo hi).xt (imIx g) - (pmCert n (tubeLt N) A bv lo hi).w (imIx g))
          (-(pmCert n (tubeLt N) A bv lo hi).xt (imIx g) + (pmCert n (tubeLt N) A bv lo hi).w (imIx g)) ^ 2) := by
  set Lt := tubeLt N
  simp only [pmSliceOk] at h
  split at h
  · exact absurd h (by simp)
  rename_i K hK
  split at h
  · exact absurd h (by simp)
  rename_i x u hxu
  have hFc : pmCert n Lt A bv lo hi = encCert K x u lo hi := by
    simp only [pmCert, hK, hxu]
  rw [hFc]
  obtain ⟨-, hl, hpos, hrows⟩ := pmEncl_spec hxu
  obtain ⟨hBq, hself⟩ := encl_rows (Lt := Lt) K x u lo hi A bv hl hrows
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hu, hv⟩ := h
  have hu0 : 0 ≤ u.getD g.val 0 := (hpos g.val (by omega)).le
  have hu1 : 0 ≤ u.getD (n + g.val) 0 := (hpos (n + g.val) (by omega)).le
  have hfx : ∀ (K' : List (List ℤ)) (x' u' : List ℤ),
      (encCert (n := n) K' x' u' lo hi).xt (reIx g) = ofFx (x'.getD g.val 0) ∧
      (encCert (n := n) K' x' u' lo hi).xt (imIx g) = ofFx (x'.getD (n + g.val) 0) ∧
      (encCert (n := n) K' x' u' lo hi).w (reIx g) = ofFx (u'.getD g.val 0) ∧
      (encCert (n := n) K' x' u' lo hi).w (imIx g) = ofFx (u'.getD (n + g.val) 0) :=
    fun K' x' u' => by
      exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨⟨gainW_pos (n := n + n) ⟨K, x, u⟩ hpos, by show (9 / 10 : ℝ) < 1; norm_num,
    bmOf (n + n) (Lt + 1) K A, rOf (gainRg (n + n) (Lt + 1) ⟨K, x, u⟩ A bv), hBq, hself, g, hb,
    ?_, ?_⟩, ?_⟩
  · intro p hp y hy s hlo hhi Cm hCm
    obtain ⟨σ'', hσ'', hJA, hRB⟩ := hpt p hp y hy s hlo hhi Cm hCm
    exact encl_bounds hσ'' K x u lo hi hJA hRB
  · rcases hv with hax | hrot
    · left
      obtain ⟨e1, e2, e3, e4⟩ := hfx K x u
      rw [e1, e2, e3, e4]
      exact pmAxisOk_sound hax
    · right
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrot
      obtain ⟨hab, hm⟩ := hrot
      split at hm
      · exact absurd hm (by simp)
      rename_i y v hyv
      obtain ⟨-, hl', hpos', hrows'⟩ := pmEncl_spec hyv
      set ab := rotPair n g.val (-1) x
      obtain ⟨hBq', hself'⟩ := encl_rows (Lt := Lt) K y v lo hi A (rotB n ab.1 ab.2 bv) hl' hrows'
      refine ⟨(ab.1 : ℝ), (ab.2 : ℝ), encCert K y v lo hi,
        rOf (gainRg (n + n) (Lt + 1) ⟨K, y, v⟩ A (rotB n ab.1 ab.2 bv)),
        by exact_mod_cast (show 0 < ab.1 ^ 2 + ab.2 ^ 2 by nlinarith [hab]),
        gainW_pos (n := n + n) ⟨K, y, v⟩ hpos', by show (9 / 10 : ℝ) < 1; norm_num, hBq', hself',
        ?_, ?_⟩
      · obtain ⟨e1, e2, e3, e4⟩ := hfx K y v
        rw [e1, e2, e3, e4]
        exact pmRotOk_sound hm
      · intro p hp y' hy' s hlo hhi Cm hCm
        obtain ⟨σ'', hσ'', hJA, hRB⟩ := hpt p hp y' hy' s hlo hhi Cm hCm
        exact encl_bounds hσ'' K y v lo hi hJA (rotB_rok hRB ab.1 ab.2)
  · intro hugf
    subst hugf
    have hu' : ugfOk n g.val (-1) x u = true := by simpa using hu
    obtain ⟨e1, e2, e3, e4⟩ := hfx K x u
    rw [e1, e2, e3, e4]
    exact ugfOk_sound hu0 hu1 hu'

/-- An `ω` slice `[wa, wb]` of the S3 check (`sliceA2`, `sliceB`). -/
theorem pmOmegaSlice_sound {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData}
    (hL : LeafOK N B L) {dev : String} {g : Fin n} (hb : N.brkGate dev = some g)
    {Cc Cr : List (List ℚ)} {Ccr Crr : Matrix (Fin n) (Fin n) ℝ}
    (hCc : ∀ i k : Fin n, (((Cc.getD i.val []).getD k.val 0 : ℚ) : ℝ) = Ccr i k)
    (hCr : ∀ i k : Fin n, (((Cr.getD i.val []).getD k.val 0 : ℚ) : ℝ) = Crr i k)
    {wa wb : ℕ} (hab : wa < wb) (t : ℚ) (ugf : Bool)
    (h : pmSliceOk n (tubeLt N) g.val (-1) t ugf
      (sliceA2 n (tubeLt N) (brkJac N dev g.val B L) Cc Cr wa wb)
      (sliceB (tubeLt N) (brkR N dev g.val B L)) = true) :
    let Fc := pmCert n (tubeLt N) (sliceA2 n (tubeLt N) (brkJac N dev g.val B L) Cc Cr wa wb)
      (sliceB (tubeLt N) (brkR N dev g.val B L)) wa wb
    PMSliceSem2 N dev (ibox (7 + nx) B).toBox (leafCert N B L) t .omega Fc Ccr Crr ∧
      (ugf = true → 1 ≤ magLo (-Fc.xt (reIx g) - Fc.w (reIx g)) (-Fc.xt (reIx g) + Fc.w (reIx g)) ^ 2 +
        magLo (-Fc.xt (imIx g) - Fc.w (imIx g)) (-Fc.xt (imIx g) + Fc.w (imIx g)) ^ 2) := by
  intro Fc
  refine pmSliceOk_sound hb t ugf .omega wa wb _ _ (fun p hp y hy ω hlo hhi Cm hCm => ?_) h
  set Lt := tubeLt N
  obtain ⟨σ', hσ', -, hJ, hP⟩ := brkJac_encl hL hp hy dev g
  have hRk := extR_ok hP (Fin.last nx) (lamExt_breakAt_last N dev)
  set wc : ℚ := ((wa + wb : ℕ) : ℚ) / 2
  set wr : ℚ := ((wb - wa : ℕ) : ℚ) / 2
  have hwr : (0 : ℝ) < (wr : ℝ) := by
    simp only [wr]; push_cast
    have : (wa : ℝ) < wb := by exact_mod_cast hab
    rw [Nat.cast_sub hab.le]; linarith
  set ε : ℝ := (ω - (wc : ℝ)) / (wr : ℝ)
  have hε1 : |ε| ≤ 1 := by
    rw [abs_le, le_div_iff₀ hwr, div_le_iff₀ hwr]
    simp only [wc, wr]; push_cast; rw [Nat.cast_sub hab.le]
    constructor <;> linarith
  set σ'' := Function.update σ' Lt ε
  have hσ'' : Val σ'' := by
    intro i
    by_cases hi : i = Lt
    · subst hi; simp [σ'', hε1]
    · simp [σ'', hi, hσ' i]
  have hag : ∀ i < Lt, σ'' i = σ' i := fun i hi => by simp [σ'', hi.ne]
  have hσL : σ'' Lt = ε := Function.update_self Lt ε σ'
  exact ⟨σ'', hσ'', sliceA2_jok hJ hCc hCr hCm wa wb hab ω hag hσL (by rw [hσL]; exact hε1),
    sliceB_rok hRk hag⟩

/-- `10¹⁵` as a real (`muScale`). -/
theorem muScale_cast : ((muScale : ℕ) : ℝ) = 10 ^ 15 := by simp [muScale]; norm_num

/-- A `μ` slice `[ma, mb]·10⁻¹⁵` s of the S3 check (`muA2`, `muB`). -/
theorem pmMuSlice_sound {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData}
    (hL : LeafOK N B L) {dev : String} {g : Fin n} (hb : N.brkGate dev = some g)
    {Cc Cr : List (List ℚ)} {Ccr Crr : Matrix (Fin n) (Fin n) ℝ}
    (hCc : ∀ i k : Fin n, (((Cc.getD i.val []).getD k.val 0 : ℚ) : ℝ) = Ccr i k)
    (hCr : ∀ i k : Fin n, (((Cr.getD i.val []).getD k.val 0 : ℚ) : ℝ) = Crr i k)
    {ma mb : ℕ} (hab : ma < mb) (t : ℚ)
    (h : pmSliceOk n (tubeLt N) g.val (-1) t false
      (muA2 n (tubeLt N) (brkJac N dev g.val B L) Cc Cr ma mb)
      (muB n (tubeLt N) (brkR N dev g.val B L) ma mb) = true) :
    PMSliceSem2 N dev (ibox (7 + nx) B).toBox (leafCert N B L) t .mu
      (pmCert n (tubeLt N) (muA2 n (tubeLt N) (brkJac N dev g.val B L) Cc Cr ma mb)
        (muB n (tubeLt N) (brkR N dev g.val B L) ma mb) ((ma : ℝ) / 10 ^ 15) ((mb : ℝ) / 10 ^ 15))
      Ccr Crr := by
  refine (pmSliceOk_sound hb t false .mu _ _ _ _ (fun p hp y hy μ hlo hhi Cm hCm => ?_) h).1
  set Lt := tubeLt N
  obtain ⟨σ', hσ', -, hJ, hP⟩ := brkJac_encl hL hp hy dev g
  have hRk := extR_ok hP (Fin.last nx) (lamExt_breakAt_last N dev)
  set mc : ℚ := ((ma + mb : ℕ) : ℚ) / (2 * muScale)
  set mr : ℚ := ((mb - ma : ℕ) : ℚ) / (2 * muScale)
  have hmr : (0 : ℝ) < (mr : ℝ) := by
    simp only [mr]; push_cast; rw [muScale_cast, Nat.cast_sub hab.le]
    have : (ma : ℝ) < mb := by exact_mod_cast hab
    apply div_pos <;> linarith
  set ε : ℝ := (μ - (mc : ℝ)) / (mr : ℝ)
  have hε1 : |ε| ≤ 1 := by
    rw [abs_le, le_div_iff₀ hmr, div_le_iff₀ hmr]
    simp only [mc, mr]; push_cast; rw [muScale_cast, Nat.cast_sub hab.le]
    constructor
    · have : (ma : ℝ) / 10 ^ 15 ≤ μ := hlo
      rw [div_le_iff₀ (by norm_num)] at this
      field_simp; linarith
    · have : μ ≤ (mb : ℝ) / 10 ^ 15 := hhi
      rw [le_div_iff₀ (by norm_num)] at this
      field_simp; linarith
  set σ'' := Function.update σ' Lt ε
  have hσ'' : Val σ'' := by
    intro i
    by_cases hi : i = Lt
    · subst hi; simp [σ'', hε1]
    · simp [σ'', hi, hσ' i]
  have hag : ∀ i < Lt, σ'' i = σ' i := fun i hi => by simp [σ'', hi.ne]
  have hσL : σ'' Lt = ε := Function.update_self Lt ε σ'
  have hεμ : (mc : ℝ) + (mr : ℝ) * σ'' Lt = μ := by
    rw [hσL]; simp only [ε]; field_simp; ring
  exact ⟨σ'', hσ'', muA2_jok hJ hCc hCr hCm ma mb hab μ hσ'' hag hεμ, muB_rok hRk ma mb μ hσ'' hag hεμ⟩

/-! ## The slice lists -/

theorem omegaPass2_all {n Lt o : ℕ} {σ : ℤ} {P : PMSpec} {M : List (ℕ × ℕ × NetCheck.Form)}
    {r : List (ℕ × NetCheck.Form)} {Cc Cr : List (List ℚ)} :
    ∀ (p : ℕ) (ws : List ℕ), omegaPass2 n Lt o σ P M r Cc Cr p ws = true →
      ∀ pr ∈ slicePairs p ws, pmSliceOk n Lt o σ P.t
        (match P.f with | some f => inUgfPrefix f pr.1 | none => false)
        (sliceA2 n Lt M Cc Cr pr.1 pr.2) (sliceB Lt r) = true
  | _, [], _, pr, hpr => by simp [slicePairs] at hpr
  | p, w :: ws, h, pr, hpr => by
    simp only [omegaPass2, Bool.and_eq_true] at h
    simp only [slicePairs, List.mem_cons] at hpr
    rcases hpr with rfl | hpr
    · exact h.1
    · exact omegaPass2_all w ws h.2 pr hpr

theorem muPass2_all {n Lt o : ℕ} {σ : ℤ} {t : ℚ} {M : List (ℕ × ℕ × NetCheck.Form)}
    {r : List (ℕ × NetCheck.Form)} {Cc Cr : List (List ℚ)} :
    ∀ (p : ℕ) (ws : List ℕ), muPass2 n Lt o σ t M r Cc Cr p ws = true →
      ∀ pr ∈ slicePairs p ws, pmSliceOk n Lt o σ t false
        (muA2 n Lt M Cc Cr pr.1 pr.2) (muB n Lt r pr.1 pr.2) = true
  | _, [], _, pr, hpr => by simp [slicePairs] at hpr
  | p, w :: ws, h, pr, hpr => by
    simp only [muPass2, Bool.and_eq_true] at h
    simp only [slicePairs, List.mem_cons] at hpr
    rcases hpr with rfl | hpr
    · exact h.1
    · exact muPass2_all w ws h.2 pr hpr

theorem risingFrom_lt_last : ∀ (p w : ℕ) (ws : List ℕ), risingFrom p (w :: ws) = true →
    p < (w :: ws).getLast (List.cons_ne_nil _ _)
  | p, w, [], h => by
    simp only [risingFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa using h.1
  | p, w, w' :: ws, h => by
    simp only [risingFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    have h2 : risingFrom w (w' :: ws) = true := by
      simp only [risingFrom, Bool.and_eq_true, decide_eq_true_eq] at h ⊢; exact h.2
    have := risingFrom_lt_last w w' ws h2
    simp only [List.getLast_cons_cons] at this ⊢
    omega

/-- The slices chain from `p/c` to any `b ≤ ω_m/c` (`c > 0`). -/
theorem slicePairs_chain_div (c : ℝ) (hc : 0 < c) : ∀ (p : ℕ) (w : ℕ) (ws : List ℕ) (b : ℝ),
    b ≤ ((w :: ws).getLast (List.cons_ne_nil _ _) : ℝ) / c →
    SliceChain ((p : ℝ) / c)
      ((slicePairs p (w :: ws)).map fun pr => ((pr.1 : ℝ) / c, (pr.2 : ℝ) / c)) b
  | p, w, [], b, hb => ⟨le_refl _, Or.inl (by simpa using hb)⟩
  | p, w, w' :: ws, b, hb =>
    ⟨le_refl _, Or.inr (slicePairs_chain_div c hc w w' ws b (by simpa using hb))⟩

/-- `2·3.1416·f ≤ w` when `w` is not in the UGF prefix. -/
theorem not_inUgfPrefix {f : ℚ} {w : ℕ} (h : inUgfPrefix f w = false) :
    2 * (3.1416 : ℝ) * (f : ℝ) ≤ w := by
  simp only [inUgfPrefix, decide_eq_false_iff_not, not_lt] at h
  have hd : (0 : ℝ) < f.den := by exact_mod_cast f.den_pos
  have h2 : ((2 * 31416 * f.num : ℤ) : ℝ) ≤ (((w : ℤ) * 10000 * (f.den : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast h
  push_cast at h2
  rw [Rat.cast_def]
  rw [show 2 * (3.1416 : ℝ) * ((f.num : ℝ) / f.den) = (2 * 31416 * f.num) / (10000 * f.den) by
    field_simp; ring]
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The UGF-prefix slices (start in the prefix) chain from `p` to `2·3.1416·f`. -/
theorem ugfPairs_chain (f : ℚ) : ∀ (p w : ℕ) (ws : List ℕ), inUgfPrefix f p = true →
    risingFrom p (w :: ws) = true →
    2 * (3.1416 : ℝ) * (f : ℝ) ≤ ((w :: ws).getLast (List.cons_ne_nil _ _) : ℝ) →
    SliceChain (p : ℝ) (((slicePairs p (w :: ws)).filter fun pr => inUgfPrefix f pr.1).map
      fun pr => ((pr.1 : ℝ), (pr.2 : ℝ))) (2 * (3.1416 : ℝ) * (f : ℝ))
  | p, w, [], hp, _, hb => by
    simp only [slicePairs, List.filter_cons, hp, ↓reduceIte, List.filter_nil, List.map_cons,
      List.map_nil]
    exact ⟨le_refl _, Or.inl (by simpa using hb)⟩
  | p, w, w' :: ws, hp, hr, hb => by
    simp only [risingFrom, Bool.and_eq_true] at hr
    have hsp : slicePairs p (w :: w' :: ws) = (p, w) :: slicePairs w (w' :: ws) := rfl
    rw [hsp]
    simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons]
    refine ⟨le_refl _, ?_⟩
    cases hw : inUgfPrefix f w with
    | false => exact Or.inl (not_inUgfPrefix hw)
    | true =>
      have h2 : risingFrom w (w' :: ws) = true := by
        simp only [risingFrom, Bool.and_eq_true] at hr ⊢; exact hr.2
      exact Or.inr (ugfPairs_chain f w w' ws hw h2 (by simpa using hb))

/-! ## The leaf -/

theorem pmSlicesOk_spec {ws mus : List ℕ} (h : pmSlicesOk ws mus = true) :
    ∃ w ws' m mus', ws = w :: ws' ∧ mus = m :: mus' ∧ risingFrom 0 ws = true ∧
      risingFrom 0 mus = true ∧
      muScale ≤ (m :: mus').getLast (List.cons_ne_nil _ _) * (w :: ws').getLast (List.cons_ne_nil _ _) := by
  unfold pmSlicesOk at h
  cases hws : ws with
  | nil => simp [hws] at h
  | cons w ws' =>
    cases hmu : mus with
    | nil => simp [hws, hmu] at h
    | cons m mus' =>
      rw [hws, hmu, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _),
        List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨w, ws', m, mus', rfl, rfl, h.1.1, h.1.2, h.2⟩

/-- What a passing PM leaf gives: the DC and gain contracts, the `ω` and `μ` slice contracts
with their chains, and, when `P.f = some f`, UGF slice contracts chaining to `2·3.1416·f`. -/
structure PMLeafOut (N : Netlist n r nx) (dev : String) (B : Box (7 + nx)) (L : LeafCert n nx)
    (t : ℚ) (fo : Option ℚ) (Cc Cr : Matrix (Fin n) (Fin n) ℝ) where
  Sω : List (FreqCert n)
  Sμ : List (FreqCert n)
  ωe : ℝ
  μe : ℝ
  hSω : ∀ Fc ∈ Sω, PMSliceSem2 N dev B L t .omega Fc Cc Cr
  hSμ : ∀ Fc ∈ Sμ, PMSliceSem2 N dev B L t .mu Fc Cc Cr
  hωe : 0 < ωe
  hμe : 1 ≤ μe * ωe
  hcω : SliceChain 0 (Sω.map fun Fc => (Fc.lo, Fc.hi)) ωe
  hcμ : SliceChain 0 (Sμ.map fun Fc => (Fc.lo, Fc.hi)) μe
  hugf : ∀ f, fo = some f → ∃ S : List (FreqCert n),
    (∀ Fc ∈ S, FreqLeafSem2 N dev B L Fc Cc Cr) ∧
    SliceChain 0 (S.map fun Fc => (Fc.lo, Fc.hi)) (2 * (3.1416 : ℝ) * (f : ℝ))

/-- An `ω` slice that also passed the UGF test meets `FreqLeafSem2`. -/
theorem freqLeafSem2_of_pm {N : Netlist n r nx} {dev : String} {B : Box (7 + nx)}
    {L : LeafCert n nx} {t : ℚ} {Fc : FreqCert n} {Cc Cr : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin n} (hb : N.brkGate dev = some g) (h : PMSliceSem2 N dev B L t .omega Fc Cc Cr)
    (hu : 1 ≤ magLo (-Fc.xt (reIx g) - Fc.w (reIx g)) (-Fc.xt (reIx g) + Fc.w (reIx g)) ^ 2 +
        magLo (-Fc.xt (imIx g) - Fc.w (imIx g)) (-Fc.xt (imIx g) + Fc.w (imIx g)) ^ 2) :
    FreqLeafSem2 N dev B L Fc Cc Cr := by
  obtain ⟨hw, hq, Bm, R, h1, h2, g', hg', hall, -⟩ := h
  rw [hb, Option.some.injEq] at hg'
  subst hg'
  exact ⟨hw, hq, Bm, R, h1, h2, g, hb, hu, fun p hp y hy ω hlo hhi C hC => hall p hp y hy ω hlo hhi C hC⟩

theorem checkPMLeaf2_sound {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {Sp : Spec n}
    {G : GainSpec n} {P : PMSpec} {gd : GainData} {ws mus : List ℕ} {dev : String}
    (hk : G.kind = .loop dev) (hinv : G.inverting = false) (hf : ∀ f, P.f = some f → 0 < f)
    (h : checkPMLeaf2 N B L Sp G P gd ws mus = true) :
    LeafSem N Sp (ibox (7 + nx) B).toBox (leafCert N B L) ∧
      GainLeafSem N G (ibox (7 + nx) B).toBox (leafCert N B L) (GainCert.ofData gd) ∧
      Nonempty (PMLeafOut N dev (ibox (7 + nx) B).toBox (leafCert N B L) P.t P.f
        (capCc N L.regions) (capCr N L.regions)) := by
  simp only [checkPMLeaf2, pmLeafOk2, Bool.and_eq_true] at h
  obtain ⟨hg, ⟨⟨hsl, hfs⟩, hωp⟩, hμp⟩ := h
  obtain ⟨hdc, hgain⟩ := checkGLeaf_sound hg
  have hst : structureOk N B L Sp = true := by
    simp only [checkGLeaf, checkLeaf, Bool.and_eq_true] at hg; exact hg.1.1
  have hL := LeafOK.of_structureOk hst
  have hspec : gainSpecOk N G = true := by
    simp only [checkGLeaf, checkGainLeaf, Bool.and_eq_true] at hg
    exact (gainStructureOk_spec hg.2.1.1).2.2
  obtain ⟨g, hb⟩ := gainSpecOk_loop hk hspec
  have hM : gainM N G B L = brkJac N dev g.val B L := by simp only [gainM, hk, hb]
  have hR : gainR N G B L = brkR N dev g.val B L := by simp only [gainR, hk, hb]
  have hO : gainOut N G = g.val := by simp only [gainOut, hk, hb]
  have hS : gainSg G = -1 := by simp [gainSg, hk, NetCheck.gainSign, hinv]
  rw [hM, hR, hO, hS] at hωp hμp
  obtain ⟨w, ws', m, mus', rfl, rfl, hrise, hriseμ, hscale⟩ := pmSlicesOk_spec hsl
  set Lt := tubeLt N
  have hCR := capCR_ok N L.regions
  have hCc := fun i k => (hCR i k).1
  have hCr := fun i k => (hCR i k).2
  set Cc := (capCR N L.regions).1
  set Cr := (capCR N L.regions).2
  let fl : ℕ → Bool := fun a => match P.f with | some f => inUgfPrefix f a | none => false
  let cω : ℕ × ℕ → FreqCert n := fun pr =>
    pmCert n Lt (sliceA2 n Lt (brkJac N dev g.val B L) Cc Cr pr.1 pr.2)
      (sliceB Lt (brkR N dev g.val B L)) pr.1 pr.2
  let cμ : ℕ × ℕ → FreqCert n := fun pr =>
    pmCert n Lt (muA2 n Lt (brkJac N dev g.val B L) Cc Cr pr.1 pr.2)
      (muB n Lt (brkR N dev g.val B L) pr.1 pr.2) ((pr.1 : ℝ) / 10 ^ 15) ((pr.2 : ℝ) / 10 ^ 15)
  have hω1 : ∀ pr ∈ slicePairs 0 (w :: ws'), _ := fun pr hpr =>
    pmOmegaSlice_sound hL hb hCc hCr (risingFrom_lt 0 _ hrise pr hpr) P.t (fl pr.1)
      (omegaPass2_all 0 _ hωp pr hpr)
  have hwm := risingFrom_lt_last 0 w ws' hrise
  have hmm := risingFrom_lt_last 0 m mus' hriseμ
  set wm := (w :: ws').getLast (List.cons_ne_nil _ _)
  set mk := (m :: mus').getLast (List.cons_ne_nil _ _)
  refine ⟨hdc, hgain, ⟨{
    Sω := (slicePairs 0 (w :: ws')).map cω
    Sμ := (slicePairs 0 (m :: mus')).map cμ
    ωe := wm
    μe := (mk : ℝ) / 10 ^ 15
    hSω := ?_, hSμ := ?_, hωe := ?_, hμe := ?_, hcω := ?_, hcμ := ?_, hugf := ?_ }⟩⟩
  · intro Fc hFc
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hFc
    exact (hω1 pr hpr).1
  · intro Fc hFc
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hFc
    exact pmMuSlice_sound hL hb hCc hCr (risingFrom_lt 0 _ hriseμ pr hpr) P.t
      (muPass2_all 0 _ hμp pr hpr)
  · exact_mod_cast hwm
  · have : ((muScale : ℕ) : ℝ) ≤ ((mk * wm : ℕ) : ℝ) := by exact_mod_cast hscale
    rw [muScale_cast] at this
    push_cast at this
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
    linarith
  · rw [List.map_map]
    have := slicePairs_chain 0 w ws' _ (le_refl _)
    have hlo : ∀ pr, (cω pr).lo = pr.1 ∧ (cω pr).hi = pr.2 := fun pr => pmCert_lo _ _ _ _ _ _
    simpa [Function.comp_def, hlo] using this
  · rw [List.map_map]
    have := slicePairs_chain_div (10 ^ 15) (by norm_num) 0 m mus' ((mk : ℝ) / 10 ^ 15) (le_refl _)
    have hlo : ∀ pr, (cμ pr).lo = (pr.1 : ℝ) / 10 ^ 15 ∧ (cμ pr).hi = (pr.2 : ℝ) / 10 ^ 15 :=
      fun pr => pmCert_lo _ _ _ _ _ _
    simpa [Function.comp_def, hlo] using this
  · intro f hPf
    have hf0 := hf f hPf
    have hfl : ∀ a, fl a = inUgfPrefix f a := fun a => by simp only [fl, hPf]
    rw [hPf] at hfs
    obtain ⟨w0, ws0, hws, -, hend⟩ := slicesOk_spec hfs
    obtain ⟨rfl, rfl⟩ := List.cons.inj hws
    have hp0 : inUgfPrefix f 0 = true := by
      simp only [inUgfPrefix, decide_eq_true_eq]
      have : 0 < f.num := Rat.num_pos.mpr hf0
      push_cast; omega
    refine ⟨((slicePairs 0 (w :: ws')).filter fun pr => inUgfPrefix f pr.1).map cω, ?_, ?_⟩
    · intro Fc hFc
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hFc
      obtain ⟨hpr, hin⟩ := List.mem_filter.mp hpr
      have h1 := hω1 pr hpr
      exact freqLeafSem2_of_pm hb h1.1 (h1.2 (by rw [hfl]; exact hin))
    · rw [List.map_map]
      have := ugfPairs_chain f 0 w ws' hp0 hrise hend
      have hlo : ∀ pr, (cω pr).lo = pr.1 ∧ (cω pr).hi = pr.2 := fun pr => pmCert_lo _ _ _ _ _ _
      simpa [Function.comp_def, hlo] using this

/-! ## The tree, the cover and the final theorems -/

/-- Leaves of a PM tree on their boxes (as `UTree.AllLeaves`). -/
def PTree.AllLeaves {m : ℕ} (ok : IBox m → LeafData → GainData → List ℕ → List ℕ → Prop) :
    PTree → IBox m → Prop
  | .leaf d g ws mus, B => ok B d g ws mus
  | .split dim cut lo hi, B =>
      dim < m ∧ PTree.AllLeaves ok lo (B.lower dim cut) ∧ PTree.AllLeaves ok hi (B.upper dim cut)

theorem PTree.cover {m : ℕ} (ok : IBox m → LeafData → GainData → List ℕ → List ℕ → Prop)
    (tr : PTree) : ∀ (B : IBox m), PTree.AllLeaves ok tr B → ∀ x, B.toBox.Mem x →
      ∃ B' d g ws mus, ok B' d g ws mus ∧ B'.toBox.Mem x := by
  induction tr with
  | leaf d g ws mus => intro B h x hx; exact ⟨B, d, g, ws, mus, h, hx⟩
  | split dim cut l h ihl ihh =>
    intro B hB x hx
    obtain ⟨hdim, hl, hh⟩ := hB
    rcases le_total (x ⟨dim, hdim⟩) (ofFx cut) with hxt | hxt
    · refine ihl _ hl x fun k => ?_
      by_cases hk : k.val = dim
      · have hk' : k = ⟨dim, hdim⟩ := Fin.ext hk
        subst hk'
        simp only [IBox.toBox, IBox.lower]
        exact ⟨(hx _).1, hxt⟩
      · simp only [IBox.toBox, IBox.lower, hk, ↓reduceIte]
        exact hx k
    · refine ihh _ hh x fun k => ?_
      by_cases hk : k.val = dim
      · have hk' : k = ⟨dim, hdim⟩ := Fin.ext hk
        subst hk'
        simp only [IBox.toBox, IBox.upper]
        exact ⟨hxt, (hx _).2⟩
      · simp only [IBox.toBox, IBox.upper, hk, ↓reduceIte]
        exact hx k

theorem checkPTree2_allLeaves (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n) (P : PMSpec) :
    ∀ (k : ℕ) (t : PTree) (B : NetCheck.Box), checkPTree2 N Sp G P k t B = true →
      B.length = 7 + nx →
      PTree.AllLeaves (fun IB d g ws mus => checkPMLeaf2 N (boxOf IB) d Sp G P g ws mus = true) t
        (ibox (7 + nx) B)
  | _, .leaf d g ws mus, B, h, hl => by
    simp only [PTree.AllLeaves, boxOf_ibox hl]
    simpa [checkPTree2] using h
  | 0, .split _ _ _ _, _, h, _ => by simp [checkPTree2] at h
  | k + 1, .split dim cut lo hi, B, h, hl => by
    simp only [checkPTree2, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    refine ⟨hl ▸ hd, ?_, ?_⟩
    · rw [← ibox_lowerBox B dim cut hd]
      exact checkPTree2_allLeaves N Sp G P k lo _ hlo (by rw [lowerBox_length, hl])
    · rw [← ibox_upperBox B dim cut hd]
      exact checkPTree2_allLeaves N Sp G P k hi _ hhi (by rw [upperBox_length, hl])

theorem pmStructureOk2_spec {N : Netlist n r nx} {G : GainSpec n} {P : PMSpec}
    (h : pmStructureOk2 N G P = true) :
    G.inverting = false ∧ (0 : ℝ) < ((P.f.getD 1 : ℚ) : ℝ) ∧ 0 ≤ N.coxN ∧ 0 ≤ N.coxP ∧ 0 < P.t := by
  simp only [pmStructureOk2, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hinv, hf, hn, hp⟩ := ugfStructureOk2_spec h.1.1
  exact ⟨hinv, hf, hn, hp, h.1.2⟩

theorem checkPMLeaf2_leafOK {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {Sp : Spec n}
    {G : GainSpec n} {P : PMSpec} {gd : GainData} {ws mus : List ℕ}
    (h : checkPMLeaf2 N B L Sp G P gd ws mus = true) : LeafOK N B L := by
  simp only [checkPMLeaf2, checkGLeaf, checkLeaf, Bool.and_eq_true] at h
  exact LeafOK.of_structureOk h.1.1.1

/-- **The S3 PM checker is sound** (cover form): DC solution, spec, local uniqueness, gain, the
S2 phase margin, and the S2 UGF when the spec gives `f`. -/
theorem checkCoverPM2_sound_all (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (P : PMSpec) (dev : String) (hk : G.kind = .loop dev)
    (t : PTree) (h : checkCoverPM2 N R Sp G P t = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGain N G p v ∧ MeetsPM2 N p v dev P.t ∧
      ∀ f, P.f = some f → MeetsUGF2 N p v dev (f : ℝ) := by
  simp only [checkCoverPM2, Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, hst⟩, hR⟩, ht⟩ := h
  obtain ⟨hinv, hfd, hn, hcp, htp⟩ := pmStructureOk2_spec hst
  have hf : ∀ f, P.f = some f → 0 < f := fun f hPf => by
    rw [hPf, Option.getD_some] at hfd; exact_mod_cast hfd
  refine ⟨exists_in_of_rangesOk hR, fun p hp => ?_⟩
  obtain ⟨IB, d, g, ws, mus, hc, hmem⟩ := PTree.cover _ t _
    (checkPTree2_allLeaves N Sp G P _ t _ ht (rootBox_length hR)) p.toVec (rootBox_mem hR p hp)
  have hX := xNonneg_of_leaf (checkPMLeaf2_leafOK hc) hn hcp
  obtain ⟨hL, hG, ⟨O⟩⟩ := checkPMLeaf2_sound hk hinv hf hc
  rw [ibox_boxOf] at hL hG O
  -- the DC part and the gain, as in `gain_ugf2_of_leaf`
  obtain ⟨y, hy, hsol, hin, huniq⟩ := leaf_unique_in_tube N Sp _ _ hL p hmem
  obtain ⟨-, -, -, -, hrad, Bm, ρ, -, -, hall⟩ := hL
  have hty := (hall p hmem).2 y hy
  have hbox : ∀ C, CapAdm N p ((leafCert N (boxOf IB) d).centre N.T0 p + y) C →
      InCapBox (capCc N (leafCert N (boxOf IB) d).regs) (capCr N (leafCert N (boxOf IB) d).regs) C :=
    fun C hC => capAdm_box N p _ _ hty.1 C hC
  have hne := capAdm_nonempty N p ((leafCert N (boxOf IB) d).centre N.T0 p + y) hX
  refine ⟨(leafCert N (boxOf IB) d).centre N.T0 p + y, hsol, hty.2.1, fun v' hv' hnear => ?_,
    meetsGain_of_leaf N G _ _ _ hG p hmem y hy hty.1,
    meetsPM2_of_slices N dev _ _ P.t _ _ O.Sω O.Sμ O.hSω O.hSμ O.ωe O.μe O.hωe O.hμe O.hcω O.hcμ
      p hmem y hy hty.1 hbox hne htp,
    fun f hPf => ?_⟩
  · have hy' : v' - (leafCert N (boxOf IB) d).centre N.T0 p ∈ tube (leafCert N (boxOf IB) d).w := by
      refine mem_tube_of_near _ y (v' - (leafCert N (boxOf IB) d).centre N.T0 p)
        (leafCert N (boxOf IB) d).η hin fun i => ?_
      have := hnear i
      simp only [Pi.add_apply] at this
      simp only [Pi.sub_apply]
      calc |v' i - (leafCert N (boxOf IB) d).centre N.T0 p i - y i| =
            |v' i - ((leafCert N (boxOf IB) d).centre N.T0 p i + y i)| := by ring_nf
        _ ≤ ((Sp.rad i : ℚ) : ℝ) := this
        _ ≤ (leafCert N (boxOf IB) d).η * (leafCert N (boxOf IB) d).w i := hrad i
    have := huniq _ hy' (by simpa using hv')
    rw [← this]; simp
  · obtain ⟨S, hS, hch⟩ := O.hugf f hPf
    exact meetsUGF2_of_slices N dev _ _ _ _ S hS _ (f : ℝ) (by exact_mod_cast hf f hPf) hch
      (le_refl _) p hmem y hy hty.1 hbox hne

/-- **The S3 PM checker is sound**: `MeetsGain ∧ MeetsPM2`. -/
theorem checkCoverPM2_sound (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (P : PMSpec) (dev : String) (hk : G.kind = .loop dev)
    (t : PTree) (h : checkCoverPM2 N R Sp G P t = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGain N G p v ∧ MeetsPM2 N p v dev P.t := by
  obtain ⟨hne, hall⟩ := checkCoverPM2_sound_all N R Sp G P dev hk t h
  refine ⟨hne, fun p hp => ?_⟩
  obtain ⟨v, h1, h2, h3, h4, h5, -⟩ := hall p hp
  exact ⟨v, h1, h2, h3, h4, h5⟩

/-- **The S3 PM checker with `[spec.ugf]` is sound**: `MeetsGain ∧ MeetsUGF2 ∧ MeetsPM2`. -/
theorem checkCoverPMUgf2_sound (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (P : PMSpec) (f : ℚ) (hf : P.f = some f) (dev : String)
    (hk : G.kind = .loop dev) (t : PTree) (h : checkCoverPM2 N R Sp G P t = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGain N G p v ∧ MeetsUGF2 N p v dev (f : ℝ) ∧ MeetsPM2 N p v dev P.t := by
  obtain ⟨hne, hall⟩ := checkCoverPM2_sound_all N R Sp G P dev hk t h
  refine ⟨hne, fun p hp => ?_⟩
  obtain ⟨v, h1, h2, h3, h4, h5, h6⟩ := hall p hp
  exact ⟨v, h1, h2, h3, h4, h6 f hf, h5⟩

/-- **The S3 PM checker is sound** (certificate text `NC5`). -/
theorem checkPMCert2_sound (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (G : GainSpec n)
    (P : PMSpec) (dev : String) (hk : G.kind = .loop dev)
    (s : String) (h : checkPMCert2 N R Sp G P s = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGain N G p v ∧ MeetsPM2 N p v dev P.t := by
  unfold checkPMCert2 at h
  split at h
  · exact checkCoverPM2_sound N R Sp G P dev hk _ h
  · exact absurd h (by simp)

/-- **The S3 PM checker with `[spec.ugf]` is sound** (certificate text `NC5`). -/
theorem checkPMUgfCert2_sound (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (P : PMSpec) (f : ℚ) (hf : P.f = some f) (dev : String)
    (hk : G.kind = .loop dev) (s : String) (h : checkPMCert2 N R Sp G P s = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGain N G p v ∧ MeetsUGF2 N p v dev (f : ℝ) ∧ MeetsPM2 N p v dev P.t := by
  unfold checkPMCert2 at h
  split at h
  · exact checkCoverPMUgf2_sound N R Sp G P f hf dev hk _ h
  · exact absurd h (by simp)

end NetSound
