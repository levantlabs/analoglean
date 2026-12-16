import AnalogLean.Net.Sound.Nonempty
import AnalogLean.Net.FreqLemmas
import NetCheck.Freq

/-!
# Soundness of the frequency checker, stage S1 (spec §13): unity-gain frequency

* §13.4 the slice system: `lift1` and `qc`/`qw` enclose (`lift1_encl`, `qc_encl`, `qw_encl`,
  `capW_encl`); the `2n` entries `sliceA` enclose `blkF J' C ω` (`sliceA_jok`) and `sliceB`
  encloses `−blkR b` (`sliceB_rok`) at the leaf's valuation extended by `ε_ω` at symbol `Lt`.
* §13.5/§13.6 the bounds: the existing `bm_bound`, `gainRg_sound`, `gainRows_sound` at size
  `n + n` with the slice's `GainData` `⟨K, x̃, u⟩` (`K`, `x̃`, `u` computed by the checker; the
  proof uses only `u`'s length and `u > 0`, both checked).
* `sliceOk_sound`: a passing slice meets `Net.FreqLeafSem`.
* `slicesOk_chain`, `slicesPass_all`: the slice list chains from `0` to `ω_m ≥ 2·3.1416·f`.
* `checkULeaf_sound`, `UTree.cover`, `checkCoverUgf_sound`, `checkUCert_sound` (non-vacuous).

The capacitance matrix the checker computes (`capC`) equals the trusted `capM` (`capC_ok`):
both read the netlist's capacitor elements and overlap fields `ovN`, `ovP`. As in
`AnalogLean/Net/Freq.lean`, the
capacitances are explicit capacitors and constant overlaps only (no Meyer or junction
capacitance); relative to a full device model the effect of the omitted capacitances is
unknown in sign.
-/

namespace NetSound

open NetCheck Net Matrix

variable {n r nx : ℕ}

/-! ## §13.2 The capacitance matrix -/

/-- The checker's `C` (exact rationals) is the trusted `capM`, entry by entry. -/
def CapOK (N : Netlist n r nx) (C : List (List ℚ)) : Prop :=
  ∀ i k : Fin n, (((C.getD i.val []).getD k.val 0 : ℚ) : ℝ) = capM N i k

theorem nodeWI_cast {r : ℕ} (a : Node n r) (i : Fin n) : ((nodeWI a i.val : ℤ) : ℝ) = nodeW a i := by
  cases a with
  | gnd => simp [nodeWI, Node.idx, nodeW]
  | rail j => simp [nodeWI, Node.idx, nodeW]
  | free j =>
    simp only [nodeWI, Node.idx, nodeW, Node.free.injEq]
    by_cases h : j = i
    · subst h; simp
    · have : j.val ≠ i.val := fun e => h (Fin.ext e)
      simp [h, this]

theorem elemCapsU_eq (N : Netlist n r nx) (e : Elem n r nx) : elemCapsU N e = elemCaps N e := by
  cases e <;> simp [elemCapsU, elemCaps, ovCaps]

theorem foldr_add_cast (L : List ℚ) :
    ((L.foldr (· + ·) 0 : ℚ) : ℝ) = (L.map (fun q : ℚ => (q : ℝ))).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

theorem capC_ok (N : Netlist n r nx) : CapOK N (capC N) := by
  intro i k
  have hcaps : capsU N = capList N := by
    simp only [capsU, capList]
    exact List.flatMap_congr fun e _ => elemCapsU_eq N e
  have hget : ((capC N).getD i.val []).getD k.val 0 = capEntry (capList N) i.val k.val := by
    simp [capC, hcaps, List.getD_eq_getElem?_getD, i.isLt, k.isLt]
  rw [hget]
  unfold capEntry
  rw [foldr_add_cast, List.map_map]
  simp only [capM]
  congr 1
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply]
  push_cast
  rw [nodeWI_cast, nodeWI_cast, nodeWI_cast, nodeWI_cast]
  ring

/-! ## §13.4 Enclosures of the slice forms -/

theorem lift1_encl {A : NetCheck.Form} {σ σ' : ℕ → ℝ} {x : ℝ} {Lt : ℕ} (hA : Form.Encl A σ x)
    (hw : Form.WF Lt A) (h : ∀ i < Lt, σ' i = σ i) :
    Form.Encl (lift1 A (Lt + 1)) σ' x ∧ Form.WF (Lt + 1) (lift1 A (Lt + 1)) := by
  unfold lift1
  exact ⟨Form.lift_none_encl_of_agree (Lt + 1) hA (fun i hi => h i (hw ▸ hi)),
    Form.lift_wf none hw (Nat.le_succ Lt)⟩

/-- `|v − q/D| ≤ r/D` for `q`, `r` of `qc v`/`qw v` (`r = 1` unless exact). -/
theorem q_err (v : ℚ) :
    |(v : ℝ) - ofFx (rnd (v.num * NetCheck.D) (v.den : ℤ)).1| ≤
      ofFx (if (rnd (v.num * NetCheck.D) (v.den : ℤ)).2 = 0 then 0 else 1) := by
  have hd : (0 : ℝ) < v.den := by exact_mod_cast v.den_pos
  have hdi : (0 : ℤ) < v.den := by exact_mod_cast v.den_pos
  have hre := rnd_real (v.num * NetCheck.D) (v.den : ℤ)
  have hle := rnd_err_le (v.num * NetCheck.D) hdi
  set q := rnd (v.num * NetCheck.D) (v.den : ℤ)
  have hv : (v : ℝ) = (v.num : ℝ) / v.den := by rw [Rat.cast_def]
  have key : |(v : ℝ) - ofFx q.1| = (q.2 : ℝ) / (v.den * 10 ^ 12) := by
    rw [hv, ofFx]
    have : (v.num : ℝ) / v.den - (q.1 : ℝ) / 10 ^ 12 =
        ((v.num * NetCheck.D : ℤ) - (q.1 : ℝ) * (v.den : ℤ)) / (v.den * 10 ^ 12) := by
      push_cast; rw [D_cast]; field_simp
    rw [this, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (v.den : ℝ) * 10 ^ 12), hre]
  rw [key]
  split_ifs with h0
  · rw [h0]; simp [ofFx]
  · simp only [ofFx, Int.cast_one]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 * q.2 : ℝ) ≤ v.den := by exact_mod_cast hle
    have h2 : (0 : ℝ) ≤ q.2 := by exact_mod_cast rnd_err_nonneg _ _
    nlinarith

theorem qc_encl (v : ℚ) (Nt : ℕ) (σ : ℕ → ℝ) : Form.Encl (qc v Nt) σ (v : ℝ) := by
  unfold Form.Encl
  simp only [qc, lin_replicate_zero, zero_div, add_zero]
  exact q_err v

theorem qc_wf (v : ℚ) (Nt : ℕ) : Form.WF Nt (qc v Nt) := by simp [Form.WF, qc]

theorem qw_encl (v : ℚ) {slot Nt : ℕ} (hs : slot < Nt) {σ : ℕ → ℝ} (h1 : |σ slot| ≤ 1) :
    Form.Encl (qw v slot Nt) σ ((v : ℝ) * σ slot) := by
  unfold Form.Encl
  simp only [qw]
  rw [lin_set _ _ _ _ (by simpa using hs)]
  have hz : (List.replicate Nt (0 : ℤ)).getD slot 0 = 0 := by
    simp [List.getD_eq_getElem?_getD, hs]
  simp only [lin_replicate_zero, hz, Int.cast_zero, sub_zero, zero_add]
  have he := q_err v
  have : (v : ℝ) * σ slot - (ofFx 0 + ((rnd (v.num * NetCheck.D) (v.den : ℤ)).1 : ℝ) *
      σ slot / 10 ^ 12) = ((v : ℝ) - ofFx (rnd (v.num * NetCheck.D) (v.den : ℤ)).1) * σ slot := by
    simp only [ofFx]; ring
  rw [this, abs_mul]
  calc _ ≤ |(v : ℝ) - ofFx (rnd (v.num * NetCheck.D) (v.den : ℤ)).1| * 1 :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact he

theorem qw_wf (v : ℚ) (slot Nt : ℕ) : Form.WF Nt (qw v slot Nt) := by simp [Form.WF, qw]

/-- The `ωC` entry `W = add(qc(wc·c), qw(wr·c))` encloses `ω·c` at any valuation with
`σ Lt = (ω − wc)/wr` (`wr > 0`, `|σ Lt| ≤ 1`). -/
theorem capW_encl (c wc wr : ℚ) (Lt : ℕ) {σ : ℕ → ℝ} {ω : ℝ} (hwr : (0 : ℝ) < wr)
    (hσ : σ Lt = (ω - wc) / wr) (h1 : |σ Lt| ≤ 1) :
    Form.Encl (NetCheck.Form.add (qc (wc * c) (Lt + 1)) (qw (wr * c) Lt (Lt + 1))) σ
        (ω * (c : ℝ)) ∧
      Form.WF (Lt + 1) (NetCheck.Form.add (qc (wc * c) (Lt + 1)) (qw (wr * c) Lt (Lt + 1))) := by
  have hl : (qc (wc * c) (Lt + 1)).a.length = (qw (wr * c) Lt (Lt + 1)).a.length := by
    simp [qc, qw]
  have h := Form.add_encl hl (qc_encl (wc * c) (Lt + 1) σ) (qw_encl (wr * c) (Nat.lt_succ_self Lt) h1)
  refine ⟨?_, Form.add_wf (qc_wf _ _) (qw_wf _ _ _)⟩
  convert h using 1
  rw [hσ]
  push_cast
  field_simp
  ring

/-! ## §13.4 The slice system encloses the block matrix -/

/-- Sum over a `flatMap` on `List.range m`, block by block. -/
theorem sum_flatMap_range_eq {α : Type} (g : α → ℝ) (f : ℕ → List α) (v : ℕ → ℝ) :
    ∀ m : ℕ, (∀ i < m, ((f i).map g).sum = v i) →
      (((List.range m).flatMap f).map g).sum = ((List.range m).map v).sum
  | 0, _ => by simp
  | m + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, List.map_append,
      List.sum_append, sum_flatMap_range_eq g f v m (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    simp [h m (Nat.lt_succ_self m)]

theorem sum_range_single (m i0 : ℕ) (hi : i0 < m) (c : ℝ) :
    ((List.range m).map (fun i => if i = i0 then c else 0)).sum = c := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases h : i0 = m
    · subst h
      have : ((List.range i0).map (fun i => if i = i0 then c else 0)).sum = 0 := by
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hy
        simp [(List.mem_range.mp hi').ne]
      simp [this]
    · rw [ih (by omega)]; simp [Ne.symm h]

/-- The `ωC` entry form of a capacitance value `c`. -/
def capW (Lt : ℕ) (wc wr c : ℚ) : NetCheck.Form :=
  NetCheck.Form.add (qc (wc * c) (Lt + 1)) (qw (wr * c) Lt (Lt + 1))

/-- The `ωC` entries of one `(i, k)` with value `c`, with their values. -/
noncomputable def capEntC (n Lt : ℕ) (wc wr : ℚ) (ω : ℝ) (i k : ℕ) (c : ℚ) :
    List (ℕ × ℕ × NetCheck.Form × ℝ) :=
  if c = 0 then []
  else [(n + i, k, capW Lt wc wr c, ω * (c : ℝ)), (i, n + k, (capW Lt wc wr c).neg, -(ω * (c : ℝ)))]

/-- The `ωC` entries with their values. -/
noncomputable def capEnt (n Lt : ℕ) (C : List (List ℚ)) (wc wr : ℚ) (ω : ℝ) (i k : ℕ) :
    List (ℕ × ℕ × NetCheck.Form × ℝ) :=
  capEntC n Lt wc wr ω i k ((C.getD i []).getD k 0)

theorem capEnt_map (n Lt : ℕ) (C : List (List ℚ)) (wc wr : ℚ) (ω : ℝ) :
    ((List.range n).flatMap fun i => (List.range n).flatMap fun k => capEnt n Lt C wc wr ω i k).map
        (fun e => (e.1, e.2.1, e.2.2.1)) = capEntries n Lt C wc wr := by
  simp only [capEntries, List.map_flatMap]
  congr 1; funext i; congr 1; funext k
  unfold capEnt capEntC capW
  split_ifs <;> rfl

/-- The value sum of the `ωC` entries of one `(i, k)` at `(a, b)`. -/
theorem capEnt_val (n Lt : ℕ) (C : List (List ℚ)) (wc wr : ℚ) (ω : ℝ) (i k a b : ℕ) :
    ((capEnt n Lt C wc wr ω i k).map (fun e => if e.1 = a ∧ e.2.1 = b then e.2.2.2 else 0)).sum =
      (if n + i = a ∧ k = b then ω * ((C.getD i []).getD k 0 : ℝ) else 0) +
        (if i = a ∧ n + k = b then -(ω * ((C.getD i []).getD k 0 : ℝ)) else 0) := by
  unfold capEnt capEntC
  by_cases hc : (C.getD i []).getD k 0 = 0
  · rw [ite_eq_left hc, hc]; simp
  · rw [ite_eq_right hc]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- A double sum over `range n × range n` of a function that is zero everywhere. -/
theorem sum2_zero (F : ℕ → ℕ → ℝ) (h : ∀ i < n, ∀ k < n, F i k = 0) :
    ((List.range n).map fun i => ((List.range n).map fun k => F i k).sum).sum = 0 := by
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hz
  exact h i (List.mem_range.mp hi) k (List.mem_range.mp hk)

/-- A double sum of a function that is `v` at `(i0, k0)` and `0` elsewhere. -/
theorem sum2_single (F : ℕ → ℕ → ℝ) (i0 k0 : ℕ) (hi0 : i0 < n) (hk0 : k0 < n) (v : ℝ)
    (h : ∀ i < n, ∀ k < n, F i k = if i = i0 ∧ k = k0 then v else 0) :
    ((List.range n).map fun i => ((List.range n).map fun k => F i k).sum).sum = v := by
  have hrow : ∀ i ∈ List.range n, ((List.range n).map fun k => F i k).sum =
      if i = i0 then v else 0 := by
    intro i hi
    have hi := List.mem_range.mp hi
    have : ∀ k ∈ List.range n, F i k = if k = k0 then (if i = i0 then v else 0) else 0 := by
      intro k hk
      rw [h i hi k (List.mem_range.mp hk)]
      by_cases h1 : i = i0 <;> by_cases h2 : k = k0 <;> simp [h1, h2]
    rw [List.map_congr_left this, sum_range_single n k0 hk0]
  rw [List.map_congr_left hrow, sum_range_single n i0 hi0]

/-- The `[[M, −ωC], [ωC, M]]` entries at `Fin (n + n)` indices, by block. -/
theorem blkF_ll (M Cm : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) (i k : Fin n) :
    blkF M Cm ω (Fin.castAdd n i) (Fin.castAdd n k) = M i k := by
  simp only [blkF, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd, blkM,
    Matrix.fromBlocks_apply₁₁]

theorem blkF_lr (M Cm : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) (i k : Fin n) :
    blkF M Cm ω (Fin.castAdd n i) (Fin.natAdd n k) = -(ω * Cm i k) := by
  simp only [blkF, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, blkM, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul]

theorem blkF_rl (M Cm : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) (i k : Fin n) :
    blkF M Cm ω (Fin.natAdd n i) (Fin.castAdd n k) = ω * Cm i k := by
  simp only [blkF, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, blkM, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply,
    smul_eq_mul]

theorem blkF_rr (M Cm : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) (i k : Fin n) :
    blkF M Cm ω (Fin.natAdd n i) (Fin.natAdd n k) = M i k := by
  simp only [blkF, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_natAdd, blkM,
    Matrix.fromBlocks_apply₂₂]

/-- **`sliceA` encloses `blkF J' C ω`.** From the `J'` entries' enclosure at `σ'` and a
valuation `σ''` agreeing below `Lt` with `σ'' Lt = (ω − wc)/wr`. -/
theorem sliceA_jok {Lt : ℕ} {σ' σ'' : ℕ → ℝ} {M : List (ℕ × ℕ × NetCheck.Form)}
    {Mv : Matrix (Fin n) (Fin n) ℝ} (hJ : JOK Lt σ' M Mv) {N : Netlist n r nx}
    {C : List (List ℚ)} (hC : CapOK N C) (wa wb : ℕ) (hab : wa < wb) (ω : ℝ)
    (hag : ∀ i < Lt, σ'' i = σ' i)
    (hε : σ'' Lt = (ω - (((((wa + wb : ℕ) : ℚ) / 2 : ℚ)) : ℝ)) / (((((wb - wa : ℕ) : ℚ) / 2 : ℚ)) : ℝ))
    (h1 : |σ'' Lt| ≤ 1) :
    JOK (n := n + n) (Lt + 1) σ'' (sliceA n Lt M C wa wb) (blkF Mv (capM N) ω) := by
  obtain ⟨ent, hmap, hent, hsum⟩ := hJ
  set wc : ℚ := ((wa + wb : ℕ) : ℚ) / 2
  set wr : ℚ := ((wb - wa : ℕ) : ℚ) / 2
  have hwr : (0 : ℝ) < (wr : ℝ) := by
    simp only [wr]; push_cast
    have : (wa : ℝ) < wb := by exact_mod_cast hab
    rw [Nat.cast_sub hab.le]; linarith
  let e1 := ent.map fun e => (e.1, e.2.1, lift1 e.2.2.1 (Lt + 1), e.2.2.2)
  let e2 := ent.map fun e => (n + e.1, n + e.2.1, lift1 e.2.2.1 (Lt + 1), e.2.2.2)
  let e3 := (List.range n).flatMap fun i => (List.range n).flatMap fun k =>
    capEnt n Lt C wc wr ω i k
  refine ⟨e1 ++ e2 ++ e3, ?_, ?_, ?_⟩
  · simp only [sliceA, List.map_append, e1, e2, e3, List.map_map, ← hmap]
    rw [capEnt_map]
    rfl
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
        obtain ⟨hi, hk, hE, hW⟩ := hent e0 he0
        exact ⟨by simp only; omega, by simp only; omega, lift1_encl hE hW hag⟩
      · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
        obtain ⟨hi, hk, hE, hW⟩ := hent e0 he0
        exact ⟨by simp only; omega, by simp only; omega, lift1_encl hE hW hag⟩
    · obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp he
      obtain ⟨k, hk, he⟩ := List.mem_flatMap.mp he
      have hi := List.mem_range.mp hi
      have hk := List.mem_range.mp hk
      unfold capEnt capEntC at he
      split_ifs at he with hc
      · simp at he
      · have hW := capW_encl ((C.getD i []).getD k 0) wc wr Lt hwr hε h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨by simp only; omega, by simp only; omega, hW⟩
        · exact ⟨by simp only; omega, by simp only; omega, Form.neg_encl hW.1, Form.neg_wf hW.2⟩
  · intro I K
    have hz : ∀ (P : ℕ × ℕ × NetCheck.Form × ℝ → Prop) [DecidablePred P],
        (∀ e ∈ ent, ¬ P e) → (ent.map fun e => if P e then e.2.2.2 else 0).sum = 0 := by
      intro P _ hP
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      simp [hP e he]
    have hsplit : ∀ a b : ℕ,
        ((e1 ++ e2 ++ e3).map fun e => if e.1 = a ∧ e.2.1 = b then e.2.2.2 else 0).sum =
          (ent.map fun e => if e.1 = a ∧ e.2.1 = b then e.2.2.2 else 0).sum +
          (ent.map fun e => if n + e.1 = a ∧ n + e.2.1 = b then e.2.2.2 else 0).sum +
          ((List.range n).map fun i => ((List.range n).map fun k =>
            (if n + i = a ∧ k = b then ω * ((C.getD i []).getD k 0 : ℝ) else 0) +
            (if i = a ∧ n + k = b then -(ω * ((C.getD i []).getD k 0 : ℝ)) else 0)).sum).sum := by
      intro a b
      simp only [List.map_append, List.sum_append, e1, e2, e3, List.map_map]
      congr 1
      refine sum_flatMap_range_eq _ _ _ n fun i _ => ?_
      refine sum_flatMap_range_eq _ _ _ n fun k _ => ?_
      exact capEnt_val n Lt C wc wr ω i k a b
    rw [hsplit]
    induction I using Fin.addCases with
    | left i =>
      induction K using Fin.addCases with
      | left k =>
        simp only [Fin.val_castAdd]
        rw [blkF_ll, hz (fun e => n + e.1 = i.val ∧ n + e.2.1 = k.val) (fun e _ h => by omega),
          sum2_zero _ (fun i' _ k' _ => by
            rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]), hsum i k]
        ring
      | right k =>
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        rw [blkF_lr, hz (fun e => e.1 = i.val ∧ e.2.1 = n + k.val) (fun e he h => by
            have := (hent e he).2.1; omega),
          hz (fun e => n + e.1 = i.val ∧ n + e.2.1 = n + k.val) (fun e _ h => by omega),
          sum2_single _ i.val k.val i.isLt k.isLt (-(ω * ((C.getD i.val []).getD k.val 0 : ℝ)))
            (fun i' _ k' _ => by
              rw [ite_eq_right (by omega)]
              by_cases h : i' = i.val ∧ k' = k.val
              · obtain ⟨rfl, rfl⟩ := h; rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩]; ring
              · rw [ite_eq_right (by omega), ite_eq_right h]; ring),
          hC i k]
        ring
    | right i =>
      induction K using Fin.addCases with
      | left k =>
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        rw [blkF_rl, hz (fun e => e.1 = n + i.val ∧ e.2.1 = k.val) (fun e he h => by
            have := (hent e he).1; omega),
          hz (fun e => n + e.1 = n + i.val ∧ n + e.2.1 = k.val) (fun e _ h => by omega),
          sum2_single _ i.val k.val i.isLt k.isLt (ω * ((C.getD i.val []).getD k.val 0 : ℝ))
            (fun i' _ k' _ => by
              rw [ite_eq_right (show ¬(i' = n + i.val ∧ n + k' = k.val) by omega)]
              by_cases h : i' = i.val ∧ k' = k.val
              · obtain ⟨rfl, rfl⟩ := h; rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩]; ring
              · rw [ite_eq_right (by omega), ite_eq_right h]; ring),
          hC i k]
        ring
      | right k =>
        simp only [Fin.val_natAdd]
        rw [blkF_rr, hz (fun e => e.1 = n + i.val ∧ e.2.1 = n + k.val) (fun e he h => by
            have := (hent e he).1; omega),
          sum2_zero _ (fun i' _ k' _ => by
            rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero])]
        have hsh : (ent.map fun e => if n + e.1 = n + i.val ∧ n + e.2.1 = n + k.val then e.2.2.2
            else 0) = (ent.map fun e => if e.1 = i.val ∧ e.2.1 = k.val then e.2.2.2 else 0) := by
          apply List.map_congr_left
          intro e _
          congr 1
          apply propext; omega
        rw [hsh, hsum i k]
        ring

/-- **`sliceB` encloses `−blkR b`** from the `r` entries' enclosure of `−b`. -/
theorem sliceB_rok {Lt : ℕ} {σ' σ'' : ℕ → ℝ} {R : List (ℕ × NetCheck.Form)} {b : Fin n → ℝ}
    (hR : ROK Lt σ' R (fun i => -b i)) (hag : ∀ i < Lt, σ'' i = σ' i) :
    ROK (n := n + n) (Lt + 1) σ'' (sliceB Lt R) (fun I => -blkR b I) := by
  obtain ⟨ent, hmap, hent, hsum⟩ := hR
  refine ⟨ent.map fun e => (e.1, lift1 e.2.1 (Lt + 1), e.2.2), ?_, fun e he => ?_, fun I => ?_⟩
  · simp only [sliceB, ← hmap, List.map_map]; rfl
  · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    obtain ⟨hi, hE, hW⟩ := hent e0 he0
    exact ⟨by omega, lift1_encl hE hW hag⟩
  · simp only [List.map_map]
    induction I using Fin.addCases with
    | left i =>
      simp only [blkR, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
      have h := hsum i
      simp only at h
      rw [← h]
      rfl
    | right i =>
      simp only [blkR, Function.comp_apply, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr,
        Pi.zero_apply, neg_zero]
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      have := (hent e he).1
      simp only [Function.comp_apply, Fin.val_natAdd]
      rw [ite_eq_right (by omega)]

/-! ## §13.6 `|T|² ≥ 1` -/

theorem magLo_scale (a b : ℝ) : magLo (a / 10 ^ 12) (b / 10 ^ 12) = magLo a b / 10 ^ 12 := by
  have hD : (0 : ℝ) < 10 ^ 12 := by norm_num
  unfold magLo
  by_cases h1 : 0 < a
  · rw [ite_eq_left (div_pos h1 hD), ite_eq_left h1]
  · rw [ite_eq_right (fun h => h1 ((div_pos_iff_of_pos_right hD).mp h)), ite_eq_right h1]
    by_cases h2 : b < 0
    · rw [ite_eq_left (div_neg_of_neg_of_pos h2 hD), ite_eq_left h2, neg_div]
    · rw [ite_eq_right (fun h => h2 (by
          have := (div_neg_iff.mp h); rcases this with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith)), ite_eq_right h2]
      simp

theorem dist0_eq (c w : ℤ) (hw : 0 ≤ w) : ((dist0 c w : ℤ) : ℝ) = magLo (c - w) (c + w) := by
  unfold dist0 magLo
  by_cases h1 : 0 < (c : ℝ) - w
  · have h1' : 0 < c - w := by exact_mod_cast h1
    rw [ite_eq_right (by omega), ite_eq_left h1]
    simp only [iabs_eq]
    rw [abs_of_pos h1', abs_of_pos (by omega), min_eq_left (by omega)]
    push_cast; ring
  · rw [ite_eq_right h1]
    by_cases h2 : (c : ℝ) + w < 0
    · have h2' : c + w < 0 := by exact_mod_cast h2
      rw [ite_eq_right (by omega), ite_eq_left h2]
      simp only [iabs_eq]
      rw [abs_of_neg (by omega), abs_of_neg h2', min_eq_right (by omega)]
      push_cast; ring
    · rw [ite_eq_right h2]
      have : c - w ≤ 0 ∧ 0 ≤ c + w := by
        constructor
        · by_contra h; exact h1 (by exact_mod_cast (show (0 : ℤ) < c - w by omega))
        · by_contra h; exact h2 (by exact_mod_cast (show c + w < 0 by omega))
      rw [ite_eq_left this]; simp

/-- `ugfOk` gives the `|T|² ≥ 1` condition of `FreqLeafSem` for `σ = −1`. -/
theorem ugfOk_sound {g : ℕ} {x u : List ℤ} (hu0 : 0 ≤ u.getD g 0) (hu1 : 0 ≤ u.getD (n + g) 0)
    (h : ugfOk n g (-1) x u = true) :
    1 ≤ magLo (-ofFx (x.getD g 0) - ofFx (u.getD g 0)) (-ofFx (x.getD g 0) + ofFx (u.getD g 0)) ^ 2 +
      magLo (-ofFx (x.getD (n + g) 0) - ofFx (u.getD (n + g) 0))
        (-ofFx (x.getD (n + g) 0) + ofFx (u.getD (n + g) 0)) ^ 2 := by
  simp only [ugfOk, decide_eq_true_eq] at h
  have hr := dist0_eq (-1 * x.getD g 0) (u.getD g 0) hu0
  have hi := dist0_eq (-1 * x.getD (n + g) 0) (u.getD (n + g) 0) hu1
  have e1 : -ofFx (x.getD g 0) - ofFx (u.getD g 0) = ((-1 * x.getD g 0 : ℤ) - (u.getD g 0 : ℤ) : ℝ) / 10 ^ 12 := by
    simp only [ofFx]; push_cast; ring
  have e2 : -ofFx (x.getD g 0) + ofFx (u.getD g 0) = ((-1 * x.getD g 0 : ℤ) + (u.getD g 0 : ℤ) : ℝ) / 10 ^ 12 := by
    simp only [ofFx]; push_cast; ring
  have e3 : -ofFx (x.getD (n + g) 0) - ofFx (u.getD (n + g) 0) =
      ((-1 * x.getD (n + g) 0 : ℤ) - (u.getD (n + g) 0 : ℤ) : ℝ) / 10 ^ 12 := by
    simp only [ofFx]; push_cast; ring
  have e4 : -ofFx (x.getD (n + g) 0) + ofFx (u.getD (n + g) 0) =
      ((-1 * x.getD (n + g) 0 : ℤ) + (u.getD (n + g) 0 : ℤ) : ℝ) / 10 ^ 12 := by
    simp only [ofFx]; push_cast; ring
  rw [e1, e2, e3, e4, magLo_scale, magLo_scale, ← hr, ← hi]
  have h' : ((NetCheck.D * NetCheck.D : ℤ) : ℝ) ≤
      ((dist0 (-1 * x.getD g 0) (u.getD g 0) * dist0 (-1 * x.getD g 0) (u.getD g 0) +
        dist0 (-1 * x.getD (n + g) 0) (u.getD (n + g) 0) *
          dist0 (-1 * x.getD (n + g) 0) (u.getD (n + g) 0) : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  rw [D_cast] at h'
  rw [div_pow, div_pow, ← add_div, le_div_iff₀ (by positivity)]
  nlinarith

/-! ## One slice -/

/-- The checker's data of one slice (`K`, `x̃`, `u`), as `GainData`; empty lists where the
checker fails. -/
def sliceData (n Lt : ℕ) (M : List (ℕ × ℕ × NetCheck.Form)) (r : List (ℕ × NetCheck.Form))
    (C : List (List ℚ)) (wa wb : ℕ) : GainData :=
  let m := n + n
  let A := sliceA n Lt M C wa wb
  let b := sliceB Lt r
  match gaussJordan m (centreMat m A) with
  | none => ⟨[], [], []⟩
  | some K =>
    let x := xTilde m K b
    match tubeU m (boundBOf m (Lt + 1) K A) (gainRg m (Lt + 1) ⟨K, x, []⟩ A b) with
    | none => ⟨K, x, []⟩
    | some u => ⟨K, x, u⟩

/-- The real slice certificate of the checker's data. -/
noncomputable def sliceCert (n Lt : ℕ) (M : List (ℕ × ℕ × NetCheck.Form))
    (r : List (ℕ × NetCheck.Form)) (C : List (List ℚ)) (wa wb : ℕ) : FreqCert n :=
  let gd := sliceData n Lt M r C wa wb
  { C := (GainCert.ofData (n := n + n) gd).C, xt := (GainCert.ofData (n := n + n) gd).xt,
    w := (GainCert.ofData (n := n + n) gd).w, q := 9 / 10, lo := wa, hi := wb }

/-- What a passing `sliceOk` gives about the slice data. -/
theorem sliceOk_spec {n Lt o : ℕ} {σ : ℤ} {M : List (ℕ × ℕ × NetCheck.Form)}
    {r : List (ℕ × NetCheck.Form)} {C : List (List ℚ)} {wa wb : ℕ}
    (h : sliceOk n Lt o σ M r C wa wb = true) :
    let gd := sliceData n Lt M r C wa wb
    let A := sliceA n Lt M C wa wb
    gd.w.length = n + n ∧ (∀ i < n + n, 0 < gd.w.getD i 0) ∧
      gainRowsOk (n + n) (boundBOf (n + n) (Lt + 1) gd.C A)
        (gainRg (n + n) (Lt + 1) gd A (sliceB Lt r)) gd.w = true ∧
      ugfOk n o σ gd.x gd.w = true := by
  intro gd A
  simp only [sliceOk] at h
  simp only [gd, sliceData]
  split at h
  · exact absurd h (by simp)
  · rename_i K hK
    rw [hK]
    simp only
    split at h
    · exact absurd h (by simp)
    · rename_i u hu
      rw [hu]
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hl, hpos⟩, hrows⟩, hugf⟩ := h
      refine ⟨hl, fun i hi => ?_, hrows, hugf⟩
      have hi' : i < u.length := hl ▸ hi
      rw [List.getD_eq_getElem _ _ hi']
      exact hpos _ (List.getElem_mem hi')

/-- **Slice soundness.** A passing slice `[wa, wb]` (`wa < wb`) of the leaf's form-1 gain system
(`brkGate dev = some g`), with the checker's `C` equal to `capM N`, meets `FreqLeafSem`. -/
theorem sliceOk_sound {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData}
    (hL : LeafOK N B L) {dev : String} {g : Fin n} (hb : N.brkGate dev = some g)
    {C : List (List ℚ)} (hC : CapOK N C) {wa wb : ℕ} (hab : wa < wb)
    (h : sliceOk n (tubeLt N) g.val (-1) (brkJac N dev g.val B L) (brkR N dev g.val B L) C wa
      wb = true) :
    FreqLeafSem N dev (ibox (7 + nx) B).toBox (leafCert N B L)
      (sliceCert n (tubeLt N) (brkJac N dev g.val B L) (brkR N dev g.val B L) C wa wb) := by
  set Lt := tubeLt N
  set M := brkJac N dev g.val B L
  set R := brkR N dev g.val B L
  set gd := sliceData n Lt M R C wa wb with hgd
  set A := sliceA n Lt M C wa wb
  obtain ⟨hwl, hwp, hrows, hugf⟩ := sliceOk_spec h
  have hrow := gainRowsOk_spec hrows
  obtain ⟨hBq, hself⟩ := gainRows_sound (n := n + n) (Lt + 1) gd A _ hwl hrow
  refine ⟨gainW_pos (n := n + n) gd hwp, by show (9 / 10 : ℝ) < 1; norm_num,
    bmOf (n + n) (Lt + 1) gd.C A, rOf (gainRg (n + n) (Lt + 1) gd A (sliceB Lt R)), hBq, hself,
    g, hb, ?_, ?_⟩
  · have hu0 : 0 ≤ gd.w.getD g.val 0 := (hwp g.val (by omega)).le
    have hu1 : 0 ≤ gd.w.getD (n + g.val) 0 := (hwp (n + g.val) (by omega)).le
    have := ugfOk_sound hu0 hu1 hugf
    simp only [sliceCert, GainCert.ofData, reIx, imIx, Fin.val_castAdd, Fin.val_natAdd]
    exact this
  · intro p hp y hy ω hlo hhi
    obtain ⟨σ', hσ', -, hJ, hP⟩ := brkJac_encl hL hp hy dev g
    have hRk := extR_ok hP (Fin.last nx) (lamExt_breakAt_last N dev)
    set wc : ℚ := ((wa + wb : ℕ) : ℚ) / 2
    set wr : ℚ := ((wb - wa : ℕ) : ℚ) / 2
    have hlo' : (wa : ℝ) ≤ ω := by simpa [sliceCert] using hlo
    have hhi' : ω ≤ (wb : ℝ) := by simpa [sliceCert] using hhi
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
    have hJA := sliceA_jok hJ hC wa wb hab ω hag hσL (by rw [hσL]; exact hε1)
    have hRB := sliceB_rok hRk hag
    refine ⟨fun i k => ?_, fun i => ?_⟩
    · exact bm_bound (n := n + n) hσ'' gd hJA i k
    · exact gainRg_sound (n := n + n) hσ'' gd hJA hRB i

/-! ## The slice list -/

/-- Consecutive pairs `(ω_k, ω_{k+1})` from `ω_0 = p`. -/
def slicePairs : ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | p, w :: ws => (p, w) :: slicePairs w ws

theorem slicesPass_all {n Lt o : ℕ} {σ : ℤ} {M : List (ℕ × ℕ × NetCheck.Form)}
    {r : List (ℕ × NetCheck.Form)} {C : List (List ℚ)} :
    ∀ (p : ℕ) (ws : List ℕ), slicesPass n Lt o σ M r C p ws = true →
      ∀ pr ∈ slicePairs p ws, sliceOk n Lt o σ M r C pr.1 pr.2 = true
  | _, [], _, pr, hpr => by simp [slicePairs] at hpr
  | p, w :: ws, h, pr, hpr => by
    simp only [slicesPass, Bool.and_eq_true] at h
    simp only [slicePairs, List.mem_cons] at hpr
    rcases hpr with rfl | hpr
    · exact h.1
    · exact slicesPass_all w ws h.2 pr hpr

theorem risingFrom_lt : ∀ (p : ℕ) (ws : List ℕ), risingFrom p ws = true →
    ∀ pr ∈ slicePairs p ws, pr.1 < pr.2
  | _, [], _, pr, hpr => by simp [slicePairs] at hpr
  | p, w :: ws, h, pr, hpr => by
    simp only [risingFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [slicePairs, List.mem_cons] at hpr
    rcases hpr with rfl | hpr
    · exact h.1
    · exact risingFrom_lt w ws h.2 pr hpr

/-- The slices chain from `p` to any `b ≤ ω_m`. -/
theorem slicePairs_chain : ∀ (p : ℕ) (w : ℕ) (ws : List ℕ) (b : ℝ),
    b ≤ ((w :: ws).getLast (List.cons_ne_nil _ _) : ℝ) →
    SliceChain (p : ℝ) ((slicePairs p (w :: ws)).map fun pr => ((pr.1 : ℝ), (pr.2 : ℝ))) b
  | p, w, [], b, hb => ⟨le_refl _, Or.inl (by simpa using hb)⟩
  | p, w, w' :: ws, b, hb =>
    ⟨le_refl _, Or.inr (slicePairs_chain w w' ws b (by simpa using hb))⟩

/-- `slicesOk` gives a nonempty list rising from `0` whose last end is `≥ 2·3.1416·f`. -/
theorem slicesOk_spec {f : ℚ} {ws : List ℕ} (h : slicesOk f ws = true) :
    ∃ w ws', ws = w :: ws' ∧ risingFrom 0 ws = true ∧
      2 * (3.1416 : ℝ) * (f : ℝ) ≤ ((w :: ws').getLast (List.cons_ne_nil _ _) : ℝ) := by
  unfold slicesOk at h
  cases hws : ws with
  | nil => simp [hws] at h
  | cons w ws' =>
    rw [hws] at h
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨w, ws', rfl, h.1, ?_⟩
    have hd : (0 : ℝ) < f.den := by exact_mod_cast f.den_pos
    have h2 : ((2 * 31416 * f.num : ℤ) : ℝ) ≤
        (((w :: ws').getLast (List.cons_ne_nil _ _) : ℕ) * 10000 * (f.den : ℤ) : ℤ) := by
      exact_mod_cast h.2
    push_cast at h2
    rw [Rat.cast_def]
    rw [show 2 * (3.1416 : ℝ) * ((f.num : ℝ) / f.den) = (2 * 31416 * f.num) / (10000 * f.den) by
      field_simp; ring]
    rw [div_le_iff₀ (by positivity)]
    linarith

/-! ## The leaf -/

/-- **UGF leaf soundness**: a passing `checkULeaf` for a form-1, non-inverting gain spec with
break `dev` gives the DC contract, the gain contract and the slice contracts of the leaf, the
slices chaining from `0` to `ω_e ≥ 2·3.1416·f`. -/
theorem checkULeaf_sound {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {Sp : Spec n}
    {G : GainSpec n} {U : UgfSpec} {gd : GainData} {ws : List ℕ} {dev : String}
    (hk : G.kind = .loop dev) (hinv : G.inverting = false) (hC : CapOK N (capC N))
    (h : checkULeaf N B L Sp G U gd ws = true) :
    LeafSem N Sp (ibox (7 + nx) B).toBox (leafCert N B L) ∧
      GainLeafSem N G (ibox (7 + nx) B).toBox (leafCert N B L) (GainCert.ofData gd) ∧
      ∃ (S : List (FreqCert n)) (ωe : ℝ),
        (∀ Fc ∈ S, FreqLeafSem N dev (ibox (7 + nx) B).toBox (leafCert N B L) Fc) ∧
        SliceChain 0 (S.map fun Fc => (Fc.lo, Fc.hi)) ωe ∧
        2 * (3.1416 : ℝ) * (U.f : ℝ) ≤ ωe := by
  simp only [checkULeaf, checkUgfLeaf, Bool.and_eq_true] at h
  obtain ⟨hg, hsl, hpass⟩ := h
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
  rw [hM, hR, hO, hS] at hpass
  obtain ⟨w, ws', rfl, hrise, hend⟩ := slicesOk_spec hsl
  set Lt := tubeLt N
  refine ⟨hdc, hgain, (slicePairs 0 (w :: ws')).map (fun pr =>
      sliceCert n Lt (brkJac N dev g.val B L) (brkR N dev g.val B L) (capC N) pr.1 pr.2),
    _, ?_, ?_, hend⟩
  · intro Fc hFc
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hFc
    exact sliceOk_sound hL hb hC (risingFrom_lt 0 _ hrise pr hpr)
      (slicesPass_all 0 _ hpass pr hpr)
  · rw [List.map_map]
    have := slicePairs_chain 0 w ws' _ (le_refl _)
    simpa [Function.comp_def, sliceCert] using this

/-! ## The tree, the cover and the final theorems -/

/-- Every leaf of a UGF tree satisfies `ok` on the integer box the tree assigns to it. -/
def UTree.AllLeaves {m : ℕ} (ok : IBox m → LeafData → GainData → List ℕ → Prop) :
    UTree → IBox m → Prop
  | .leaf d g ws, B => ok B d g ws
  | .split dim cut lo hi, B =>
      dim < m ∧ UTree.AllLeaves ok lo (B.lower dim cut) ∧ UTree.AllLeaves ok hi (B.upper dim cut)

/-- Cover: every point of the root box lies in the box of some leaf satisfying `ok`. -/
theorem UTree.cover {m : ℕ} (ok : IBox m → LeafData → GainData → List ℕ → Prop) (tr : UTree) :
    ∀ (B : IBox m), UTree.AllLeaves ok tr B → ∀ x, B.toBox.Mem x →
      ∃ B' d g ws, ok B' d g ws ∧ B'.toBox.Mem x := by
  induction tr with
  | leaf d g ws => intro B h x hx; exact ⟨B, d, g, ws, h, hx⟩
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

theorem checkUTree_allLeaves (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n) (U : UgfSpec) :
    ∀ (k : ℕ) (t : UTree) (B : NetCheck.Box), checkUTree N Sp G U k t B = true →
      B.length = 7 + nx →
      UTree.AllLeaves (fun IB d g ws => checkULeaf N (boxOf IB) d Sp G U g ws = true) t
        (ibox (7 + nx) B)
  | _, .leaf d g ws, B, h, hl => by
    simp only [UTree.AllLeaves, boxOf_ibox hl]
    simpa [checkUTree] using h
  | 0, .split _ _ _ _, _, h, _ => by simp [checkUTree] at h
  | k + 1, .split dim cut lo hi, B, h, hl => by
    simp only [checkUTree, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    refine ⟨hl ▸ hd, ?_, ?_⟩
    · rw [← ibox_lowerBox B dim cut hd]
      exact checkUTree_allLeaves N Sp G U k lo _ hlo (by rw [lowerBox_length, hl])
    · rw [← ibox_upperBox B dim cut hd]
      exact checkUTree_allLeaves N Sp G U k hi _ hhi (by rw [upperBox_length, hl])

/-- One leaf: the DC solution of `gain_of_leaf` also meets the UGF spec. -/
theorem gain_ugf_of_leaf (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n) (dev : String)
    (B : Box (7 + nx)) (L : LeafCert n nx) (Gc : GainCert n) (h : LeafSem N Sp B L)
    (hg : GainLeafSem N G B L Gc) (S : List (FreqCert n)) (hS : ∀ Fc ∈ S, FreqLeafSem N dev B L Fc)
    (ωe f : ℝ) (hf : 0 < f) (hchain : SliceChain 0 (S.map fun Fc => (Fc.lo, Fc.hi)) ωe)
    (hend : 2 * (3.1416 : ℝ) * f ≤ ωe) (p : Params nx) (hp : B.Mem p.toVec) :
    ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ ((Sp.rad i : ℚ) : ℝ)) → v' = v) ∧
      MeetsGain N G p v ∧ MeetsUGF N p v dev f := by
  obtain ⟨y, hy, hsol, hin, huniq⟩ := leaf_unique_in_tube N Sp B L h p hp
  obtain ⟨-, -, -, -, hrad, Bm, ρ, -, -, hall⟩ := h
  have hty := (hall p hp).2 y hy
  refine ⟨L.centre N.T0 p + y, hsol, hty.2.1, fun v' hv' hnear => ?_,
    meetsGain_of_leaf N G B L Gc hg p hp y hy hty.1,
    meetsUGF_of_slices N dev B L S hS ωe f hf hchain hend p hp y hy hty.1⟩
  have hy' : v' - L.centre N.T0 p ∈ tube L.w := by
    refine mem_tube_of_near L.w y (v' - L.centre N.T0 p) L.η hin fun i => ?_
    have := hnear i
    simp only [Pi.add_apply] at this
    simp only [Pi.sub_apply]
    calc |v' i - L.centre N.T0 p i - y i| = |v' i - (L.centre N.T0 p i + y i)| := by ring_nf
      _ ≤ ((Sp.rad i : ℚ) : ℝ) := this
      _ ≤ L.η * L.w i := hrad i
  have := huniq _ hy' (by simpa using hv')
  rw [← this]; simp

theorem ugfStructureOk_spec {N : Netlist n r nx} {G : GainSpec n} {U : UgfSpec}
    (h : ugfStructureOk N G U = true) : G.inverting = false ∧ (0 : ℝ) < (U.f : ℝ) := by
  simp only [ugfStructureOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1.1.1.2, by exact_mod_cast h.1.1.1.1.1.2⟩

/-- **The UGF checker is sound** (cover form). -/
theorem checkCoverUgf_sound (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (G : GainSpec n)
    (U : UgfSpec) (dev : String) (hk : G.kind = .loop dev)
    (t : UTree) (h : checkCoverUgf N R Sp G U t = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGain N G p v ∧ MeetsUGF N p v dev (U.f : ℝ) := by
  simp only [checkCoverUgf, Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, hst⟩, hR⟩, ht⟩ := h
  obtain ⟨hinv, hf⟩ := ugfStructureOk_spec hst
  refine ⟨exists_in_of_rangesOk hR, fun p hp => ?_⟩
  obtain ⟨IB, d, g, ws, hc, hmem⟩ := UTree.cover _ t _
    (checkUTree_allLeaves N Sp G U _ t _ ht (rootBox_length hR)) p.toVec (rootBox_mem hR p hp)
  obtain ⟨hL, hG, S, ωe, hS, hch, hend⟩ := checkULeaf_sound hk hinv (capC_ok N) hc
  rw [ibox_boxOf] at hL hG hS
  exact gain_ugf_of_leaf N Sp G dev IB.toBox _ _ hL hG S hS ωe _ hf hch hend p hmem

/-- **The UGF checker is sound** (certificate text `NC4`). -/
theorem checkUCert_sound (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (G : GainSpec n)
    (U : UgfSpec) (dev : String) (hk : G.kind = .loop dev)
    (s : String) (h : checkUCert N R Sp G U s = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGain N G p v ∧ MeetsUGF N p v dev (U.f : ℝ) := by
  unfold checkUCert at h
  split at h
  · exact checkCoverUgf_sound N R Sp G U dev hk _ h
  · exact absurd h (by simp)

end NetSound
