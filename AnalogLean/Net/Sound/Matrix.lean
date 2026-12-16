import Mathlib
import AnalogLean.Net.Sound.QForm
import NetCheck.Leaf

/-!
# Soundness of the matrix stages (spec §6.4–§6.6)

Linear algebra over the checker's entry lists, independent of how the entries were built:
given entries `(row, column, form, value)` of the Jacobian whose forms enclose their values at
one valuation (the shape `Assembly`'s `JOK` provides), the checker's `B2` (`boundBOf`, from
`colSum` and `bEntry`) bounds `|δ_ik − (C·J)_ik|` entrywise (`boundBOf_sound`); given entries
`(row, form, value)` of the residual (`FOK`), `ρ2` (`residualRhoOf`, from `rowSumQ` and
`rhoOf`) bounds `|(C·F)_i|` (`residualRhoOf_sound`). `contractionAt` and `selfMapAt` give
`(B·w)_i ≤ q·w_i` and `ρ_i + (B·w)_i ≤ (1 − η)·w_i` for `B = B2 / D²`, `ρ = ρ2 / D²`,
`w = w / D` (`contractionAt_sound`, `selfMapAt_sound`).
-/

namespace NetSound

open NetCheck Net

variable {n : ℕ}

/-! ## Sums over entry lists -/

/-- Exchanging the node sum with the entry sum: `Σ_l c_l·(Σ_{e at row l} v_e)` is
`Σ_e c_{row e}·v_e` when every entry's row is a node. -/
theorem sum_fin_entries {α : Type} (row : α → ℕ) (val : α → ℝ) (c : ℕ → ℝ) :
    ∀ ent : List α, (∀ e ∈ ent, row e < n) →
      ∑ l : Fin n, c l.val * (ent.map fun e => if row e = l.val then val e else 0).sum =
        (ent.map fun e => c (row e) * val e).sum
  | [], _ => by simp
  | e :: es, h => by
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
    rw [sum_fin_entries row val c es (fun e he => h e (List.mem_cons_of_mem _ he))]
    congr 1
    rw [Finset.sum_eq_single ⟨row e, h e List.mem_cons_self⟩]
    · simp
    · intro l _ hl
      have : row e ≠ l.val := fun h' => hl (Fin.ext h'.symm)
      simp [this]
    · simp

/-- `bw3 row w` is `Σ_k row[k]·w[k]` for lists of length `m`. -/
theorem bw3_eq : ∀ (row w : List ℤ), row.length = w.length →
    bw3 row w = ∑ k ∈ Finset.range row.length, row.getD k 0 * w.getD k 0
  | [], [], _ => by simp [bw3]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    have ih := bw3_eq xs ys (by simpa using h)
    simp only [bw3, List.zipWith_cons_cons, List.foldr_cons] at ih ⊢
    rw [ih, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

/-! ## §6.4 The bound B -/

section B

variable {σ : ℕ → ℝ}

/-- The column sum `colSum Ci k` over entries enclosing their values: at scale `D²` it encloses
`Σ_{e in column k} C_{i,row e}·v_e` (integers `C_{i,l}` at scale `D`, values real). -/
theorem colSum_encl (Ci : List ℤ) (k Lt : ℕ) :
    ∀ ent : List (ℕ × ℕ × NetCheck.Form × ℝ),
      (∀ e ∈ ent, Form.Encl e.2.2.1 σ e.2.2.2 ∧ Form.WF Lt e.2.2.1) →
      (colSum Ci k (NetCheck.Form.const 0 Lt) (ent.map fun e => (e.1, e.2.1, e.2.2.1))).a.length
          = Lt ∧
        |10 ^ 24 * (ent.map fun e => if e.2.1 = k then ofFx (Ci.getD e.1 0) * e.2.2.2 else 0).sum
          - (((colSum Ci k (NetCheck.Form.const 0 Lt)
                (ent.map fun e => (e.1, e.2.1, e.2.2.1))).c : ℝ) +
            lin (colSum Ci k (NetCheck.Form.const 0 Lt)
                (ent.map fun e => (e.1, e.2.1, e.2.2.1))).a σ)| ≤
          ((colSum Ci k (NetCheck.Form.const 0 Lt) (ent.map fun e => (e.1, e.2.1, e.2.2.1))).r : ℝ)
  | [], _ => by simp [colSum, NetCheck.Form.const]
  | e :: es, h => by
    obtain ⟨ihl, ih⟩ := colSum_encl Ci k Lt es (fun e he => h e (List.mem_cons_of_mem _ he))
    obtain ⟨he, hwf⟩ := h e List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, colSum]
    set rest := colSum Ci k (NetCheck.Form.const 0 Lt) (es.map fun e => (e.1, e.2.1, e.2.2.1))
    by_cases hk : e.2.1 = k
    · simp only [hk, ↓reduceIte]
      have hl : rest.a.length = (mulList (Ci.getD e.1 0) e.2.2.1.a).length := by
        simp [mulList, ihl, hwf.symm]
      refine ⟨by simp [ihl, mulList, hwf.symm], ?_⟩
      rw [lin_add _ _ _ hl, lin_mulList]
      have he' := Form.encl_iff.mp he
      set γ : ℤ := Ci.getD e.1 0
      have hγ : |(γ : ℝ) * (10 ^ 12 * e.2.2.2 - ((e.2.2.1.c : ℝ) + lin e.2.2.1.a σ))| ≤
          |(γ : ℝ)| * e.2.2.1.r := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left he' (abs_nonneg _)
      have heq : 10 ^ 24 * (ofFx γ * e.2.2.2 +
            (es.map fun e => if e.2.1 = k then ofFx (Ci.getD e.1 0) * e.2.2.2 else 0).sum) -
          (((rest.c + γ * e.2.2.1.c : ℤ) : ℝ) + (lin rest.a σ + γ * lin e.2.2.1.a σ)) =
          (10 ^ 24 * (es.map fun e => if e.2.1 = k then ofFx (Ci.getD e.1 0) * e.2.2.2 else 0).sum
            - ((rest.c : ℝ) + lin rest.a σ)) +
          (γ : ℝ) * (10 ^ 12 * e.2.2.2 - ((e.2.2.1.c : ℝ) + lin e.2.2.1.a σ)) := by
        simp only [ofFx]; push_cast; ring
      rw [heq, iabs_eq]
      push_cast
      exact (abs_add_le _ _).trans (by linarith)
    · simp only [hk, ↓reduceIte, zero_add]
      exact ⟨ihl, ih⟩

/-- One entry of `B2`: `bEntry` of the column sum bounds `|δ_ik − Σ_e C_{i,row e}·v_e/D|` at
scale `D²`. -/
theorem bEntry_sound (Ci : List ℤ) (i k Lt : ℕ) (hσ : Val σ)
    (ent : List (ℕ × ℕ × NetCheck.Form × ℝ))
    (h : ∀ e ∈ ent, Form.Encl e.2.2.1 σ e.2.2.2 ∧ Form.WF Lt e.2.2.1) :
    |(if i = k then (1 : ℝ) else 0) -
        (ent.map fun e => if e.2.1 = k then ofFx (Ci.getD e.1 0) * e.2.2.2 else 0).sum| ≤
      (bEntry i k (colSum Ci k (NetCheck.Form.const 0 Lt)
        (ent.map fun e => (e.1, e.2.1, e.2.2.1))) : ℝ) / 10 ^ 24 := by
  obtain ⟨-, hc⟩ := colSum_encl Ci k Lt ent h
  set acc := colSum Ci k (NetCheck.Form.const 0 Lt) (ent.map fun e => (e.1, e.2.1, e.2.2.1))
  set S := (ent.map fun e => if e.2.1 = k then ofFx (Ci.getD e.1 0) * e.2.2.2 else 0).sum
  have hl := abs_lin_le hσ acc.a
  have hδ : (if i = k then ((NetCheck.D : ℤ) : ℝ) * ((NetCheck.D : ℤ) : ℝ) else 0) =
      10 ^ 24 * (if i = k then (1 : ℝ) else 0) := by
    split_ifs <;> simp [D_cast]; norm_num
  have key : |10 ^ 24 * ((if i = k then (1 : ℝ) else 0) - S)| ≤ (bEntry i k acc : ℝ) := by
    simp only [bEntry, iabs_eq]
    push_cast
    rw [hδ]
    have e1 : 10 ^ 24 * ((if i = k then (1 : ℝ) else 0) - S) =
        (10 ^ 24 * (if i = k then (1 : ℝ) else 0) - acc.c) - lin acc.a σ -
          (10 ^ 24 * S - ((acc.c : ℝ) + lin acc.a σ)) := by ring
    rw [e1]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl hl)) hc)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 24)] at key
  rw [le_div_iff₀ (by norm_num)]
  linarith


theorem getD_range_map {β : Type} (f : ℕ → β) (d : β) {m i : ℕ} (hi : i < m) :
    ((List.range m).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem boundBOf_row_length (Lt : ℕ) (C : List (List ℤ)) (jac : List (ℕ × ℕ × NetCheck.Form))
    {i : ℕ} (hi : i < n) : ((boundBOf n Lt C jac).getD i []).length = n := by
  rw [boundBOf, getD_range_map _ _ hi]; simp

/-- §6.4: `B2 / D²` bounds `|δ_ik − (C·J)_ik|` entrywise, for entries `(row, column, form,
value)` whose forms enclose their values and whose rows are nodes, `J_lk` being the sum of the
values at `(l, k)` and `C_il = C[i][l] / D`. -/
theorem boundBOf_sound (hσ : Val σ) (C : List (List ℤ)) (Lt : ℕ)
    (ent : List (ℕ × ℕ × NetCheck.Form × ℝ))
    (h : ∀ e ∈ ent, e.1 < n ∧ Form.Encl e.2.2.1 σ e.2.2.2 ∧ Form.WF Lt e.2.2.1) (i k : Fin n) :
    |(if i = k then (1 : ℝ) else 0) -
        ∑ l : Fin n, ofFx ((C.getD i.val []).getD l.val 0) *
          (ent.map fun e => if e.1 = l.val ∧ e.2.1 = k.val then e.2.2.2 else 0).sum| ≤
      ((((boundBOf n Lt C (ent.map fun e => (e.1, e.2.1, e.2.2.1))).getD i.val []).getD k.val 0
        : ℤ) : ℝ) / 10 ^ 24 := by
  have hs := sum_fin_entries (n := n) (fun e : ℕ × ℕ × NetCheck.Form × ℝ => e.1)
    (fun e => if e.2.1 = k.val then e.2.2.2 else 0) (fun l => ofFx ((C.getD i.val []).getD l 0))
    ent (fun e he => (h e he).1)
  simp only [ite_and] at hs ⊢
  rw [hs]
  simp only [boundBOf, getD_range_map _ _ i.isLt, getD_range_map _ _ k.isLt]
  have := bEntry_sound (C.getD i.val []) i.val k.val Lt hσ ent (fun e he => (h e he).2)
  simp only [Fin.val_eq_val] at this
  convert this using 4
  refine List.map_congr_left (fun e _ => ?_)
  split_ifs <;> simp

end B

/-! ## §6.5 The residual bound ρ -/

section Rho

variable {σ : ℕ → ℝ}

/-- The row sum `rowSumQ Ci` over entries enclosing their values: at scale `D²` it encloses
`Σ_e C_{i,row e}·v_e`. -/
theorem rowSumQ_encl (Ci : List ℤ) (K Lt : ℕ) :
    ∀ ent : List (ℕ × NetCheck.QForm × ℝ),
      (∀ e ∈ ent, QForm.Encl K e.2.1 σ e.2.2 ∧ QForm.WF K Lt e.2.1) →
      (rowSumQ Ci ⟨0, List.replicate Lt 0, List.replicate (nbOf K) 0, 0⟩
          (ent.map fun e => (e.1, e.2.1))).a.length = Lt ∧
      (rowSumQ Ci ⟨0, List.replicate Lt 0, List.replicate (nbOf K) 0, 0⟩
          (ent.map fun e => (e.1, e.2.1))).b.length = nbOf K ∧
        |10 ^ 24 * (ent.map fun e => ofFx (Ci.getD e.1 0) * e.2.2).sum -
          (((rowSumQ Ci ⟨0, List.replicate Lt 0, List.replicate (nbOf K) 0, 0⟩
                (ent.map fun e => (e.1, e.2.1))).c : ℝ) +
            lin (rowSumQ Ci ⟨0, List.replicate Lt 0, List.replicate (nbOf K) 0, 0⟩
                (ent.map fun e => (e.1, e.2.1))).a σ +
            quad K (rowSumQ Ci ⟨0, List.replicate Lt 0, List.replicate (nbOf K) 0, 0⟩
                (ent.map fun e => (e.1, e.2.1))).b σ)| ≤
          ((rowSumQ Ci ⟨0, List.replicate Lt 0, List.replicate (nbOf K) 0, 0⟩
              (ent.map fun e => (e.1, e.2.1))).r : ℝ)
  | [], _ => by
    refine ⟨by simp [rowSumQ], by simp [rowSumQ], ?_⟩
    have : quad K (List.replicate (nbOf K) 0) σ = 0 := by
      have := quad_map (f := fun x => 0 * x) (α := 0) (fun x => by simp) K
        (List.replicate (nbOf K) 0) σ
      simpa using this
    simp [rowSumQ, this]
  | e :: es, h => by
    obtain ⟨hla, hlb, ih⟩ := rowSumQ_encl Ci K Lt es (fun e he => h e (List.mem_cons_of_mem _ he))
    obtain ⟨he, hwfa, hwfb⟩ := h e List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, rowSumQ]
    set rest := rowSumQ Ci ⟨0, List.replicate Lt 0, List.replicate (nbOf K) 0, 0⟩
      (es.map fun e => (e.1, e.2.1))
    set γ : ℤ := Ci.getD e.1 0
    have hl : rest.a.length = (mulList γ e.2.1.a).length := by simp [mulList, hla, hwfa]
    have hlb' : rest.b.length = (mulList γ e.2.1.b).length := by
      simp [mulList, hlb, hwfb, nbOf]
    refine ⟨by simp [hla, mulList, hwfa], by simp [hlb, mulList, hwfb, nbOf], ?_⟩
    rw [lin_add _ _ _ hl, lin_mulList,
      quad_zipWith (α := 1) (β := 1) (fun x y => by push_cast; ring) K _ _ σ hlb',
      show mulList γ e.2.1.b = e.2.1.b.map (fun x => γ * x) from rfl,
      quad_map (α := γ) (fun x => by push_cast; ring)]
    have he' := QForm.encl_iff.mp he
    have hγ : |(γ : ℝ) * (10 ^ 12 * e.2.2 - ((e.2.1.c : ℝ) + lin e.2.1.a σ + quad K e.2.1.b σ))| ≤
        |(γ : ℝ)| * e.2.1.r := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left he' (abs_nonneg _)
    have heq : 10 ^ 24 * (ofFx γ * e.2.2 + (es.map fun e => ofFx (Ci.getD e.1 0) * e.2.2).sum) -
        (((rest.c + γ * e.2.1.c : ℤ) : ℝ) + (lin rest.a σ + γ * lin e.2.1.a σ) +
          (1 * quad K rest.b σ + 1 * (γ * quad K e.2.1.b σ))) =
        (10 ^ 24 * (es.map fun e => ofFx (Ci.getD e.1 0) * e.2.2).sum -
          ((rest.c : ℝ) + lin rest.a σ + quad K rest.b σ)) +
        (γ : ℝ) * (10 ^ 12 * e.2.2 - ((e.2.1.c : ℝ) + lin e.2.1.a σ + quad K e.2.1.b σ)) := by
      simp only [ofFx]; push_cast; ring
    rw [heq, iabs_eq]
    push_cast
    exact (abs_add_le _ _).trans (by linarith)

/-- `rhoOf` of an accumulated row bounds the enclosed value: with the quadratic part split
into its diagonal (between `sumNeg` and `sumPos`) and off-diagonal part (spec §6.5). -/
theorem rhoOf_sound (hσ : Val σ) (K : ℕ) (acc : NetCheck.QForm) {S : ℝ}
    (h : |10 ^ 24 * S - ((acc.c : ℝ) + lin acc.a σ + quad K acc.b σ)| ≤ (acc.r : ℝ)) :
    |S| ≤ (rhoOf K acc : ℝ) / 10 ^ 24 := by
  obtain ⟨Dg, O, hq, h1, h2, h3⟩ := quad_split hσ K acc.b
  have hl := abs_lin_le hσ acc.a
  have hm : |(acc.c : ℝ) + Dg| ≤
      max |((acc.c + sumPos (splitDiag K acc.b).1 : ℤ) : ℝ)|
        |((acc.c + sumNeg (splitDiag K acc.b).1 : ℤ) : ℝ)| := by
    rw [max_comm]
    push_cast
    exact abs_le_max_abs_abs (by linarith) (by linarith)
  have key : |10 ^ 24 * S| ≤ (rhoOf K acc : ℝ) := by
    simp only [rhoOf, iabs_eq]
    push_cast at hm ⊢
    have e1 : 10 ^ 24 * S = ((acc.c : ℝ) + Dg) + lin acc.a σ + O +
        (10 ^ 24 * S - ((acc.c : ℝ) + lin acc.a σ + quad K acc.b σ)) := by rw [hq]; ring
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hm hl)) h3)) h)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 24)] at key
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-- §6.5: `ρ2 / D²` bounds `|(C·F)_i|`, for entries `(row, form, value)` whose forms enclose
their values and whose rows are nodes, `F_l` being the sum of the values in row `l`. -/
theorem residualRhoOf_sound (hσ : Val σ) (C : List (List ℤ)) (K Lt : ℕ)
    (ent : List (ℕ × NetCheck.QForm × ℝ))
    (h : ∀ e ∈ ent, e.1 < n ∧ QForm.Encl K e.2.1 σ e.2.2 ∧ QForm.WF K Lt e.2.1) (i : Fin n) :
    |∑ l : Fin n, ofFx ((C.getD i.val []).getD l.val 0) *
        (ent.map fun e => if e.1 = l.val then e.2.2 else 0).sum| ≤
      (((residualRhoOf n K Lt C (ent.map fun e => (e.1, e.2.1))).getD i.val 0 : ℤ) : ℝ) /
        10 ^ 24 := by
  rw [sum_fin_entries (n := n) (fun e : ℕ × NetCheck.QForm × ℝ => e.1) (fun e => e.2.2)
    (fun l => ofFx ((C.getD i.val []).getD l 0)) ent (fun e he => (h e he).1)]
  simp only [residualRhoOf, getD_range_map _ _ i.isLt]
  exact rhoOf_sound hσ K _
    (rowSumQ_encl (C.getD i.val []) K Lt ent (fun e he => (h e he).2)).2.2

end Rho

/-! ## §6.6 Contraction and self-map -/

theorem bw3_real {row w : List ℤ} (hr : row.length = n) (hw : w.length = n) :
    ((bw3 row w : ℤ) : ℝ) = ∑ k : Fin n, ((row.getD k.val 0 : ℤ) : ℝ) * ((w.getD k.val 0 : ℤ) : ℝ) := by
  rw [bw3_eq row w (hr.trans hw.symm), hr, ← Fin.sum_univ_eq_sum_range]
  push_cast; rfl

/-- `(B·w)_i` with `B = B2 / D²` and `w = w / D` is `bw3_i / D³`. -/
theorem Bw_eq {row w : List ℤ} (hr : row.length = n) (hw : w.length = n) :
    ∑ k : Fin n, ((row.getD k.val 0 : ℤ) : ℝ) / 10 ^ 24 * ofFx (w.getD k.val 0) =
      ((bw3 row w : ℤ) : ℝ) / 10 ^ 36 := by
  rw [bw3_real hr hw, Finset.sum_div]
  congr 1; funext k; simp only [ofFx]; ring

/-- §6.6 contraction at node `i`: `(B·w)_i ≤ q·w_i` with `q = 9/10`. -/
theorem contractionAt_sound {B2 : List (List ℤ)} {w : List ℤ} {i : ℕ}
    (hr : (B2.getD i []).length = n) (hw : w.length = n) (h : contractionAt B2 w i = true) :
    ∑ k : Fin n, (((B2.getD i []).getD k.val 0 : ℤ) : ℝ) / 10 ^ 24 * ofFx (w.getD k.val 0) ≤
      9 / 10 * ofFx (w.getD i 0) := by
  rw [Bw_eq hr hw]
  have h1 := of_decide_eq_true h
  rw [show qDen = 10 from rfl, show qNum = 9 from rfl] at h1
  have h' : ((bw3 (B2.getD i []) w * 10 : ℤ) : ℝ) ≤ ((9 * w.getD i 0 * (NetCheck.D * NetCheck.D) : ℤ) : ℝ) := by
    exact_mod_cast h1
  push_cast at h'
  rw [D_cast] at h'
  simp only [ofFx]
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

/-- §6.6 self-map at node `i`: `ρ_i + (B·w)_i ≤ (1 − η)·w_i` with `η = 1/10`, `ρ = ρ2 / D²`. -/
theorem selfMapAt_sound {B2 : List (List ℤ)} {rho w : List ℤ} {i : ℕ}
    (hr : (B2.getD i []).length = n) (hw : w.length = n) (h : selfMapAt B2 rho w i = true) :
    ((rho.getD i 0 : ℤ) : ℝ) / 10 ^ 24 +
        ∑ k : Fin n, (((B2.getD i []).getD k.val 0 : ℤ) : ℝ) / 10 ^ 24 * ofFx (w.getD k.val 0) ≤
      (1 - 1 / 10) * ofFx (w.getD i 0) := by
  rw [Bw_eq hr hw]
  have h1 := of_decide_eq_true h
  rw [show etaDen - etaNum = 9 from rfl, show etaDen = 10 from rfl] at h1
  have h' : (((rho.getD i 0 * NetCheck.D + bw3 (B2.getD i []) w) * 10 : ℤ) : ℝ) ≤
      ((9 * w.getD i 0 * (NetCheck.D * NetCheck.D) : ℤ) : ℝ) := by
    exact_mod_cast h1
  push_cast at h'
  rw [D_cast] at h'
  simp only [ofFx]
  have e : ((rho.getD i 0 : ℤ) : ℝ) / 10 ^ 24 + ((bw3 (B2.getD i []) w : ℤ) : ℝ) / 10 ^ 36 =
      (((rho.getD i 0 : ℤ) : ℝ) * 10 ^ 12 + ((bw3 (B2.getD i []) w : ℤ) : ℝ)) / 10 ^ 36 := by
    field_simp
  rw [e, div_le_iff₀ (by norm_num)]
  nlinarith


end NetSound
