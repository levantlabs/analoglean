import AnalogLean.Net.Sound.Form
import NetCheck.QForm

/-!
# Soundness of the checker's quadratic forms (spec §3.8)

**Quadratic sum.** `quad K b σ` is the degree-2 part of a quadratic form over `K` product
symbols, read in the order of the spec: `b = [b(0,0), b(0,1), …, b(0,K−1), b(1,1), …,
b(K−1,K−1)]` and `quad K b σ = Σ_{s ≤ t < K} b(s,t)·σ_s·σ_t` (a diagonal entry multiplies
`σ_s²`, an off-diagonal one `σ_s·σ_t`). It is defined row by row: row 0 is
`b(0,0)·σ₀² + σ₀·Σ_{t ≥ 1} b(0,t)·σ_t`, and the remaining rows are the triangle over the
symbols `1, …, K−1`. Entries beyond the triangle are ignored.

**Enclosure.** `QForm.Encl K Q σ x`:
`|x − (ofFx Q.c + (lin Q.a σ + quad K Q.b σ) / 10^12)| ≤ ofFx Q.r`, i.e.
`x = c + Σ a[s]·σ_s + Σ_{s≤t<K} b(s,t)·σ_s·σ_t + e`, `|e| ≤ r`, all through `ofFx`.

**Operations.** `QForm.op_encl` for `ofForm`, `add`, `sub`, `neg`, `addConst`, `scale`, `mul`
(a square is `mul K A A`), `lift`; `QForm.lo_le`/`QForm.le_hi` for `bounds` (squares ranged in
`[0, 1]`).

**Sum library.** `quad_zipWith`, `quad_map` (linearity), `abs_quad_le`
(`|quad K b σ| ≤ Σ|b|`), `quad_split` (diagonal part in `[Σ min(b_ss,0), Σ max(b_ss,0)]`,
off-diagonal part bounded by `Σ|b(s,t)|`, both as `splitDiag` computes them), `quad_prodTri`
(the product triangle of two linear sums), `quad_roundList`, `quad_congr` (only symbols below
`K` are read).
-/

namespace NetSound

open NetCheck Net

/-! ## The quadratic sum -/

/-- `quad K b σ = Σ_{s ≤ t < K} b(s,t)·σ_s·σ_t` with `b` in the row order of spec §3.8. -/
noncomputable def quad : ℕ → List ℤ → (ℕ → ℝ) → ℝ
  | 0, _, _ => 0
  | _ + 1, [], _ => 0
  | k + 1, x :: rest, σ =>
    (x : ℝ) * σ 0 ^ 2 + σ 0 * lin (rest.take k) (fun i => σ (i + 1)) +
      quad k (rest.drop k) (fun i => σ (i + 1))

@[simp] theorem quad_zero (b : List ℤ) (σ : ℕ → ℝ) : quad 0 b σ = 0 := rfl
@[simp] theorem quad_nil (k : ℕ) (σ : ℕ → ℝ) : quad k [] σ = 0 := by cases k <;> rfl

theorem quad_succ_cons (k : ℕ) (x : ℤ) (rest : List ℤ) (σ : ℕ → ℝ) :
    quad (k + 1) (x :: rest) σ =
      (x : ℝ) * σ 0 ^ 2 + σ 0 * lin (rest.take k) (fun i => σ (i + 1)) +
        quad k (rest.drop k) (fun i => σ (i + 1)) := rfl

/-- `quad K` reads only the symbols below `K`. -/
theorem quad_congr : ∀ (K : ℕ) (b : List ℤ) {σ σ' : ℕ → ℝ},
    (∀ i, i < K → σ i = σ' i) → quad K b σ = quad K b σ'
  | 0, _, _, _, _ => rfl
  | _ + 1, [], _, _, _ => by simp
  | k + 1, x :: rest, σ, σ', h => by
    simp only [quad_succ_cons]
    rw [h 0 (by omega),
      lin_congr_length (rest.take k) (σ := fun i => σ (i + 1)) (σ' := fun i => σ' (i + 1))
        (fun i hi => h (i + 1) (by simp at hi; omega)),
      quad_congr k (rest.drop k) (σ := fun i => σ (i + 1)) (σ' := fun i => σ' (i + 1))
        (fun i hi => h (i + 1) (by omega))]

theorem quad_zipWith {f : ℤ → ℤ → ℤ} {α β : ℝ}
    (hf : ∀ x y, ((f x y : ℤ) : ℝ) = α * x + β * y) :
    ∀ (K : ℕ) (l1 l2 : List ℤ) (σ : ℕ → ℝ), l1.length = l2.length →
      quad K (List.zipWith f l1 l2) σ = α * quad K l1 σ + β * quad K l2 σ
  | 0, _, _, _, _ => by simp
  | _ + 1, [], [], _, _ => by simp
  | _ + 1, [], _ :: _, _, h => by simp at h
  | _ + 1, _ :: _, [], _, h => by simp at h
  | k + 1, x :: xs, y :: ys, σ, h => by
    have hl : xs.length = ys.length := by simpa using h
    simp only [List.zipWith_cons_cons, quad_succ_cons, List.take_zipWith, List.drop_zipWith, hf]
    rw [lin_zipWith hf _ _ _ (by simp [hl]), quad_zipWith hf k _ _ _ (by simp [hl])]
    ring

theorem quad_map {f : ℤ → ℤ} {α : ℝ} (hf : ∀ x, ((f x : ℤ) : ℝ) = α * x) :
    ∀ (K : ℕ) (l : List ℤ) (σ : ℕ → ℝ), quad K (l.map f) σ = α * quad K l σ
  | 0, _, _ => by simp
  | _ + 1, [], _ => by simp
  | k + 1, x :: xs, σ => by
    simp only [List.map_cons, quad_succ_cons, hf, ← List.map_take, ← List.map_drop,
      lin_map hf, quad_map hf k]
    ring

theorem abs_quad_le {σ : ℕ → ℝ} (hσ : Val σ) :
    ∀ (K : ℕ) (b : List ℤ), |quad K b σ| ≤ sumAbs b
  | 0, b => by simp; exact_mod_cast sumAbs_nonneg b
  | _ + 1, [] => by simp
  | k + 1, x :: rest => by
    rw [quad_succ_cons, sumAbs_cons, ← sumAbs_take_drop k rest]
    have h1 : |(x : ℝ) * σ 0 ^ 2| ≤ |(x : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (σ 0))]
      exact mul_le_of_le_one_right (abs_nonneg _) (hσ.sq_le 0)
    have h2 : |σ 0 * lin (rest.take k) (fun i => σ (i + 1))| ≤ sumAbs (rest.take k) := by
      rw [mul_comm]; exact abs_mul_val_le (abs_lin_le hσ.succ _) (hσ 0)
    have h3 := abs_quad_le hσ.succ k (rest.drop k)
    push_cast
    exact (abs_add_three _ _ _).trans (by linarith)

/-- Diagonal / off-diagonal split as `splitDiag` computes it (used by `bounds`). -/
theorem quad_split {σ : ℕ → ℝ} (hσ : Val σ) :
    ∀ (K : ℕ) (b : List ℤ), ∃ Dg O : ℝ, quad K b σ = Dg + O ∧
      (sumNeg (splitDiag K b).1 : ℝ) ≤ Dg ∧ Dg ≤ (sumPos (splitDiag K b).1 : ℝ) ∧
      |O| ≤ (sumAbs (splitDiag K b).2 : ℝ)
  | 0, b => ⟨0, 0, by simp, by simp [splitDiag], by simp [splitDiag],
      by simp [splitDiag]; exact_mod_cast sumAbs_nonneg b⟩
  | _ + 1, [] => ⟨0, 0, by simp, by simp [splitDiag], by simp [splitDiag], by simp [splitDiag]⟩
  | k + 1, x :: rest => by
    obtain ⟨Dg, O, he, h1, h2, h3⟩ := quad_split hσ.succ k (rest.drop k)
    refine ⟨(x : ℝ) * σ 0 ^ 2 + Dg, σ 0 * lin (rest.take k) (fun i => σ (i + 1)) + O,
      ?_, ?_, ?_, ?_⟩
    · rw [quad_succ_cons, he]; ring
    · simp only [splitDiag, sumNeg_cons]
      push_cast
      have := sq_nonneg (σ 0); have := hσ.sq_le 0
      rcases le_total (x : ℝ) 0 with hx | hx
      · rw [min_eq_left hx]; nlinarith
      · rw [min_eq_right hx]; nlinarith
    · simp only [splitDiag, sumPos_cons]
      push_cast
      have := sq_nonneg (σ 0); have := hσ.sq_le 0
      rcases le_total (x : ℝ) 0 with hx | hx
      · rw [max_eq_right hx]; nlinarith
      · rw [max_eq_left hx]; nlinarith
    · simp only [splitDiag, sumAbs_append]
      push_cast
      have h4 : |σ 0 * lin (rest.take k) (fun i => σ (i + 1))| ≤ sumAbs (rest.take k) := by
        rw [mul_comm]; exact abs_mul_val_le (abs_lin_le hσ.succ _) (hσ 0)
      exact (abs_add_le _ _).trans (by linarith)

/-- Rounding the quadratic coefficients. -/
theorem sumAbs_roundList_err (den : ℤ) : ∀ xs : List ℤ,
    sumAbs (List.zipWith (fun x q => x - q * den) xs (roundList den xs).1) =
      (roundList den xs).2
  | [] => rfl
  | x :: xs => by
    simp only [roundList, List.zipWith_cons_cons, sumAbs_cons, sumAbs_roundList_err den xs,
      rnd_err]

theorem quad_roundList {σ : ℕ → ℝ} (hσ : Val σ) (K : ℕ) (den : ℤ) (xs : List ℤ) :
    |quad K xs σ - den * quad K (roundList den xs).1 σ| ≤ (roundList den xs).2 := by
  have h := quad_zipWith (f := fun x q => x - q * den) (α := 1) (β := -(den : ℝ))
    (fun x y => by push_cast; ring) K xs (roundList den xs).1 σ (by simp)
  have h2 := abs_quad_le hσ K (List.zipWith (fun x q => x - q * den) xs (roundList den xs).1)
  rw [h, sumAbs_roundList_err] at h2
  calc _ = |1 * quad K xs σ + -(den : ℝ) * quad K (roundList den xs).1 σ| := by ring_nf
    _ ≤ _ := h2

/-! ## The product triangle -/

theorem triRow_length (x y : ℤ) : ∀ (l1 l2 : List ℤ),
    (triRow x y l1 l2).length = min l1.length l2.length
  | [], _ => by simp [triRow]
  | _ :: _, [] => by simp [triRow]
  | _ :: t1, _ :: t2 => by simp [triRow, triRow_length x y t1 t2, Nat.succ_min_succ]

theorem lin_triRow (x y : ℤ) : ∀ (l1 l2 : List ℤ) (σ : ℕ → ℝ), l1.length = l2.length →
    lin (triRow x y l1 l2) σ = x * lin l2 σ + y * lin l1 σ
  | [], [], _, _ => by simp [triRow]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | t1 :: ts1, t2 :: ts2, σ, h => by
    simp only [triRow, lin_cons]
    rw [lin_triRow x y ts1 ts2 _ (by simpa using h)]
    push_cast; ring

theorem prodTri_length2 : ∀ (k : ℕ) (l1 l2 : List ℤ), l1.length = k → l2.length = k →
    2 * (prodTri l1 l2).length = k * (k + 1)
  | 0, [], [], _, _ => by simp [prodTri]
  | k + 1, x :: xs, y :: ys, h1, h2 => by
    have h1' : xs.length = k := by simpa using h1
    have h2' : ys.length = k := by simpa using h2
    have := prodTri_length2 k xs ys h1' h2'
    simp only [prodTri, List.length_cons, List.length_append, triRow_length, h1', h2',
      min_self]
    nlinarith

theorem prodTri_length (k : ℕ) (l1 l2 : List ℤ) (h1 : l1.length = k) (h2 : l2.length = k) :
    (prodTri l1 l2).length = k * (k + 1) / 2 := by
  rw [← prodTri_length2 k l1 l2 h1 h2]; omega

/-- The product triangle of two linear sums of length `k` is their product. -/
theorem quad_prodTri : ∀ (k : ℕ) (l1 l2 : List ℤ) (σ : ℕ → ℝ), l1.length = k →
    l2.length = k → quad k (prodTri l1 l2) σ = lin l1 σ * lin l2 σ
  | 0, [], [], _, _, _ => by simp [prodTri]
  | k + 1, x :: xs, y :: ys, σ, h1, h2 => by
    have h1' : xs.length = k := by simpa using h1
    have h2' : ys.length = k := by simpa using h2
    have hr : (triRow x y xs ys).length = k := by simp [triRow_length, h1', h2']
    simp only [prodTri, quad_succ_cons, List.take_left' hr, List.drop_left' hr, lin_cons]
    rw [lin_triRow x y xs ys _ (by rw [h1', h2']), quad_prodTri k xs ys _ h1' h2']
    push_cast; ring

/-! ## Enclosure -/

namespace QForm

open NetCheck.QForm (ofForm bounds add sub neg addConst scale mul lift)

/-- `x` is enclosed by the quadratic form `Q` over `K` product symbols at `σ`:
`x = c + Σ a[s]·σ_s + Σ_{s≤t<K} b(s,t)·σ_s·σ_t + e` with `|e| ≤ r`, through `ofFx`. -/
def Encl (K : ℕ) (Q : QForm) (σ : ℕ → ℝ) (x : ℝ) : Prop :=
  |x - (ofFx Q.c + (lin Q.a σ + quad K Q.b σ) / 10 ^ 12)| ≤ ofFx Q.r

theorem encl_iff {K : ℕ} {Q : QForm} {σ : ℕ → ℝ} {x : ℝ} :
    Encl K Q σ x ↔ |10 ^ 12 * x - ((Q.c : ℝ) + lin Q.a σ + quad K Q.b σ)| ≤ (Q.r : ℝ) := by
  unfold Encl ofFx
  have hD : (0 : ℝ) < 10 ^ 12 := by norm_num
  have : 10 ^ 12 * x - ((Q.c : ℝ) + lin Q.a σ + quad K Q.b σ) =
      10 ^ 12 * (x - ((Q.c : ℝ) / 10 ^ 12 + (lin Q.a σ + quad K Q.b σ) / 10 ^ 12)) := by
    field_simp; ring
  rw [this, abs_mul, abs_of_pos hD, le_div_iff₀ hD, mul_comm]

theorem Encl.r_nonneg {K : ℕ} {Q : QForm} {σ : ℕ → ℝ} {x : ℝ} (h : Encl K Q σ x) :
    0 ≤ Q.r := by
  have := (abs_nonneg _).trans (encl_iff.mp h)
  exact_mod_cast this

/-- A quadratic form reads `σ` only at its nonzero linear coefficients and below `K`. -/
theorem encl_congr {K : ℕ} {Q : QForm} {σ σ' : ℕ → ℝ} {x : ℝ}
    (h1 : ∀ i, Q.a.getD i 0 ≠ 0 → σ i = σ' i) (h2 : ∀ i, i < K → σ i = σ' i) :
    Encl K Q σ x ↔ Encl K Q σ' x := by
  unfold Encl; rw [lin_congr Q.a h1, quad_congr K Q.b h2]

theorem encl_of_scaled {K : ℕ} {C : QForm} {σ : ℕ → ℝ} {z : ℝ} {k T : ℤ} (hk : 0 < k)
    (h : |(k : ℝ) * (10 ^ 12 * z - ((C.c : ℝ) + lin C.a σ + quad K C.b σ))| ≤ (T : ℝ))
    (hr : C.r = ceilDiv T k) : Encl K C σ z := by
  rw [encl_iff, hr]
  apply abs_le_ceilDiv hk
  rw [abs_mul, abs_of_pos (by exact_mod_cast hk : (0 : ℝ) < k)] at h
  linarith

/-! ### Lengths -/

@[simp] theorem ofForm_a (A : Form) (nb : ℕ) : (ofForm A nb).a = A.a := rfl
@[simp] theorem ofForm_b_length (A : Form) (nb : ℕ) : (ofForm A nb).b.length = nb := by
  simp [ofForm]
@[simp] theorem add_a_length (A B : QForm) :
    (add A B).a.length = min A.a.length B.a.length := by simp [add]
@[simp] theorem add_b_length (A B : QForm) :
    (add A B).b.length = min A.b.length B.b.length := by simp [add]
@[simp] theorem sub_a_length (A B : QForm) :
    (sub A B).a.length = min A.a.length B.a.length := by simp [sub]
@[simp] theorem sub_b_length (A B : QForm) :
    (sub A B).b.length = min A.b.length B.b.length := by simp [sub]
@[simp] theorem neg_a_length (A : QForm) : (neg A).a.length = A.a.length := by simp [neg]
@[simp] theorem neg_b_length (A : QForm) : (neg A).b.length = A.b.length := by simp [neg]
@[simp] theorem addConst_a (A : QForm) (k : ℤ) : (addConst A k).a = A.a := rfl
@[simp] theorem addConst_b (A : QForm) (k : ℤ) : (addConst A k).b = A.b := rfl
@[simp] theorem scale_a_length (A : QForm) (num den : ℤ) :
    (scale A num den).a.length = A.a.length := by simp [scale, mulList]
@[simp] theorem scale_b_length (A : QForm) (num den : ℤ) :
    (scale A num den).b.length = A.b.length := by simp [scale, mulList]
@[simp] theorem mul_a_length (K : ℕ) (A B : QForm) :
    (mul K A B).a.length = min A.a.length B.a.length := by simp [mul]
@[simp] theorem lift_b (A : QForm) (Lt : ℕ) (k : Option ℕ) : (lift A Lt k).b = A.b := rfl
@[simp] theorem lift_a_length (A : QForm) (Lt : ℕ) (k : Option ℕ) :
    (lift A Lt k).a.length = max A.a.length Lt := by
  simp only [lift]; exact Form.lift_a_length _ Lt k

theorem mul_b_length (K : ℕ) (A B : QForm) (ha : A.a.length = K) (hb : B.a.length = K)
    (hA : A.b.length = K * (K + 1) / 2) (hB : B.b.length = K * (K + 1) / 2) :
    (mul K A B).b.length = K * (K + 1) / 2 := by
  simp [mul, hA, hB, prodTri_length K (A.a.take K) (B.a.take K) (by simp [ha]) (by simp [hb])]

/-! ### Conversion and bounds -/

theorem ofForm_encl {A : Form} {σ : ℕ → ℝ} {x : ℝ} (K nb : ℕ) (hA : Form.Encl A σ x) :
    Encl K (ofForm A nb) σ x := by
  have hq : quad K (List.replicate nb 0) σ = 0 := by
    have := quad_map (f := fun x => 0 * x) (α := 0) (fun x => by simp) K
      (List.replicate nb 0) σ
    simpa using this
  unfold Encl Form.Encl at *
  simp only [ofForm, hq, add_zero]
  exact hA

theorem lo_le {K : ℕ} {Q : QForm} {σ : ℕ → ℝ} {x : ℝ} (hσ : Val σ) (h : Encl K Q σ x) :
    ofFx (bounds K Q).1 ≤ x := by
  rw [encl_iff] at h
  obtain ⟨Dg, O, he, h1, h2, h3⟩ := quad_split hσ K Q.b
  have h4 := abs_lin_le hσ Q.a
  rw [abs_le] at h h3 h4
  have : (((bounds K Q).1 : ℤ) : ℝ) ≤ 10 ^ 12 * x := by
    simp only [bounds]; push_cast; linarith
  simp only [ofFx]; rw [div_le_iff₀ (by norm_num)]; linarith

theorem le_hi {K : ℕ} {Q : QForm} {σ : ℕ → ℝ} {x : ℝ} (hσ : Val σ) (h : Encl K Q σ x) :
    x ≤ ofFx (bounds K Q).2 := by
  rw [encl_iff] at h
  obtain ⟨Dg, O, he, h1, h2, h3⟩ := quad_split hσ K Q.b
  have h4 := abs_lin_le hσ Q.a
  rw [abs_le] at h h3 h4
  have : 10 ^ 12 * x ≤ (((bounds K Q).2 : ℤ) : ℝ) := by
    simp only [bounds]; push_cast; linarith
  simp only [ofFx]; rw [le_div_iff₀ (by norm_num)]; linarith

/-! ### Exact operations -/

theorem add_encl {K : ℕ} {A B : QForm} {σ : ℕ → ℝ} {x y : ℝ}
    (hla : A.a.length = B.a.length) (hlb : A.b.length = B.b.length)
    (hA : Encl K A σ x) (hB : Encl K B σ y) : Encl K (add A B) σ (x + y) := by
  rw [encl_iff] at *
  simp only [add, lin_add _ _ σ hla]
  rw [quad_zipWith (α := 1) (β := 1) (fun x y => by push_cast; ring) K _ _ σ hlb]
  push_cast
  calc _ = |(10 ^ 12 * x - (A.c + lin A.a σ + quad K A.b σ)) +
        (10 ^ 12 * y - (B.c + lin B.a σ + quad K B.b σ))| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hA hB)

theorem sub_encl {K : ℕ} {A B : QForm} {σ : ℕ → ℝ} {x y : ℝ}
    (hla : A.a.length = B.a.length) (hlb : A.b.length = B.b.length)
    (hA : Encl K A σ x) (hB : Encl K B σ y) : Encl K (sub A B) σ (x - y) := by
  rw [encl_iff] at *
  simp only [sub, lin_sub _ _ σ hla]
  rw [quad_zipWith (α := 1) (β := -1) (fun x y => by push_cast; ring) K _ _ σ hlb]
  push_cast
  calc _ = |(10 ^ 12 * x - (A.c + lin A.a σ + quad K A.b σ)) -
        (10 ^ 12 * y - (B.c + lin B.a σ + quad K B.b σ))| := by ring_nf
    _ ≤ _ := (abs_sub _ _).trans (add_le_add hA hB)

theorem neg_encl {K : ℕ} {A : QForm} {σ : ℕ → ℝ} {x : ℝ} (hA : Encl K A σ x) :
    Encl K (neg A) σ (-x) := by
  rw [encl_iff] at *
  simp only [neg, lin_neg]
  rw [quad_map (α := -1) (fun x => by push_cast; ring)]
  push_cast
  calc _ = |-(10 ^ 12 * x - (A.c + lin A.a σ + quad K A.b σ))| := by ring_nf
    _ ≤ _ := by rw [abs_neg]; exact hA

theorem addConst_encl {K : ℕ} {A : QForm} {σ : ℕ → ℝ} {x : ℝ} (k : ℤ) (hA : Encl K A σ x) :
    Encl K (addConst A k) σ (x + ofFx k) := by
  rw [encl_iff] at *
  simp only [addConst, ofFx]
  push_cast
  calc _ = |10 ^ 12 * x - (A.c + lin A.a σ + quad K A.b σ)| := by ring_nf
    _ ≤ _ := hA

/-! ### `scale` -/

theorem scale_encl {K : ℕ} {A : QForm} {σ : ℕ → ℝ} {x : ℝ} (hσ : Val σ) (num : ℤ) {den : ℤ}
    (hden : 0 < den) (hA : Encl K A σ x) : Encl K (scale A num den) σ (x * num / den) := by
  rw [encl_iff] at hA
  have hden' : (den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
  have h0 := rnd_real (A.c * num) den
  have h1 := lin_roundList hσ den (mulList num A.a)
  rw [lin_mulList] at h1
  have h3 := quad_roundList hσ K den (mulList num A.b)
  rw [show quad K (mulList num A.b) σ = num * quad K A.b σ from
    quad_map (fun x => by push_cast; ring) K A.b σ] at h3
  set E := 10 ^ 12 * x - (A.c + lin A.a σ + quad K A.b σ) with hE
  set q0 := (rnd (A.c * num) den).1
  set e0 := (rnd (A.c * num) den).2
  set qa := (roundList den (mulList num A.a)).1
  set ea := (roundList den (mulList num A.a)).2
  set qb := (roundList den (mulList num A.b)).1
  set eb := (roundList den (mulList num A.b)).2
  have h2 : |(num : ℝ) * E| ≤ |(num : ℝ)| * A.r := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hA (abs_nonneg _)
  apply encl_of_scaled (k := den) (T := iabs num * A.r + e0 + ea + eb) hden _ rfl
  have key : (den : ℝ) * (10 ^ 12 * (x * num / den) - (q0 + lin qa σ + quad K qb σ)) =
      ((A.c * num : ℤ) - q0 * den) + ((num : ℝ) * lin A.a σ - den * lin qa σ) +
      ((num : ℝ) * quad K A.b σ - den * quad K qb σ) + num * E := by
    rw [hE]; push_cast; field_simp; ring
  show |(den : ℝ) * (10 ^ 12 * (x * num / den) - ((q0 : ℝ) + lin qa σ + quad K qb σ))| ≤ _
  rw [key, iabs_eq]
  have b0 := abs_le.mp (le_of_eq h0)
  have b1 := abs_le.mp h1
  have b2 := abs_le.mp h2
  have b3 := abs_le.mp h3
  push_cast at b0 b1 b2 b3 ⊢
  rw [abs_le]; constructor <;> linarith

/-! ### `mul` (degree ≤ 2 kept, degree 3 and 4 and the remainders into `r`) -/

theorem mul_encl {K : ℕ} {A B : QForm} {σ : ℕ → ℝ} {x y : ℝ} (hσ : Val σ)
    (haA : A.a.length = K) (haB : B.a.length = K)
    (hbA : A.b.length = K * (K + 1) / 2) (hbB : B.b.length = K * (K + 1) / 2)
    (hA : Encl K A σ x) (hB : Encl K B σ y) : Encl K (mul K A B) σ (x * y) := by
  rw [encl_iff] at hA hB
  have hLA := abs_lin_le hσ A.a
  have hLB := abs_lin_le hσ B.a
  have hQA := abs_quad_le hσ K A.b
  have hQB := abs_quad_le hσ K B.b
  -- the exact degree ≤ 2 lists
  set lin2 := List.zipWith (fun x y => A.c * y + B.c * x) A.a B.a with hlin2
  set crossb := List.zipWith (fun x y => A.c * y + B.c * x) A.b B.b with hcrossb
  set tri := prodTri (A.a.take K) (B.a.take K) with htri
  have hlinv : lin lin2 σ = A.c * lin B.a σ + B.c * lin A.a σ := by
    rw [hlin2, lin_zipWith (α := B.c) (β := A.c) (fun x y => by push_cast; ring) _ _ σ
      (by rw [haA, haB])]; ring
  have htriv : quad K tri σ = lin A.a σ * lin B.a σ := by
    rw [htri, quad_prodTri K (A.a.take K) (B.a.take K) σ (by simp [haA]) (by simp [haB]),
      List.take_of_length_le haA.le, List.take_of_length_le haB.le]
  have hquadv : quad K (List.zipWith (· + ·) crossb tri) σ =
      A.c * quad K B.b σ + B.c * quad K A.b σ + lin A.a σ * lin B.a σ := by
    have hl1 : crossb.length = tri.length := by
      rw [hcrossb, htri, List.length_zipWith, hbA, hbB,
        prodTri_length K (A.a.take K) (B.a.take K) (by simp [haA]) (by simp [haB])]; simp
    rw [quad_zipWith (α := 1) (β := 1) (fun x y => by push_cast; ring) K _ _ σ hl1, htriv,
      hcrossb, quad_zipWith (α := B.c) (β := A.c) (fun x y => by push_cast; ring) K _ _ σ
        (by rw [hbA, hbB])]
    ring
  have hr1 := lin_roundList hσ NetCheck.D lin2
  have hr2 := quad_roundList hσ K NetCheck.D (List.zipWith (· + ·) crossb tri)
  rw [hlinv, D_cast] at hr1
  rw [hquadv, D_cast] at hr2
  have h0 := rnd_real (A.c * B.c) NetCheck.D
  set LA := lin A.a σ
  set LB := lin B.a σ
  set QA := quad K A.b σ
  set QB := quad K B.b σ
  set EA := 10 ^ 12 * x - (A.c + LA + QA) with hEA
  set EB := 10 ^ 12 * y - (B.c + LB + QB) with hEB
  set q0 := (rnd (A.c * B.c) NetCheck.D).1
  set e0 := (rnd (A.c * B.c) NetCheck.D).2
  set qa := (roundList NetCheck.D lin2).1
  set ea := (roundList NetCheck.D lin2).2
  set qb := (roundList NetCheck.D (List.zipWith (· + ·) crossb tri)).1
  set eb := (roundList NetCheck.D (List.zipWith (· + ·) crossb tri)).2
  -- bounds on the dropped terms
  have hPA : |(A.c : ℝ) + LA + QA| ≤ |(A.c : ℝ)| + sumAbs A.a + sumAbs A.b := by
    have := abs_add_three (A.c : ℝ) LA QA; linarith
  have hPB : |(B.c : ℝ) + LB + QB| ≤ |(B.c : ℝ)| + sumAbs B.a + sumAbs B.b := by
    have := abs_add_three (B.c : ℝ) LB QB; linarith
  have d1 := abs_le.mp (abs_mul_le_of hLA hQB)
  have d2 := abs_le.mp (abs_mul_le_of hQA hLB)
  have d3 := abs_le.mp (abs_mul_le_of hQA hQB)
  have d4 := abs_le.mp (abs_mul_le_of hPA hB)
  have d5 := abs_le.mp (abs_mul_le_of hPB hA)
  have d6 := abs_le.mp (abs_mul_le_of hA hB)
  have b0 := abs_le.mp (le_of_eq h0)
  have b1 := abs_le.mp hr1
  have b2 := abs_le.mp hr2
  have hX : 10 ^ 12 * x = A.c + LA + QA + EA := by rw [hEA]; ring
  have hY : 10 ^ 12 * y = B.c + LB + QB + EB := by rw [hEB]; ring
  apply encl_of_scaled (k := NetCheck.D)
    (T := sumAbs A.a * sumAbs B.b + sumAbs A.b * sumAbs B.a + sumAbs A.b * sumAbs B.b +
      (iabs A.c + sumAbs A.a + sumAbs A.b) * B.r + (iabs B.c + sumAbs B.a + sumAbs B.b) * A.r +
      A.r * B.r + e0 + ea + eb) D_pos _ rfl
  have key : ((NetCheck.D : ℤ) : ℝ) *
      (10 ^ 12 * (x * y) - (q0 + lin qa σ + quad K qb σ)) =
      (((A.c * B.c : ℤ) : ℝ) - q0 * 10 ^ 12) +
      ((A.c * LB + B.c * LA) - 10 ^ 12 * lin qa σ) +
      ((A.c * QB + B.c * QA + LA * LB) - 10 ^ 12 * quad K qb σ) +
      LA * QB + QA * LB + QA * QB +
      ((A.c + LA + QA) * EB + (B.c + LB + QB) * EA + EA * EB) := by
    rw [D_cast]; push_cast
    linear_combination (10 ^ 12 * y) * hX + ((A.c : ℝ) + LA + QA + EA) * hY
  show |((NetCheck.D : ℤ) : ℝ) *
    (10 ^ 12 * (x * y) - ((q0 : ℝ) + lin qa σ + quad K qb σ))| ≤ _
  rw [key, iabs_eq, iabs_eq]
  push_cast [D_cast] at b0 b1 b2 d1 d2 d3 d4 d5 d6 ⊢
  rw [abs_le]; constructor <;> linarith

/-! ### `lift` -/

theorem lift_none_encl {K : ℕ} {A : QForm} {σ : ℕ → ℝ} {x : ℝ} (Lt : ℕ)
    (hA : Encl K A σ x) : Encl K (lift A Lt none) σ x := by
  have h : Form.Encl ⟨A.c, A.a, A.r⟩ σ (x - quad K A.b σ / 10 ^ 12) := by
    unfold Encl Form.Encl at *
    calc _ = |x - (ofFx A.c + (lin A.a σ + quad K A.b σ) / 10 ^ 12)| := by ring_nf
      _ ≤ _ := hA
  have h' := Form.lift_none_encl Lt h
  unfold Encl
  unfold Form.Encl at h'
  simp only [lift]
  calc _ = |x - quad K A.b σ / 10 ^ 12 - (ofFx (Form.lift ⟨A.c, A.a, A.r⟩ Lt none).c +
        lin (Form.lift ⟨A.c, A.a, A.r⟩ Lt none).a σ / 10 ^ 12)| := by ring_nf
    _ ≤ _ := h'

/-- `lift A Lt (some j)` on a quadratic form: the remainder becomes the coefficient of the
fresh linear symbol `j` (`A.a.length ≤ j`; the checker uses `j ≥ K`). Every valuation that
agrees with `σ` below `A.a.length` and below `K` and takes the value `t` at `j` encloses. -/
theorem lift_some_encl {K : ℕ} {A : QForm} {σ : ℕ → ℝ} {x : ℝ} (Lt j : ℕ)
    (hj : A.a.length ≤ j) (hA : Encl K A σ x) :
    ∃ t : ℝ, |t| ≤ 1 ∧ ∀ σ' : ℕ → ℝ, (∀ i, i < A.a.length → σ' i = σ i) →
      (∀ i, i < K → σ' i = σ i) → σ' j = t → Encl K (lift A Lt (some j)) σ' x := by
  have h : Form.Encl ⟨A.c, A.a, A.r⟩ σ (x - quad K A.b σ / 10 ^ 12) := by
    unfold Encl Form.Encl at *
    calc _ = |x - (ofFx A.c + (lin A.a σ + quad K A.b σ) / 10 ^ 12)| := by ring_nf
      _ ≤ _ := hA
  obtain ⟨t, ht, hf⟩ := Form.lift_some_encl Lt j hj h
  refine ⟨t, ht, fun σ' h1 h2 h3 => ?_⟩
  have h' := hf σ' h1 h3
  rw [quad_congr K A.b (σ := σ) (σ' := σ') (fun i hi => (h2 i hi).symm)] at h'
  unfold Encl
  unfold Form.Encl at h'
  simp only [lift]
  calc _ = |x - quad K A.b σ' / 10 ^ 12 - (ofFx (Form.lift ⟨A.c, A.a, A.r⟩ Lt (some j)).c +
        lin (Form.lift ⟨A.c, A.a, A.r⟩ Lt (some j)).a σ' / 10 ^ 12)| := by ring_nf
    _ ≤ _ := h'

/-- A lifted quadratic form has nonzero linear coefficients only below the operand's
length and at the remainder symbol. -/
theorem lift_getD_ne_zero (A : QForm) (Lt : ℕ) (k : Option ℕ) (i : ℕ)
    (h : (lift A Lt k).a.getD i 0 ≠ 0) : i < A.a.length ∨ k = some i :=
  Form.lift_getD_ne_zero ⟨A.c, A.a, A.r⟩ Lt k i h

/-- A lifted quadratic form's enclosure transfers to any valuation agreeing below the
operand's length, below `K`, and at the remainder symbol. -/
theorem lift_encl_congr {K : ℕ} {A : QForm} {Lt : ℕ} {k : Option ℕ} {σ σ' : ℕ → ℝ} {x : ℝ}
    (h : ∀ i, (i < A.a.length ∨ k = some i) → σ' i = σ i) (hK : ∀ i, i < K → σ' i = σ i) :
    Encl K (lift A Lt k) σ x ↔ Encl K (lift A Lt k) σ' x :=
  encl_congr (fun i hi => (h i (lift_getD_ne_zero A Lt k i hi)).symm)
    (fun i hi => (hK i hi).symm)

/-- `lift_none_encl` read under a valuation agreeing below `A.a.length` and below `K`. -/
theorem lift_none_encl_of_agree {K : ℕ} {A : QForm} {σ σ' : ℕ → ℝ} {x : ℝ} (Lt : ℕ)
    (hA : Encl K A σ x) (h : ∀ i, i < A.a.length → σ' i = σ i)
    (hK : ∀ i, i < K → σ' i = σ i) : Encl K (lift A Lt none) σ' x :=
  (lift_encl_congr (fun i hi => by
    rcases hi with hi | hi
    · exact h i hi
    · cases hi) hK).mp (lift_none_encl Lt hA)

/-! ### Well-formedness: lengths preserved by every operation -/

/-- `Q` has `L` linear coefficients and a full triangle of `K(K+1)/2` quadratic ones. -/
def WF (K L : ℕ) (Q : QForm) : Prop := Q.a.length = L ∧ Q.b.length = K * (K + 1) / 2

theorem ofForm_wf {K L : ℕ} {A : Form} (hA : Form.WF L A) :
    WF K L (ofForm A (K * (K + 1) / 2)) := ⟨hA, by simp⟩

theorem add_wf {K L : ℕ} {A B : QForm} (hA : WF K L A) (hB : WF K L B) : WF K L (add A B) :=
  ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]⟩

theorem sub_wf {K L : ℕ} {A B : QForm} (hA : WF K L A) (hB : WF K L B) : WF K L (sub A B) :=
  ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]⟩

theorem neg_wf {K L : ℕ} {A : QForm} (hA : WF K L A) : WF K L (neg A) :=
  ⟨by simp [hA.1], by simp [hA.2]⟩

theorem addConst_wf {K L : ℕ} {A : QForm} (k : ℤ) (hA : WF K L A) : WF K L (addConst A k) :=
  hA

theorem scale_wf {K L : ℕ} {A : QForm} (num den : ℤ) (hA : WF K L A) :
    WF K L (scale A num den) :=
  ⟨by simp [hA.1], by simp [hA.2]⟩

/-- Products are taken on forms of linear length exactly `K` (the hypotheses of
`mul_encl` are `WF K K A`, `WF K K B`). -/
theorem mul_wf {K : ℕ} {A B : QForm} (hA : WF K K A) (hB : WF K K B) : WF K K (mul K A B) :=
  ⟨by simp [hA.1, hB.1], mul_b_length K A B hA.1 hB.1 hA.2 hB.2⟩

theorem lift_wf {K L Lt : ℕ} {A : QForm} (k : Option ℕ) (hA : WF K L A) (h : L ≤ Lt) :
    WF K Lt (lift A Lt k) :=
  ⟨by simp [hA.1]; omega, by simp [hA.2]⟩

/-- `mul_encl` with its shape hypotheses packaged as `WF`. -/
theorem mul_encl_wf {K : ℕ} {A B : QForm} {σ : ℕ → ℝ} {x y : ℝ} (hσ : Val σ)
    (hwA : WF K K A) (hwB : WF K K B) (hA : Encl K A σ x) (hB : Encl K B σ y) :
    Encl K (mul K A B) σ (x * y) :=
  mul_encl hσ hwA.1 hwB.1 hwA.2 hwB.2 hA hB

end QForm

end NetSound
