import AnalogLean.Net.Sound.Fixed
import NetCheck.Form

/-!
# Soundness of the checker's affine forms (spec §3.1–§3.6)

**Symbols.** A symbol valuation is any `σ : ℕ → ℝ` with `Val σ` (`|σ i| ≤ 1` for every
index `i`). Valuations are total on `ℕ`, so a form of any length is read against the same
valuation, and adding symbols (`lift`, device auxiliary symbols) needs no change of type:
a form reads only the indices where it has a nonzero coefficient (`Form.encl_congr`).

**Enclosure.** `lin a σ = Σ_i a[i]·σ i` (integer coefficients, i.e. scale `D`), and
`Form.Encl A σ x` says `|x − (ofFx A.c + lin A.a σ / 10^12)| ≤ ofFx A.r`: `x` equals the centre
plus `Σ ofFx(a[i])·σ i` plus an error of absolute value at most the radius (spec §3). Note
that `Encl A σ x` forces `0 ≤ A.r` (`Form.Encl.r_nonneg`).

**Operations.** For every operation `op` of §3.1–§3.6 a lemma `Form.op_encl` of the shape
`Encl A σ x → Encl B σ y → Encl (op A B) σ (x ∘ y)`, with the side conditions the
definitions need (equal lengths for binary operations, a positive denominator for `scale`);
`Form.lo_le`, `Form.le_hi` for the bounds. `mul_encl`/`sqr_encl` hold for both rules.

**Sum library.** `lin` linearity (`lin_zipWith`, `lin_map`), the bound
`abs_lin_le` (`|lin a σ| ≤ Σ|a|`), the rounding step `lin_roundList`, the diagonal split of a
product of two sums `lin_mul_lin_split` (§3.4), support and update lemmas (`lin_congr`,
`lin_set`, `lin_append`). These are public for the later stages (§6.4, §6.5).
-/

namespace NetSound

open NetCheck Net

/-! ## Valuations -/

/-- A symbol valuation: every symbol in `[−1, 1]`. -/
def Val (σ : ℕ → ℝ) : Prop := ∀ i, |σ i| ≤ 1

theorem Val.shift {σ : ℕ → ℝ} (h : Val σ) (k : ℕ) : Val (fun i => σ (i + k)) :=
  fun i => h (i + k)

theorem Val.succ {σ : ℕ → ℝ} (h : Val σ) : Val (fun i => σ (i + 1)) := h.shift 1

theorem Val.update {σ : ℕ → ℝ} (h : Val σ) (j : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    Val (Function.update σ j t) := by
  intro i
  by_cases hi : i = j
  · subst hi; simpa using ht
  · simpa [Function.update_of_ne hi] using h i

/-- A valuation that keeps `σ` below `L` and takes `t` from `L` on (adding symbols). -/
theorem Val.extend {σ t : ℕ → ℝ} (h : Val σ) (ht : ∀ i, |t i| ≤ 1) (L : ℕ) :
    Val (fun i => if i < L then σ i else t i) := by
  intro i; dsimp only; split_ifs
  · exact h i
  · exact ht i

theorem Val.sq_le {σ : ℕ → ℝ} (h : Val σ) (i : ℕ) : σ i ^ 2 ≤ 1 := by
  have := h i
  rw [abs_le] at this
  nlinarith

/-! ## Small real-number helpers -/

theorem abs_mul_le_of {u v U V : ℝ} (hu : |u| ≤ U) (hv : |v| ≤ V) : |u * v| ≤ U * V := by
  rw [abs_mul]
  exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)

theorem abs_mul_val_le {u U s : ℝ} (hu : |u| ≤ U) (hs : |s| ≤ 1) : |u * s| ≤ U := by
  simpa using abs_mul_le_of hu hs

/-! ## Integer list sums -/

theorem sumAbs_nonneg : ∀ l : List ℤ, 0 ≤ sumAbs l
  | [] => le_refl _
  | x :: xs => by
    simp only [sumAbs, iabs_eq]
    have := sumAbs_nonneg xs
    positivity

@[simp] theorem sumAbs_nil : sumAbs [] = 0 := rfl

@[simp] theorem sumAbs_cons (x : ℤ) (xs : List ℤ) : sumAbs (x :: xs) = |x| + sumAbs xs := by
  simp [sumAbs, iabs_eq]

theorem sumAbs_append : ∀ l1 l2 : List ℤ, sumAbs (l1 ++ l2) = sumAbs l1 + sumAbs l2
  | [], _ => by simp
  | x :: xs, l2 => by simp [sumAbs_append xs l2]; ring

theorem sumAbs_take_drop (k : ℕ) (l : List ℤ) :
    sumAbs (l.take k) + sumAbs (l.drop k) = sumAbs l := by
  rw [← sumAbs_append, List.take_append_drop]

@[simp] theorem sumAbs_replicate_zero (n : ℕ) : sumAbs (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

@[simp] theorem sumPos_nil : sumPos [] = 0 := rfl
@[simp] theorem sumNeg_nil : sumNeg [] = 0 := rfl

@[simp] theorem sumPos_cons (x : ℤ) (xs : List ℤ) :
    sumPos (x :: xs) = max x 0 + sumPos xs := by
  simp only [sumPos]; congr 1; split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (not_lt.mp h)).symm

@[simp] theorem sumNeg_cons (x : ℤ) (xs : List ℤ) :
    sumNeg (x :: xs) = min x 0 + sumNeg xs := by
  simp only [sumNeg]; congr 1; split_ifs with h
  · exact (min_eq_left h.le).symm
  · exact (min_eq_right (not_lt.mp h)).symm

theorem sumNeg_le_sumPos : ∀ l : List ℤ, sumNeg l ≤ sumPos l
  | [] => le_refl _
  | x :: xs => by
    simp only [sumNeg_cons, sumPos_cons]
    have := sumNeg_le_sumPos xs
    have := min_le_max (a := x) (b := 0)
    omega

theorem sumPos_sub_sumNeg_le : ∀ l : List ℤ, sumPos l - sumNeg l ≤ sumAbs l
  | [] => le_refl _
  | x :: xs => by
    simp only [sumNeg_cons, sumPos_cons, sumAbs_cons]
    have := sumPos_sub_sumNeg_le xs
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos h]; omega
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg h]; omega

/-! ## The linear sum `lin` -/

/-- `lin a σ = Σ_i a[i]·σ i` (integer coefficients; divide by `10^12` for the value). -/
noncomputable def lin : List ℤ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | x :: xs, σ => (x : ℝ) * σ 0 + lin xs (fun i => σ (i + 1))

@[simp] theorem lin_nil (σ : ℕ → ℝ) : lin [] σ = 0 := rfl

@[simp] theorem lin_cons (x : ℤ) (xs : List ℤ) (σ : ℕ → ℝ) :
    lin (x :: xs) σ = (x : ℝ) * σ 0 + lin xs (fun i => σ (i + 1)) := rfl

/-- `lin` reads `σ` only where the coefficient is nonzero. -/
theorem lin_congr : ∀ (a : List ℤ) {σ σ' : ℕ → ℝ},
    (∀ i, a.getD i 0 ≠ 0 → σ i = σ' i) → lin a σ = lin a σ'
  | [], _, _, _ => rfl
  | x :: xs, σ, σ', h => by
    simp only [lin_cons]
    have h0 : (x : ℝ) * σ 0 = x * σ' 0 := by
      by_cases hx : x = 0
      · simp [hx]
      · rw [h 0 (by simpa using hx)]
    rw [h0, lin_congr xs (σ := fun i => σ (i + 1)) (σ' := fun i => σ' (i + 1))
      (fun i hi => h (i + 1) (by simpa using hi))]

/-- Prefix form of `lin_congr`: `lin a σ` reads only the indices below `a.length`. -/
theorem lin_congr_length (a : List ℤ) {σ σ' : ℕ → ℝ}
    (h : ∀ i, i < a.length → σ i = σ' i) : lin a σ = lin a σ' := by
  apply lin_congr
  intro i hi
  apply h
  by_contra hc
  exact hi (by simp [List.getD_eq_getElem?_getD, not_lt.mp hc])

theorem lin_zipWith {f : ℤ → ℤ → ℤ} {α β : ℝ} (hf : ∀ x y, ((f x y : ℤ) : ℝ) = α * x + β * y) :
    ∀ (l1 l2 : List ℤ) (σ : ℕ → ℝ), l1.length = l2.length →
      lin (List.zipWith f l1 l2) σ = α * lin l1 σ + β * lin l2 σ
  | [], [], _, _ => by simp
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, σ, h => by
    simp only [List.zipWith_cons_cons, lin_cons, hf]
    rw [lin_zipWith hf xs ys _ (by simpa using h)]
    ring

theorem lin_map {f : ℤ → ℤ} {α : ℝ} (hf : ∀ x, ((f x : ℤ) : ℝ) = α * x) :
    ∀ (l : List ℤ) (σ : ℕ → ℝ), lin (l.map f) σ = α * lin l σ
  | [], _ => by simp
  | x :: xs, σ => by
    simp only [List.map_cons, lin_cons, hf, lin_map hf xs]
    ring

theorem lin_add (l1 l2 : List ℤ) (σ : ℕ → ℝ) (h : l1.length = l2.length) :
    lin (List.zipWith (· + ·) l1 l2) σ = lin l1 σ + lin l2 σ := by
  rw [lin_zipWith (α := 1) (β := 1) (fun x y => by push_cast; ring) l1 l2 σ h]; ring

theorem lin_sub (l1 l2 : List ℤ) (σ : ℕ → ℝ) (h : l1.length = l2.length) :
    lin (List.zipWith (· - ·) l1 l2) σ = lin l1 σ - lin l2 σ := by
  rw [lin_zipWith (α := 1) (β := -1) (fun x y => by push_cast; ring) l1 l2 σ h]; ring

theorem lin_neg (l : List ℤ) (σ : ℕ → ℝ) : lin (l.map (- ·)) σ = -lin l σ := by
  rw [lin_map (α := -1) (fun x => by push_cast; ring)]; ring

theorem lin_mulList (k : ℤ) (l : List ℤ) (σ : ℕ → ℝ) : lin (mulList k l) σ = k * lin l σ :=
  lin_map (fun x => by push_cast; ring) l σ

theorem lin_append : ∀ (l1 l2 : List ℤ) (σ : ℕ → ℝ),
    lin (l1 ++ l2) σ = lin l1 σ + lin l2 (fun i => σ (i + l1.length))
  | [], l2, σ => by simp
  | x :: xs, l2, σ => by
    simp only [List.cons_append, lin_cons, lin_append xs l2, List.length_cons]
    have : (fun i => σ (i + xs.length + 1)) = (fun i => σ (i + (xs.length + 1))) := by
      funext i; congr 1
    rw [this]; ring

@[simp] theorem lin_replicate_zero (n : ℕ) (σ : ℕ → ℝ) : lin (List.replicate n 0) σ = 0 := by
  induction n generalizing σ with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- Writing `v` at index `j < a.length`. -/
theorem lin_set : ∀ (a : List ℤ) (j : ℕ) (v : ℤ) (σ : ℕ → ℝ), j < a.length →
    lin (a.set j v) σ = lin a σ + ((v : ℝ) - a.getD j 0) * σ j
  | [], _, _, _, h => by simp at h
  | x :: xs, 0, v, σ, _ => by simp; ring
  | x :: xs, j + 1, v, σ, h => by
    simp only [List.set_cons_succ, lin_cons, List.getD_cons_succ]
    rw [lin_set xs j v _ (by simpa using h)]
    ring

theorem abs_lin_le {σ : ℕ → ℝ} (hσ : Val σ) : ∀ a : List ℤ, |lin a σ| ≤ sumAbs a
  | [] => by simp
  | x :: xs => by
    simp only [lin_cons, sumAbs_cons]
    push_cast
    have h1 := abs_mul_val_le (le_refl |(x : ℝ)|) (hσ 0)
    have h2 := abs_lin_le hσ.succ xs
    have h3 : ((|x| : ℤ) : ℝ) = |(x : ℝ)| := Int.cast_abs
    exact (abs_add_le _ _).trans (by linarith)

/-! ## Rounding a list of coefficients -/

@[simp] theorem roundList_length (den : ℤ) :
    ∀ xs : List ℤ, (roundList den xs).1.length = xs.length
  | [] => rfl
  | x :: xs => by simp [roundList, roundList_length den xs]

theorem roundList_err_nonneg (den : ℤ) : ∀ xs : List ℤ, 0 ≤ (roundList den xs).2
  | [] => le_refl _
  | x :: xs => by
    simp only [roundList]
    have := rnd_err_nonneg x den
    have := roundList_err_nonneg den xs
    omega

/-- Rounding every coefficient of `xs` to `q = (roundList den xs).1` at scale `den`
changes the sum by at most the accumulated error `(roundList den xs).2`. -/
theorem lin_roundList {σ : ℕ → ℝ} (hσ : Val σ) (den : ℤ) :
    ∀ xs : List ℤ,
      |lin xs σ - den * lin (roundList den xs).1 σ| ≤ (roundList den xs).2
  | [] => by simp [roundList]
  | x :: xs => by
    simp only [roundList, lin_cons]
    push_cast
    have h1 := abs_mul_val_le (le_of_eq (rnd_real x den)) (hσ 0)
    have h2 := lin_roundList hσ.succ den xs
    have : (x : ℝ) * σ 0 + lin xs (fun i => σ (i + 1)) -
        den * ((rnd x den).1 * σ 0 + lin (roundList den xs).1 (fun i => σ (i + 1))) =
        ((x : ℝ) - (rnd x den).1 * den) * σ 0 +
          (lin xs (fun i => σ (i + 1)) - den * lin (roundList den xs).1 (fun i => σ (i + 1))) := by
      ring
    rw [this]
    exact (abs_add_le _ _).trans (by linarith)

/-! ## Product of two sums: the diagonal split (§3.4) -/

/-- `lin a σ · lin b σ = T + O` where the diagonal part `T = Σ a[s]·b[s]·σ_s²` lies in
`[Pn, Pp]` (sums of the negative / positive products `a[s]·b[s]`) and the off-diagonal part
`O` is at most `Σ|a|·Σ|b| − (Pp − Pn)`. -/
theorem lin_mul_lin_split {σ : ℕ → ℝ} (hσ : Val σ) :
    ∀ (a b : List ℤ), a.length = b.length →
      ∃ T : ℝ, (sumNeg (List.zipWith (· * ·) a b) : ℝ) ≤ T ∧
        T ≤ (sumPos (List.zipWith (· * ·) a b) : ℝ) ∧
        |lin a σ * lin b σ - T| ≤
          ((sumAbs a * sumAbs b - (sumPos (List.zipWith (· * ·) a b) -
            sumNeg (List.zipWith (· * ·) a b)) : ℤ) : ℝ)
  | [], [], _ => ⟨0, by simp, by simp, by simp⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    obtain ⟨T, hT1, hT2, hT3⟩ := lin_mul_lin_split hσ.succ xs ys (by simpa using h)
    set σ' : ℕ → ℝ := fun i => σ (i + 1)
    refine ⟨(x : ℝ) * y * σ 0 ^ 2 + T, ?_, ?_, ?_⟩
    · simp only [List.zipWith_cons_cons, sumNeg_cons]
      push_cast
      have h0 := sq_nonneg (σ 0)
      have h1 := hσ.sq_le 0
      rcases le_total ((x : ℝ) * y) 0 with hxy | hxy
      · rw [min_eq_left hxy]; nlinarith
      · rw [min_eq_right hxy]; nlinarith
    · simp only [List.zipWith_cons_cons, sumPos_cons]
      push_cast
      have h0 := sq_nonneg (σ 0)
      have h1 := hσ.sq_le 0
      rcases le_total ((x : ℝ) * y) 0 with hxy | hxy
      · rw [max_eq_right hxy]; nlinarith
      · rw [max_eq_left hxy]; nlinarith
    · simp only [List.zipWith_cons_cons, sumNeg_cons, sumPos_cons, sumAbs_cons, lin_cons]
      have e1 : ((x : ℝ) * σ 0 + lin xs σ') * (y * σ 0 + lin ys σ') - (x * y * σ 0 ^ 2 + T) =
          (x * lin ys σ') * σ 0 + (y * lin xs σ') * σ 0 + (lin xs σ' * lin ys σ' - T) := by
        ring
      rw [e1]
      have b1 := abs_mul_val_le (abs_mul_le_of (le_refl |(x : ℝ)|) (abs_lin_le hσ.succ ys))
        (hσ 0)
      have b2 := abs_mul_val_le (abs_mul_le_of (le_refl |(y : ℝ)|) (abs_lin_le hσ.succ xs))
        (hσ 0)
      have hpn : max (x * y) 0 - min (x * y) 0 = |x| * |y| := by
        rw [← abs_mul]
        rcases le_total (x * y) 0 with hxy | hxy
        · rw [max_eq_right hxy, min_eq_left hxy, abs_of_nonpos hxy]; ring
        · rw [max_eq_left hxy, min_eq_right hxy, abs_of_nonneg hxy]; ring
      have key : ((|x| + sumAbs xs) * (|y| + sumAbs ys) - (max (x * y) 0 + sumPos
          (List.zipWith (· * ·) xs ys) - (min (x * y) 0 + sumNeg (List.zipWith (· * ·) xs ys)))
          : ℤ) = |x| * sumAbs ys + |y| * sumAbs xs + (sumAbs xs * sumAbs ys -
            (sumPos (List.zipWith (· * ·) xs ys) - sumNeg (List.zipWith (· * ·) xs ys))) := by
        linear_combination (-1 : ℤ) * hpn
      rw [key]
      push_cast
      push_cast at hT3
      calc _ ≤ |(x : ℝ) * lin ys σ' * σ 0| + |(y : ℝ) * lin xs σ' * σ 0| +
            |lin xs σ' * lin ys σ' - T| := abs_add_three _ _ _
        _ ≤ _ := by linarith

/-! ## Enclosure -/

namespace Form

open NetCheck.Form (const lo hi add sub neg addConst scale cross mul sqr lift)

/-- `x` is enclosed by `A` at the symbol values `σ`: `x = c + Σ a[i]·σ i + e` with
`|e| ≤ r`, all values through `ofFx` (spec §3). -/
def Encl (A : Form) (σ : ℕ → ℝ) (x : ℝ) : Prop :=
  |x - (ofFx A.c + lin A.a σ / 10 ^ 12)| ≤ ofFx A.r

/-- `Encl` at scale `D = 10^12`. -/
theorem encl_iff {A : Form} {σ : ℕ → ℝ} {x : ℝ} :
    Encl A σ x ↔ |10 ^ 12 * x - ((A.c : ℝ) + lin A.a σ)| ≤ (A.r : ℝ) := by
  unfold Encl ofFx
  have hD : (0 : ℝ) < 10 ^ 12 := by norm_num
  have : 10 ^ 12 * x - ((A.c : ℝ) + lin A.a σ) =
      10 ^ 12 * (x - ((A.c : ℝ) / 10 ^ 12 + lin A.a σ / 10 ^ 12)) := by field_simp
  rw [this, abs_mul, abs_of_pos hD, le_div_iff₀ hD, mul_comm]

theorem Encl.r_nonneg {A : Form} {σ : ℕ → ℝ} {x : ℝ} (h : Encl A σ x) : 0 ≤ A.r := by
  have := (abs_nonneg _).trans (encl_iff.mp h)
  exact_mod_cast this

/-- A form reads the valuation only where its coefficients are nonzero. -/
theorem encl_congr {A : Form} {σ σ' : ℕ → ℝ} {x : ℝ}
    (h : ∀ i, A.a.getD i 0 ≠ 0 → σ i = σ' i) : Encl A σ x ↔ Encl A σ' x := by
  unfold Encl; rw [lin_congr A.a h]

theorem encl_congr_length {A : Form} {σ σ' : ℕ → ℝ} {x : ℝ}
    (h : ∀ i, i < A.a.length → σ i = σ' i) : Encl A σ x ↔ Encl A σ' x := by
  unfold Encl; rw [lin_congr_length A.a h]

/-- Finishing step shared by the rounded operations: an error bound at scale `k·D` and a
radius `⌈T / k⌉`. -/
theorem encl_of_scaled {C : Form} {σ : ℕ → ℝ} {z : ℝ} {k T : ℤ} (hk : 0 < k)
    (h : |(k : ℝ) * (10 ^ 12 * z - ((C.c : ℝ) + lin C.a σ))| ≤ (T : ℝ))
    (hr : C.r = ceilDiv T k) :
    Encl C σ z := by
  rw [encl_iff, hr]
  apply abs_le_ceilDiv hk
  rw [abs_mul, abs_of_pos (by exact_mod_cast hk : (0 : ℝ) < k)] at h
  linarith

/-! ### Bounds -/

theorem lo_le {A : Form} {σ : ℕ → ℝ} {x : ℝ} (hσ : Val σ) (h : Encl A σ x) :
    ofFx (lo A) ≤ x := by
  rw [encl_iff] at h
  have h1 := abs_lin_le hσ A.a
  rw [abs_le] at h h1
  have : ((lo A : ℤ) : ℝ) ≤ 10 ^ 12 * x := by
    simp only [lo]; push_cast; linarith
  simp only [ofFx]; rw [div_le_iff₀ (by norm_num)]; linarith

theorem le_hi {A : Form} {σ : ℕ → ℝ} {x : ℝ} (hσ : Val σ) (h : Encl A σ x) :
    x ≤ ofFx (hi A) := by
  rw [encl_iff] at h
  have h1 := abs_lin_le hσ A.a
  rw [abs_le] at h h1
  have : 10 ^ 12 * x ≤ ((hi A : ℤ) : ℝ) := by
    simp only [hi]; push_cast; linarith
  simp only [ofFx]; rw [le_div_iff₀ (by norm_num)]; linarith

/-! ### Exact operations (§3.1) -/

@[simp] theorem const_a_length (c : ℤ) (L : ℕ) : (const c L).a.length = L := by simp [const]
@[simp] theorem add_a_length (A B : Form) :
    (add A B).a.length = min A.a.length B.a.length := by simp [add]
@[simp] theorem sub_a_length (A B : Form) :
    (sub A B).a.length = min A.a.length B.a.length := by simp [sub]
@[simp] theorem neg_a_length (A : Form) : (neg A).a.length = A.a.length := by simp [neg]
@[simp] theorem addConst_a_length (A : Form) (k : ℤ) :
    (addConst A k).a.length = A.a.length := rfl
@[simp] theorem scale_a_length (A : Form) (num den : ℤ) :
    (scale A num den).a.length = A.a.length := by simp [scale, mulList]
@[simp] theorem cross_length (A B : Form) :
    (cross A B).length = min A.a.length B.a.length := by simp [cross]
@[simp] theorem mul_a_length (A B : Form) (rule : Rule) :
    (mul A B rule).a.length = min A.a.length B.a.length := by
  cases rule <;> simp [mul]
@[simp] theorem sqr_a_length (A : Form) (rule : Rule) : (sqr A rule).a.length = A.a.length := by
  cases rule <;> simp [sqr, mulList]

theorem const_encl (c : ℤ) (L : ℕ) (σ : ℕ → ℝ) : Encl (const c L) σ (ofFx c) := by
  simp [Encl, const]

theorem add_encl {A B : Form} {σ : ℕ → ℝ} {x y : ℝ} (hl : A.a.length = B.a.length)
    (hA : Encl A σ x) (hB : Encl B σ y) : Encl (add A B) σ (x + y) := by
  rw [encl_iff] at *
  simp only [add, lin_add _ _ σ hl]
  push_cast
  calc _ = |(10 ^ 12 * x - (A.c + lin A.a σ)) + (10 ^ 12 * y - (B.c + lin B.a σ))| := by
        ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hA hB)

theorem sub_encl {A B : Form} {σ : ℕ → ℝ} {x y : ℝ} (hl : A.a.length = B.a.length)
    (hA : Encl A σ x) (hB : Encl B σ y) : Encl (sub A B) σ (x - y) := by
  rw [encl_iff] at *
  simp only [sub, lin_sub _ _ σ hl]
  push_cast
  calc _ = |(10 ^ 12 * x - (A.c + lin A.a σ)) - (10 ^ 12 * y - (B.c + lin B.a σ))| := by
        ring_nf
    _ ≤ _ := (abs_sub _ _).trans (add_le_add hA hB)

theorem neg_encl {A : Form} {σ : ℕ → ℝ} {x : ℝ} (hA : Encl A σ x) : Encl (neg A) σ (-x) := by
  rw [encl_iff] at *
  simp only [neg, lin_neg]
  push_cast
  calc _ = |-(10 ^ 12 * x - (A.c + lin A.a σ))| := by ring_nf
    _ ≤ _ := by rw [abs_neg]; exact hA

theorem addConst_encl {A : Form} {σ : ℕ → ℝ} {x : ℝ} (k : ℤ) (hA : Encl A σ x) :
    Encl (addConst A k) σ (x + ofFx k) := by
  rw [encl_iff] at *
  simp only [addConst, ofFx]
  push_cast
  calc _ = |10 ^ 12 * x - (A.c + lin A.a σ)| := by ring_nf
    _ ≤ _ := hA

/-! ### `scale` (§3.2) -/

theorem scale_encl {A : Form} {σ : ℕ → ℝ} {x : ℝ} (hσ : Val σ) (num : ℤ) {den : ℤ}
    (hden : 0 < den) (hA : Encl A σ x) : Encl (scale A num den) σ (x * num / den) := by
  rw [encl_iff] at hA
  have hden' : (den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
  have h0 := rnd_real (A.c * num) den
  have h1 := lin_roundList hσ den (mulList num A.a)
  rw [lin_mulList] at h1
  set E := 10 ^ 12 * x - (A.c + lin A.a σ) with hE
  set q0 := (rnd (A.c * num) den).1
  set e0 := (rnd (A.c * num) den).2
  set qa := (roundList den (mulList num A.a)).1
  set ea := (roundList den (mulList num A.a)).2
  have h2 : |(num : ℝ) * E| ≤ |(num : ℝ)| * A.r := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hA (abs_nonneg _)
  apply encl_of_scaled (k := den) (T := iabs num * A.r + e0 + ea) hden _ rfl
  have key : (den : ℝ) * (10 ^ 12 * (x * num / den) - (q0 + lin qa σ)) =
      ((A.c * num : ℤ) - q0 * den) + ((num : ℝ) * lin A.a σ - den * lin qa σ) + num * E := by
    rw [hE]; push_cast; field_simp; ring
  show |(den : ℝ) * (10 ^ 12 * (x * num / den) - ((q0 : ℝ) + lin qa σ))| ≤ _
  rw [key, iabs_eq]
  have b0 := abs_le.mp (le_of_eq h0)
  have b1 := abs_le.mp h1
  have b2 := abs_le.mp h2
  push_cast at b0 b1 b2 ⊢
  rw [abs_le]; constructor <;> linarith

/-! ### Products (§3.3, §3.4) -/

theorem lin_cross {A B : Form} (σ : ℕ → ℝ) (hl : A.a.length = B.a.length) :
    lin (cross A B) σ = A.c * lin B.a σ + B.c * lin A.a σ := by
  unfold cross
  rw [lin_zipWith (α := B.c) (β := A.c) (fun x y => by push_cast; ring) _ _ σ hl]
  ring

/-- The common decomposition of a product: with `X = c_A + L_A + E_A` and
`Y = c_B + L_B + E_B` at scale `D`, the remainder terms `(c_A + L_A)·E_B + (c_B + L_B)·E_A +
E_A·E_B` are bounded by `(|c_A| + Σ|a_A|)·r_B + (|c_B| + Σ|a_B|)·r_A + r_A·r_B`. -/
theorem prod_rem_le {cA cB LA LB EA EB sA sB rA rB : ℝ} (hLA : |LA| ≤ sA) (hLB : |LB| ≤ sB)
    (hEA : |EA| ≤ rA) (hEB : |EB| ≤ rB) :
    |(cA + LA) * EB + (cB + LB) * EA + EA * EB| ≤
      (|cA| + sA) * rB + (|cB| + sB) * rA + rA * rB := by
  have h1 := abs_mul_le_of ((abs_add_le cA LA).trans
    (by linarith : |cA| + |LA| ≤ |cA| + sA)) hEB
  have h2 := abs_mul_le_of ((abs_add_le cB LB).trans
    (by linarith : |cB| + |LB| ≤ |cB| + sB)) hEA
  have h3 := abs_mul_le_of hEA hEB
  exact (abs_add_three _ _ _).trans (by linarith)

theorem mul_encl {A B : Form} {σ : ℕ → ℝ} {x y : ℝ} (hσ : Val σ) (rule : Rule)
    (hl : A.a.length = B.a.length) (hA : Encl A σ x) (hB : Encl B σ y) :
    Encl (mul A B rule) σ (x * y) := by
  rw [encl_iff] at hA hB
  have hLA := abs_lin_le hσ A.a
  have hLB := abs_lin_le hσ B.a
  have hcr := lin_roundList hσ NetCheck.D (cross A B)
  rw [lin_cross σ hl, D_cast] at hcr
  obtain ⟨T, hT1, hT2, hT3⟩ := lin_mul_lin_split hσ A.a B.a hl
  set LA := lin A.a σ
  set LB := lin B.a σ
  set EA := 10 ^ 12 * x - (A.c + LA) with hEA
  set EB := 10 ^ 12 * y - (B.c + LB) with hEB
  have hrem := prod_rem_le (cA := (A.c : ℝ)) (cB := B.c) hLA hLB hA hB
  have hX : 10 ^ 12 * x = A.c + LA + EA := by rw [hEA]; ring
  have hY : 10 ^ 12 * y = B.c + LB + EB := by rw [hEB]; ring
  set qa := (roundList NetCheck.D (cross A B)).1
  set ea := (roundList NetCheck.D (cross A B)).2
  have b1 := abs_le.mp hcr
  have b3 := abs_le.mp hrem
  cases rule with
  | plain =>
    have h0 := rnd_real (A.c * B.c) NetCheck.D
    set q0 := (rnd (A.c * B.c) NetCheck.D).1
    set e0 := (rnd (A.c * B.c) NetCheck.D).2
    have b2 := abs_le.mp (abs_mul_le_of hLA hLB)
    apply encl_of_scaled (k := NetCheck.D)
      (T := iabs A.c * B.r + iabs B.c * A.r + (sumAbs A.a + A.r) * (sumAbs B.a + B.r) + e0 + ea)
      D_pos _ rfl
    have key : ((NetCheck.D : ℤ) : ℝ) * (10 ^ 12 * (x * y) - (q0 + lin qa σ)) =
        (((A.c * B.c : ℤ) : ℝ) - q0 * ((NetCheck.D : ℤ) : ℝ)) +
        ((A.c * LB + B.c * LA) - 10 ^ 12 * lin qa σ) + LA * LB +
        ((A.c + LA) * EB + (B.c + LB) * EA + EA * EB) := by
      rw [D_cast]; push_cast
      linear_combination (10 ^ 12 * y) * hX + ((A.c : ℝ) + LA + EA) * hY
    show |((NetCheck.D : ℤ) : ℝ) * (10 ^ 12 * (x * y) - ((q0 : ℝ) + lin qa σ))| ≤ _
    rw [key, iabs_eq, iabs_eq]
    have b0 := abs_le.mp (le_of_eq h0)
    push_cast [D_cast] at b0 b1 b2 b3 ⊢
    rw [abs_le]; constructor <;> linarith
  | tight =>
    set t := List.zipWith (· * ·) A.a B.a
    have h0 := rnd_real (2 * A.c * B.c + sumPos t + sumNeg t) (2 * NetCheck.D)
    set q0 := (rnd (2 * A.c * B.c + sumPos t + sumNeg t) (2 * NetCheck.D)).1
    set e0 := (rnd (2 * A.c * B.c + sumPos t + sumNeg t) (2 * NetCheck.D)).2
    have hk : (0 : ℤ) < 2 * NetCheck.D := by decide
    apply encl_of_scaled (k := 2 * NetCheck.D)
      (T := 2 * (iabs A.c * B.r + iabs B.c * A.r + sumAbs A.a * sumAbs B.a -
          (sumPos t - sumNeg t) + sumAbs A.a * B.r + sumAbs B.a * A.r + A.r * B.r) +
          (sumPos t - sumNeg t) + e0 + 2 * ea) hk _ rfl
    have key : ((2 * NetCheck.D : ℤ) : ℝ) * (10 ^ 12 * (x * y) - (q0 + lin qa σ)) =
        (((2 * A.c * B.c + sumPos t + sumNeg t : ℤ) : ℝ) - q0 * ((2 * NetCheck.D : ℤ) : ℝ)) +
        2 * ((A.c * LB + B.c * LA) - 10 ^ 12 * lin qa σ) +
        (2 * T - sumPos t - sumNeg t) + 2 * (LA * LB - T) +
        2 * ((A.c + LA) * EB + (B.c + LB) * EA + EA * EB) := by
      push_cast
      rw [D_cast]
      linear_combination (2 * 10 ^ 12 * y) * hX + (2 * ((A.c : ℝ) + LA + EA)) * hY
    show |((2 * NetCheck.D : ℤ) : ℝ) * (10 ^ 12 * (x * y) - ((q0 : ℝ) + lin qa σ))| ≤ _
    rw [key, iabs_eq, iabs_eq]
    have b0 := abs_le.mp (le_of_eq h0)
    have b2 := abs_le.mp hT3
    push_cast [D_cast] at b0 b1 b2 b3 hT1 hT2 ⊢
    rw [abs_le]; constructor <;> linarith

/-- `sqr A rule` (§3.5). -/
theorem sqr_encl {A : Form} {σ : ℕ → ℝ} {x : ℝ} (hσ : Val σ) (rule : Rule)
    (hA : Encl A σ x) : Encl (sqr A rule) σ (x * x) := by
  cases rule with
  | plain => exact mul_encl hσ .plain rfl hA hA
  | tight =>
    rw [encl_iff] at hA
    have hLA := abs_lin_le hσ A.a
    have hcr := lin_roundList hσ NetCheck.D (mulList (2 * A.c) A.a)
    rw [lin_mulList, D_cast] at hcr
    set LA := lin A.a σ
    set EA := 10 ^ 12 * x - (A.c + LA) with hEA
    set R := sumAbs A.a + A.r
    have hR : |LA + EA| ≤ (R : ℝ) := by
      simp only [R]; push_cast; exact (abs_add_le _ _).trans (by linarith)
    have hR2 : |2 * (LA + EA) ^ 2 - (R : ℝ) * R| ≤ (R : ℝ) * R := by
      have h1 : (LA + EA) ^ 2 ≤ (R : ℝ) * R := by
        have := mul_le_mul hR hR (abs_nonneg _) ((abs_nonneg _).trans hR)
        rw [abs_mul_abs_self] at this
        nlinarith
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (LA + EA)]
    set qa := (roundList NetCheck.D (mulList (2 * A.c) A.a)).1
    set ea := (roundList NetCheck.D (mulList (2 * A.c) A.a)).2
    have h0 := rnd_real (2 * A.c * A.c + R * R) (2 * NetCheck.D)
    set q0 := (rnd (2 * A.c * A.c + R * R) (2 * NetCheck.D)).1
    set e0 := (rnd (2 * A.c * A.c + R * R) (2 * NetCheck.D)).2
    have h4 : |4 * (A.c : ℝ) * EA| ≤ 4 * |(A.c : ℝ)| * A.r := by
      rw [abs_mul, abs_mul]; norm_num
      exact mul_le_mul_of_nonneg_left hA (by positivity)
    have hk : (0 : ℤ) < 2 * NetCheck.D := by decide
    apply encl_of_scaled (k := 2 * NetCheck.D)
      (T := 4 * iabs A.c * A.r + R * R + e0 + 2 * ea) hk _ rfl
    have hX : 10 ^ 12 * x = A.c + LA + EA := by rw [hEA]; ring
    have key : ((2 * NetCheck.D : ℤ) : ℝ) * (10 ^ 12 * (x * x) - (q0 + lin qa σ)) =
        (((2 * A.c * A.c + R * R : ℤ) : ℝ) - q0 * ((2 * NetCheck.D : ℤ) : ℝ)) +
        2 * (((2 * A.c : ℤ) : ℝ) * LA - 10 ^ 12 * lin qa σ) + 4 * (A.c : ℝ) * EA +
        (2 * (LA + EA) ^ 2 - (R : ℝ) * R) := by
      push_cast
      rw [D_cast]
      linear_combination (2 * (10 ^ 12 * x + ((A.c : ℝ) + LA + EA))) * hX
    show |((2 * NetCheck.D : ℤ) : ℝ) * (10 ^ 12 * (x * x) - ((q0 : ℝ) + lin qa σ))| ≤ _
    rw [key, iabs_eq]
    have b0 := abs_le.mp (le_of_eq h0)
    have b1 := abs_le.mp hcr
    have b2 := abs_le.mp h4
    have b3 := abs_le.mp hR2
    push_cast [D_cast] at b0 b1 b2 b3 ⊢
    rw [abs_le]; constructor <;> linarith

/-! ### `lift` (§3.6) -/

theorem lift_a (A : Form) (Lt : ℕ) :
    (lift A Lt none).a = A.a ++ List.replicate (Lt - A.a.length) 0 := rfl

@[simp] theorem lift_a_length (A : Form) (Lt : ℕ) (k : Option ℕ) :
    (lift A Lt k).a.length = max A.a.length Lt := by
  cases k with
  | none => simp [lift]; omega
  | some j => simp only [lift]; split_ifs <;> simp <;> omega

theorem lift_some_eq (A : Form) (Lt j : ℕ) :
    lift A Lt (some j) =
      if j < (A.a ++ List.replicate (Lt - A.a.length) 0).length then
        ⟨A.c, (A.a ++ List.replicate (Lt - A.a.length) 0).set j A.r, 0⟩
      else ⟨A.c, A.a ++ List.replicate (Lt - A.a.length) 0, A.r⟩ := rfl

/-- Padding with zero coefficients (`lift A Lt none`) keeps the enclosure. -/
theorem lift_none_encl {A : Form} {σ : ℕ → ℝ} {x : ℝ} (Lt : ℕ) (hA : Encl A σ x) :
    Encl (lift A Lt none) σ x := by
  unfold Encl at *
  simp only [lift, lin_append, lin_replicate_zero, add_zero]
  exact hA

/-- `lift A Lt (some j)` writes the remainder as `r·σ_j` on a fresh symbol `j`
(`A.a.length ≤ j`). There is a value `t ∈ [−1, 1]` such that every valuation that agrees
with `σ` below `A.a.length` and takes the value `t` at `j` encloses `x` by the lifted form.
(If `j ≥ Lt` the form keeps its remainder and every valuation agreeing below `A.a.length`
works.) -/
theorem lift_some_encl {A : Form} {σ : ℕ → ℝ} {x : ℝ} (Lt j : ℕ) (hj : A.a.length ≤ j)
    (hA : Encl A σ x) :
    ∃ t : ℝ, |t| ≤ 1 ∧ ∀ σ' : ℕ → ℝ, (∀ i, i < A.a.length → σ' i = σ i) → σ' j = t →
      Encl (lift A Lt (some j)) σ' x := by
  have hr := hA.r_nonneg
  rw [encl_iff] at hA
  set E := 10 ^ 12 * x - (A.c + lin A.a σ) with hE
  set pad := A.a ++ List.replicate (Lt - A.a.length) 0
  by_cases hjl : j < pad.length
  · -- the remainder becomes the coefficient of symbol `j`
    by_cases hr0 : A.r = 0
    · refine ⟨0, by simp, fun σ' h1 _ => ?_⟩
      have hE0 : E = 0 := by
        have : |E| ≤ 0 := by exact_mod_cast (hr0 ▸ hA)
        exact abs_nonpos_iff.mp this
      rw [encl_iff]
      rw [lift_some_eq, ite_eq_left_of_eq_true _ _ (eq_true hjl)]
      rw [lin_set _ _ _ _ hjl, lin_append, lin_replicate_zero, add_zero,
        lin_congr_length A.a h1]
      have hg : pad.getD j 0 = 0 := by
        simp only [pad, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right hj]
        simp only [List.getElem?_replicate]
        split_ifs <;> rfl
      rw [hg, hr0]; push_cast
      have : 10 ^ 12 * x - (A.c + (lin A.a σ + (0 - 0) * σ' j)) = E := by rw [hE]; ring
      rw [this, hE0]; simp
    · have hrpos : (0 : ℝ) < A.r := by
        exact_mod_cast lt_of_le_of_ne hr (Ne.symm hr0)
      refine ⟨E / A.r, ?_, fun σ' h1 h2 => ?_⟩
      · rw [abs_div, abs_of_pos hrpos, div_le_one hrpos]; exact hA
      rw [encl_iff]
      rw [lift_some_eq, ite_eq_left_of_eq_true _ _ (eq_true hjl)]
      rw [lin_set _ _ _ _ hjl, lin_append, lin_replicate_zero, add_zero,
        lin_congr_length A.a h1, h2]
      have hg : pad.getD j 0 = 0 := by
        simp only [pad, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right hj]
        simp only [List.getElem?_replicate]
        split_ifs <;> rfl
      rw [hg]; push_cast
      have : 10 ^ 12 * x - (A.c + (lin A.a σ + (A.r - 0) * (E / A.r))) = 0 := by
        field_simp; rw [hE]; ring
      rw [this]; simp
  · refine ⟨0, by simp, fun σ' h1 _ => ?_⟩
    rw [encl_iff]
    rw [lift_some_eq, ite_eq_right_of_eq_false _ _ (eq_false hjl)]
    rw [lin_append, lin_replicate_zero, add_zero, lin_congr_length A.a h1]
    exact hA

/-! ### Which symbols a lifted form reads -/

/-- A lifted form has nonzero coefficients only below the operand's length and at the
remainder symbol `j` (for `k = some j`). -/
theorem lift_getD_ne_zero (A : Form) (Lt : ℕ) (k : Option ℕ) (i : ℕ)
    (h : (lift A Lt k).a.getD i 0 ≠ 0) : i < A.a.length ∨ k = some i := by
  by_contra hc
  push_neg at hc
  obtain ⟨hi, hk⟩ := hc
  apply h
  have hpad : (A.a ++ List.replicate (Lt - A.a.length) 0).getD i 0 = 0 := by
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right hi]
    simp only [List.getElem?_replicate]
    split_ifs <;> rfl
  cases k with
  | none => exact hpad
  | some j =>
    rw [lift_some_eq]
    split_ifs
    · have hji : j ≠ i := fun e => hk (by rw [e])
      simp only [List.getD_eq_getElem?_getD] at hpad ⊢
      rw [List.getElem?_set_ne hji]; exact hpad
    · exact hpad

/-- A lifted form's enclosure transfers to any valuation agreeing below the operand's
length and at the remainder symbol. -/
theorem lift_encl_congr {A : Form} {Lt : ℕ} {k : Option ℕ} {σ σ' : ℕ → ℝ} {x : ℝ}
    (h : ∀ i, (i < A.a.length ∨ k = some i) → σ' i = σ i) :
    Encl (lift A Lt k) σ x ↔ Encl (lift A Lt k) σ' x :=
  encl_congr (fun i hi => (h i (lift_getD_ne_zero A Lt k i hi)).symm)

/-- `lift_none_encl` read under a valuation `σ'` agreeing with `σ` below `A.a.length`. -/
theorem lift_none_encl_of_agree {A : Form} {σ σ' : ℕ → ℝ} {x : ℝ} (Lt : ℕ)
    (hA : Encl A σ x) (h : ∀ i, i < A.a.length → σ' i = σ i) :
    Encl (lift A Lt none) σ' x :=
  (lift_encl_congr (fun i hi => by
    rcases hi with hi | hi
    · exact h i hi
    · cases hi)).mp (lift_none_encl Lt hA)

/-! ### Well-formedness: lengths preserved by every operation -/

/-- `A` has exactly `L` symbol coefficients. -/
def WF (L : ℕ) (A : Form) : Prop := A.a.length = L

theorem const_wf (c : ℤ) (L : ℕ) : WF L (const c L) := const_a_length c L

theorem add_wf {L : ℕ} {A B : Form} (hA : WF L A) (hB : WF L B) : WF L (add A B) := by
  unfold WF at *; simp [hA, hB]

theorem sub_wf {L : ℕ} {A B : Form} (hA : WF L A) (hB : WF L B) : WF L (sub A B) := by
  unfold WF at *; simp [hA, hB]

theorem neg_wf {L : ℕ} {A : Form} (hA : WF L A) : WF L (neg A) := by
  unfold WF at *; simp [hA]

theorem addConst_wf {L : ℕ} {A : Form} (k : ℤ) (hA : WF L A) : WF L (addConst A k) := hA

theorem scale_wf {L : ℕ} {A : Form} (num den : ℤ) (hA : WF L A) : WF L (scale A num den) := by
  unfold WF at *; simp [hA]

theorem mul_wf {L : ℕ} {A B : Form} (rule : Rule) (hA : WF L A) (hB : WF L B) :
    WF L (mul A B rule) := by
  unfold WF at *; simp [hA, hB]

theorem sqr_wf {L : ℕ} {A : Form} (rule : Rule) (hA : WF L A) : WF L (sqr A rule) := by
  unfold WF at *; simp [hA]

theorem lift_wf {L Lt : ℕ} {A : Form} (k : Option ℕ) (hA : WF L A) (h : L ≤ Lt) :
    WF Lt (lift A Lt k) := by
  unfold WF at *; simp [hA]; omega

end Form

end NetSound
