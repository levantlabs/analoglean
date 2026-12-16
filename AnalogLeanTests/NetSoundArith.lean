import AnalogLean.Net.Sound.QForm

/-!
# Tests: enclosure lemmas of the checker's arithmetic on concrete forms

Each example applies a soundness lemma of `AnalogLean/Net/Sound/` to concrete integers and
derives a real-number fact; the integer side is evaluated with `decide +kernel`.
-/

namespace NetSoundArithTests

open NetCheck NetSound Net

/-! ## Fixed-point primitives -/

/-- `mulDn` rounds down: `1.5 · 2 ≥ mulDn(1.5, 2) / D`. -/
example : ofFx 3000000000000 ≤ ofFx 1500000000000 * ofFx 2000000000000 := by
  have h := mulDn_le 1500000000000 2000000000000
  have e : mulDn 1500000000000 2000000000000 = 3000000000000 := by decide +kernel
  rwa [e] at h

/-- `divUp` rounds up: `1/3 ≤ 0.333333333334`. -/
example : (1 : ℝ) / 3 ≤ ofFx 333333333334 := by
  have h := le_divUp 1000000000000 (b := 3000000000000) (by decide)
  have e : divUp 1000000000000 3000000000000 = 333333333334 := by decide +kernel
  rw [e] at h
  simp only [ofFx] at h ⊢; norm_num at h ⊢

/-- `isqrt 2000000 = 1414` and `isqrtUp 2000000 = 1415` bracket `√2000000`. -/
example : 1414 * 1414 ≤ 2000000 ∧ 2000000 < 1415 * 1415 := by
  have h := isqrt_spec 2000000
  have e : isqrt 2000000 = 1414 := by decide +kernel
  rw [e] at h; exact h

example : ∀ t, 2000000 ≤ t * t → 1415 ≤ t := by
  have h := (isqrtUp_spec 2000000).2
  have e : isqrtUp 2000000 = 1415 := by decide +kernel
  rw [e] at h; exact h

/-- The `rnd` error is `|num − q·den|`. -/
example : (rnd 7 2).2 = |7 - (rnd 7 2).1 * 2| := rnd_err 7 2

/-! ## Affine forms

`A` stands for `2 + 0.1·σ₀` and `B` for `3 + 0.2·σ₁ ± 0.01` (two symbols). -/

def A : Form := ⟨2000000000000, [100000000000, 0], 0⟩
def B : Form := ⟨3000000000000, [0, 200000000000], 10000000000⟩

theorem A_encl (σ : ℕ → ℝ) : Form.Encl A σ (2 + σ 0 / 10) := by
  rw [Form.encl_iff]; simp [A]; ring_nf

theorem B_encl (σ : ℕ → ℝ) (e : ℝ) (he : |e| ≤ 1 / 100) :
    Form.Encl B σ (3 + σ 1 / 5 + e) := by
  rw [Form.encl_iff]; simp [B]
  have : 10 ^ 12 * (3 + σ 1 / 5 + e) - (3000000000000 + 200000000000 * σ 1) =
      10 ^ 12 * e := by ring
  rw [this, abs_mul]; norm_num; linarith

/-- Tight product: the checker's lower bound `5.259` holds for the real product. -/
example (σ : ℕ → ℝ) (hσ : Val σ) (e : ℝ) (he : |e| ≤ 1 / 100) :
    (5259 / 1000 : ℝ) ≤ (2 + σ 0 / 10) * (3 + σ 1 / 5 + e) := by
  have h := Form.lo_le hσ (Form.mul_encl hσ .tight (by rfl) (A_encl σ) (B_encl σ e he))
  have v : Form.lo (Form.mul A B .tight) = 5259000000000 := by decide +kernel
  rw [v] at h
  simp only [ofFx] at h; norm_num at h ⊢; linarith

/-- Plain product, upper bound. -/
example (σ : ℕ → ℝ) (hσ : Val σ) (e : ℝ) (he : |e| ≤ 1 / 100) :
    (2 + σ 0 / 10) * (3 + σ 1 / 5 + e) ≤ ofFx (Form.hi (Form.mul A B .plain)) :=
  Form.le_hi hσ (Form.mul_encl hσ .plain (by rfl) (A_encl σ) (B_encl σ e he))

/-- Tight square: `(2 + 0.1·σ₀)² ≥ 3.6`. -/
example (σ : ℕ → ℝ) (hσ : Val σ) : (36 / 10 : ℝ) ≤ (2 + σ 0 / 10) * (2 + σ 0 / 10) := by
  have h := Form.lo_le hσ (Form.sqr_encl hσ .tight (A_encl σ))
  have v : Form.lo (Form.sqr A .tight) = 3600000000000 := by decide +kernel
  rw [v] at h
  simp only [ofFx] at h; norm_num at h ⊢; linarith

/-- `scale` by `1/3`: `(2 + 0.1·σ₀)/3 ≤ 0.700000000001`. -/
example (σ : ℕ → ℝ) (hσ : Val σ) : (2 + σ 0 / 10) * 1 / 3 ≤ ofFx 700000000001 := by
  have h := Form.le_hi hσ (Form.scale_encl hσ 1 (den := 3) (by decide) (A_encl σ))
  have v : Form.hi (Form.scale A 1 3) = 700000000001 := by decide +kernel
  rw [v] at h; simpa using h

/-- Exact operations compose. -/
example (σ : ℕ → ℝ) (e : ℝ) (he : |e| ≤ 1 / 100) :
    Form.Encl (Form.addConst (Form.sub (Form.neg A) B) 5000000000000) σ
      (-(2 + σ 0 / 10) - (3 + σ 1 / 5 + e) + ofFx 5000000000000) :=
  Form.addConst_encl _ (Form.sub_encl (by decide) (Form.neg_encl (A_encl σ)) (B_encl σ e he))

example (σ : ℕ → ℝ) (e : ℝ) (he : |e| ≤ 1 / 100) :
    Form.Encl (Form.add A B) σ ((2 + σ 0 / 10) + (3 + σ 1 / 5 + e)) :=
  Form.add_encl (by decide) (A_encl σ) (B_encl σ e he)

example (L : ℕ) (σ : ℕ → ℝ) : Form.Encl (Form.const 7 L) σ (ofFx 7) := Form.const_encl 7 L σ

/-- `lift` with an auxiliary symbol: `B`'s remainder moves to symbol 3 of a length-4 form,
and any valuation agreeing with `σ` on symbols 0, 1 with the right value at 3 encloses. -/
example (σ : ℕ → ℝ) (e : ℝ) (he : |e| ≤ 1 / 100) :
    ∃ t : ℝ, |t| ≤ 1 ∧ ∀ σ' : ℕ → ℝ, σ' 0 = σ 0 → σ' 1 = σ 1 → σ' 3 = t →
      Form.Encl (Form.lift B 4 (some 3)) σ' (3 + σ 1 / 5 + e) := by
  obtain ⟨t, ht, h⟩ := Form.lift_some_encl 4 3 (by decide) (B_encl σ e he)
  refine ⟨t, ht, fun σ' h0 h1 h3 => h σ' (fun i hi => ?_) h3⟩
  have : i < 2 := by simpa [B] using hi
  interval_cases i
  · exact h0
  · exact h1

/-- The lifted form has no remainder and its symbol 3 carries `B.r`. -/
example : Form.lift B 4 (some 3) = ⟨3000000000000, [0, 200000000000, 0, 10000000000], 0⟩ := by
  decide +kernel

/-- Padding without a symbol. -/
example (σ : ℕ → ℝ) (e : ℝ) (he : |e| ≤ 1 / 100) :
    Form.Encl (Form.lift B 5 none) σ (3 + σ 1 / 5 + e) :=
  Form.lift_none_encl 5 (B_encl σ e he)

/-- `Encl`'s linear part is `Σ ofFx(a[i])·σ_i`. -/
example (a0 a1 a2 : ℤ) (σ : ℕ → ℝ) :
    lin [a0, a1, a2] σ / 10 ^ 12 = ofFx a0 * σ 0 + ofFx a1 * σ 1 + ofFx a2 * σ 2 := by
  simp [ofFx]; ring

/-- The sum library: `|Σ a_i σ_i| ≤ Σ |a_i|`. -/
example (σ : ℕ → ℝ) (hσ : Val σ) : |3 * σ 0 - 4 * σ 1| ≤ 7 := by
  have h := abs_lin_le hσ [3, -4]
  simp at h
  have : (3 : ℝ) * σ 0 - 4 * σ 1 = 3 * σ 0 + -(4 * σ 1) := by ring
  rw [this]; linarith

/-! ## Quadratic forms -/

/-- The quadratic sum reads `b` in the spec's order `(0,0), (0,1), (0,2), (1,1), (1,2), (2,2)`
(spec §3.8): diagonal entries multiply squares, the others products of two symbols. -/
example (b00 b01 b02 b11 b12 b22 : ℤ) (σ : ℕ → ℝ) :
    quad 3 [b00, b01, b02, b11, b12, b22] σ =
      b00 * σ 0 ^ 2 + b01 * σ 0 * σ 1 + b02 * σ 0 * σ 2 +
        b11 * σ 1 ^ 2 + b12 * σ 1 * σ 2 + b22 * σ 2 ^ 2 := by
  simp [quad_succ_cons]; ring

/-- Linear-only symbols (`s ≥ K`) never enter the quadratic sum. -/
example (b : List ℤ) (σ : ℕ → ℝ) : quad 2 b σ = quad 2 b (Function.update σ 5 7) :=
  quad_congr 2 b (fun i hi => by rw [Function.update_of_ne (by omega)])

/-- `A`, `B` as quadratic forms over `K = 2` product symbols (`nb = 3`). -/
def QA : QForm := QForm.ofForm A 3
def QB : QForm := QForm.ofForm B 3

theorem QA_encl (σ : ℕ → ℝ) : NetSound.QForm.Encl 2 QA σ (2 + σ 0 / 10) :=
  NetSound.QForm.ofForm_encl 2 3 (A_encl σ)

theorem QB_encl (σ : ℕ → ℝ) (e : ℝ) (he : |e| ≤ 1 / 100) :
    NetSound.QForm.Encl 2 QB σ (3 + σ 1 / 5 + e) :=
  NetSound.QForm.ofForm_encl 2 3 (B_encl σ e he)

/-- Quadratic square: exact, so `bounds` gives `[3.6, 4.41]` = the true range of
`(2 + 0.1·σ₀)²` (squares ranged in `[0, 1]`). -/
example (σ : ℕ → ℝ) (hσ : Val σ) :
    (36 / 10 : ℝ) ≤ (2 + σ 0 / 10) * (2 + σ 0 / 10) ∧
      (2 + σ 0 / 10) * (2 + σ 0 / 10) ≤ 441 / 100 := by
  have h := NetSound.QForm.mul_encl hσ (by rfl) (by rfl) (by rfl) (by rfl) (QA_encl σ) (QA_encl σ)
  have v : QForm.bounds 2 (QForm.mul 2 QA QA) = (3600000000000, 4410000000000) := by
    decide +kernel
  have h1 := NetSound.QForm.lo_le hσ h
  have h2 := NetSound.QForm.le_hi hσ h
  rw [v] at h1 h2
  simp only [ofFx] at h1 h2; norm_num at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Quadratic product with a remainder. -/
example (σ : ℕ → ℝ) (hσ : Val σ) (e : ℝ) (he : |e| ≤ 1 / 100) :
    (5259 / 1000 : ℝ) ≤ (2 + σ 0 / 10) * (3 + σ 1 / 5 + e) := by
  have h := NetSound.QForm.lo_le hσ
    (NetSound.QForm.mul_encl hσ (by rfl) (by rfl) (by rfl) (by rfl) (QA_encl σ) (QB_encl σ e he))
  have v : (QForm.bounds 2 (QForm.mul 2 QA QB)).1 = 5259000000000 := by decide +kernel
  rw [v] at h
  simp only [ofFx] at h; norm_num at h ⊢; linarith

/-- `scale` of a quadratic form, then the bound: `(2 + 0.1·σ₀)²/3 ≤ 1.47`. -/
example (σ : ℕ → ℝ) (hσ : Val σ) :
    (2 + σ 0 / 10) * (2 + σ 0 / 10) * 1 / 3 ≤ ofFx 1470000000000 := by
  have h := NetSound.QForm.le_hi hσ (NetSound.QForm.scale_encl hσ 1 (den := 3) (by decide)
    (NetSound.QForm.mul_encl hσ (by rfl) (by rfl) (by rfl) (by rfl) (QA_encl σ) (QA_encl σ)))
  have v : (QForm.bounds 2 (QForm.scale (QForm.mul 2 QA QA) 1 3)).2 = 1470000000000 := by
    decide +kernel
  rw [v] at h; simpa using h

/-- Exact operations on quadratic forms. -/
example (σ : ℕ → ℝ) (e : ℝ) (he : |e| ≤ 1 / 100) :
    NetSound.QForm.Encl 2 (QForm.addConst (QForm.sub (QForm.neg QA) (QForm.add QA QB)) 1) σ
      (-(2 + σ 0 / 10) - ((2 + σ 0 / 10) + (3 + σ 1 / 5 + e)) + ofFx 1) :=
  NetSound.QForm.addConst_encl 1 (NetSound.QForm.sub_encl (by decide) (by decide)
    (NetSound.QForm.neg_encl (QA_encl σ))
    (NetSound.QForm.add_encl (by decide) (by decide) (QA_encl σ) (QB_encl σ e he)))

/-- `lift` of a quadratic form to an auxiliary symbol `2 ≥ K`. -/
example (σ : ℕ → ℝ) (e : ℝ) (he : |e| ≤ 1 / 100) :
    ∃ t : ℝ, |t| ≤ 1 ∧ ∀ σ' : ℕ → ℝ, σ' 0 = σ 0 → σ' 1 = σ 1 → σ' 2 = t →
      NetSound.QForm.Encl 2 (QForm.lift QB 3 (some 2)) σ' (3 + σ 1 / 5 + e) := by
  obtain ⟨t, ht, h⟩ := NetSound.QForm.lift_some_encl 3 2 (by decide) (QB_encl σ e he)
  have agree : ∀ σ' : ℕ → ℝ, σ' 0 = σ 0 → σ' 1 = σ 1 → ∀ i, i < 2 → σ' i = σ i := by
    intro σ' h0 h1 i hi
    interval_cases i
    · exact h0
    · exact h1
  refine ⟨t, ht, fun σ' h0 h1 h3 => h σ' (fun i hi => agree σ' h0 h1 i (by simpa [QB, B,
    QForm.ofForm] using hi)) (agree σ' h0 h1) h3⟩

example : QForm.lift QB 3 (some 2) =
    ⟨3000000000000, [0, 200000000000, 10000000000], [0, 0, 0], 0⟩ := by decide +kernel

/-- Shape bookkeeping with `WF`: the square of a sum of well-formed forms is well formed,
and `mul_encl_wf` takes the shapes as `WF`. -/
example (σ : ℕ → ℝ) (hσ : Val σ) (e : ℝ) (he : |e| ≤ 1 / 100) :
    NetSound.QForm.WF 2 2 (QForm.mul 2 (QForm.add QA QB) (QForm.add QA QB)) ∧
      NetSound.QForm.Encl 2 (QForm.mul 2 (QForm.add QA QB) (QForm.add QA QB)) σ
        (((2 + σ 0 / 10) + (3 + σ 1 / 5 + e)) * ((2 + σ 0 / 10) + (3 + σ 1 / 5 + e))) := by
  have wA : NetSound.QForm.WF 2 2 QA := NetSound.QForm.ofForm_wf rfl
  have wB : NetSound.QForm.WF 2 2 QB := NetSound.QForm.ofForm_wf rfl
  have w := NetSound.QForm.add_wf wA wB
  exact ⟨NetSound.QForm.mul_wf w w, NetSound.QForm.mul_encl_wf hσ w w
    (NetSound.QForm.add_encl (by rw [wA.1, wB.1]) (by rw [wA.2, wB.2]) (QA_encl σ) (QB_encl σ e he))
    (NetSound.QForm.add_encl (by rw [wA.1, wB.1]) (by rw [wA.2, wB.2]) (QA_encl σ) (QB_encl σ e he))⟩

/-- Adding an aux symbol to a valuation keeps an earlier lifted form enclosed: `B` lifted
with its remainder at symbol 3 reads only symbols 0, 1, 3, so setting symbol 4 changes
nothing. -/
example (σ : ℕ → ℝ) (x : ℝ) (h : Form.Encl (Form.lift B 5 (some 3)) σ x) (t : ℝ) :
    Form.Encl (Form.lift B 5 (some 3)) (Function.update σ 4 t) x :=
  (Form.lift_encl_congr (fun i hi => by
    rcases hi with hi | hi
    · have : i < 2 := by simpa [B] using hi
      rw [Function.update_of_ne (by omega)]
    · cases hi; rw [Function.update_of_ne (by omega)])).mp h

/-- Extending a valuation with new symbols keeps it a valuation. -/
example (σ : ℕ → ℝ) (hσ : Val σ) : Val (fun i => if i < 3 then σ i else 0) :=
  hσ.extend (fun _ => by simp) 3

end NetSoundArithTests
