import AnalogLean.Net.Dev.BWBox
import AnalogLean.Net.Dev.FreqPMSound

/-!
# The bandwidth check (spec §20): one slice (proof side)

The real `2n` system of a slice with the source coupling on the right-hand side: `K·z = −r`
with `K = pmK kind J C s` and `r = bwR kind b c_u s`, `(b, s·c_u)` for an `ω` slice and
`(c_u, −s·b)` for a `μ` slice. Solving it solves `(J + jωC)·x = −(b + jω·c_u)` at
`ω = pmOmega kind s` (`acM_of_bw_slice`), so the enclosure of a passing slice gives the transfer
function `TransferAtCM` with its real and imaginary parts in the enclosure
(`transferAtCM_of_slice`) and `|z|²` between the checker's `ℓ` and `h` (`magLH_sound`).

The checker's entries enclose the system: `sliceA2`/`muA2` the matrix (`sliceA2_jok`,
`muA2_jok`), `sliceB`/`muB` the `b` part (`sliceB_rok`, `muB_rok`) and `cuOmega`/`cuMu` the `c_u`
part for every `c_u` in the box (`cuOmega_rok`, `cuMu_rok`). Slice theorems: `omegaMag_soundM`,
`muMag_soundM`.
-/

namespace NetSound

open NetCheck Net Matrix Complex NetCheck.Dev

variable {n r nx : ℕ}

/-! ## The right-hand side with the source coupling -/

/-- The right-hand side `r` of a bandwidth slice (`K·z = −r`): `(b, s·c_u)` for an `ω` slice,
`(c_u, −s·b)` for a `μ` slice. -/
noncomputable def bwR : SliceKind → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → Fin (n + n) → ℝ
  | .omega, b, cu, s => Sum.elim b (fun i => s * cu i) ∘ blkE.symm
  | .mu, b, cu, s => Sum.elim cu (fun i => -(s * b i)) ∘ blkE.symm

theorem neg_bwR_omega (b cu : Fin n → ℝ) (s : ℝ) :
    -bwR .omega b cu s = reIm (fun i => -((b i : ℂ) + ((s * cu i : ℝ) : ℂ) * I)) ∘ blkE.symm := by
  funext j
  simp only [bwR, Function.comp_apply, Pi.neg_apply]
  generalize blkE.symm j = t
  cases t <;> simp [reIm]

theorem neg_bwR_mu (b cu : Fin n → ℝ) (s : ℝ) :
    -bwR .mu b cu s = reIm (fun i => -(cu i : ℂ) + ((s * b i : ℝ) : ℂ) * I) ∘ blkE.symm := by
  funext j
  simp only [bwR, Function.comp_apply, Pi.neg_apply]
  generalize blkE.symm j = t
  cases t <;> simp [reIm]

/-- **The complex system of a bandwidth slice** (`ω`, or `μ` with `s > 0`): `K·z = −bwR` ⇒
`(M + jωC)·x = −(b + jω·c_u)` at `ω = pmOmega kind s`, with `x` read off `z`. -/
theorem acM_of_bw_slice (M C : Matrix (Fin n) (Fin n) ℝ) (b cu : Fin n → ℝ) (kind : SliceKind)
    (s : ℝ) (hs : kind = .mu → 0 < s) (z : Fin (n + n) → ℝ)
    (hU : IsUnit (pmK kind M C s)) (hz : pmK kind M C s *ᵥ z = -bwR kind b cu s) :
    ∃ xc : Fin n → ℂ, IsUnit (acM M C (pmOmega kind s)) ∧
      acM M C (pmOmega kind s) *ᵥ xc =
        (fun i => -((b i : ℂ) + ((pmOmega kind s * cu i : ℝ) : ℂ) * I)) ∧
      ∀ i, (xc i).re = z (reIx i) ∧ (xc i).im = z (imIx i) := by
  cases kind with
  | omega =>
    simp only [pmK, pmOmega] at hU hz ⊢
    rw [neg_bwR_omega] at hz
    exact acM_of_blkF_gen M C s _ z hU hz
  | mu =>
    have hs' := hs rfl
    simp only [pmK, pmOmega] at hU hz ⊢
    rw [neg_bwR_mu] at hz
    obtain ⟨xc, hUc, hsc, hp⟩ := acM_of_blkF_gen C (-M) s _ z hU hz
    have hμ : s * s⁻¹ = 1 := mul_inv_cancel₀ hs'.ne'
    have hk := acM_mu M C hμ
    have hc : (-((s : ℂ) * I)) ≠ 0 := by
      simp [hs'.ne', Complex.I_ne_zero]
    refine ⟨xc, ?_, ?_, hp⟩
    · rw [hk, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul] at hUc
      rw [Matrix.isUnit_iff_isUnit_det]
      rw [isUnit_iff_ne_zero] at hUc ⊢
      exact right_ne_zero_of_mul hUc
    · rw [hk, Matrix.smul_mulVec] at hsc
      apply smul_right_injective _ hc
      dsimp only
      rw [hsc]
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      have hμc : (s : ℂ) * (s : ℂ)⁻¹ = 1 := by exact_mod_cast hμ
      push_cast
      linear_combination (cu i : ℂ) * hμc + (-(s : ℂ) * (s : ℂ)⁻¹ * (cu i : ℂ)) * Complex.I_sq

/-! ## The point theorem -/

variable {Md : DevModel} {Cd : DevCheck} (Kt : Contract Md Cd)

/-- **Point version for a bandwidth slice.** Strict guards at `x`, the enclosure bounds of the
slice's system with the source coupling `cu` ⇒ the transfer function `z` from `k` to `o` at
`ω = pmOmega kind s` exists and its real and imaginary parts lie within `w` of `x̃` at `o`. -/
theorem transferAtCM_of_slice (N : Netlist n r nx) (p : Params nx) (k : Fin nx)
    (hk : ExtFree Md N k.val) (o : Fin n) (regs : List Region) (x : Fin n → ℝ)
    (hG : GuardsM Kt N p regs x) (C : Matrix (Fin n) (Fin n) ℝ) (cu : Fin n → ℝ)
    (kind : SliceKind) (s : ℝ) (hs : kind = .mu → 0 < s) (Fc : FreqCert n)
    (Bm : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) (R : Fin (n + n) → ℝ) (hw : ∀ i, 0 < Fc.w i)
    (hq : Fc.q < 1) (hBq : ∀ i, (Bm *ᵥ Fc.w) i ≤ Fc.q * Fc.w i)
    (hself : ∀ i, R i + (Bm *ᵥ Fc.w) i ≤ Fc.w i)
    (hb : EnclBounds (pmK kind (jacMM Kt N p regs x) C s)
      (bwR kind (extDerM Kt N p regs x k) cu s) Fc.C Fc.xt Bm R) :
    ∃ z, TransferAtCM Md N p x k o C cu (pmOmega kind s) z ∧
      |z.re - Fc.xt (reIx o)| ≤ Fc.w (reIx o) ∧ |z.im - Fc.xt (imIx o)| ≤ Fc.w (imIx o) := by
  obtain ⟨hB, hR⟩ := hb
  obtain ⟨z, hU, hz, hbd⟩ := encl_solve _ Fc.C Bm _ Fc.xt Fc.w R Fc.q hw hq hB hR hBq hself
  obtain ⟨xc, hUa, hsys, hparts⟩ := acM_of_bw_slice _ C _ cu kind s hs z hU hz
  refine ⟨xc o, ⟨fderiv ℝ (residualTagM Kt N p regs) x, extDerM Kt N p regs x k, xc,
    residualM_hasFDerivAt Kt N p regs x hG, residualM_ext_hasDerivAt Kt N p regs k hk x hG,
    hUa, hsys, rfl⟩, ?_, ?_⟩
  · rw [(hparts o).1]; exact hbd _
  · rw [(hparts o).2]; exact hbd _

/-! ## The squared magnitudes -/

/-- **`ℓ` and `h` bound `|z|²`** (scale `D² = 10²⁴`) when the real and imaginary parts of `z` lie
within `u` of `x̃` at `o` and `n + o`. -/
theorem magLH_sound {o : ℕ} {x u : List ℤ} {z : ℂ} (hu0 : 0 ≤ u.getD o 0)
    (hu1 : 0 ≤ u.getD (n + o) 0) (hre : |z.re - ofFx (x.getD o 0)| ≤ ofFx (u.getD o 0))
    (him : |z.im - ofFx (x.getD (n + o) 0)| ≤ ofFx (u.getD (n + o) 0)) :
    ((BW.magLH n o x u).1 : ℝ) / 10 ^ 24 ≤ ‖z‖ ^ 2 ∧
      ‖z‖ ^ 2 ≤ ((BW.magLH n o x u).2 : ℝ) / 10 ^ 24 := by
  set xr := x.getD o 0
  set xi := x.getD (n + o) 0
  set ur := u.getD o 0
  set ui := u.getD (n + o) 0
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hD : (0 : ℝ) < 10 ^ 12 := by norm_num
  have hre' := abs_le.mp hre
  have him' := abs_le.mp him
  simp only [ofFx] at hre' him'
  constructor
  · have hr := dist0_eq xr ur hu0
    have hi := dist0_eq xi ui hu1
    have m1 : magLo (((xr : ℝ) - ur) / 10 ^ 12) (((xr : ℝ) + ur) / 10 ^ 12) ^ 2 ≤ z.re ^ 2 :=
      magLo_sq_le (by rw [sub_div]; linarith) (by rw [add_div]; linarith)
    have m2 : magLo (((xi : ℝ) - ui) / 10 ^ 12) (((xi : ℝ) + ui) / 10 ^ 12) ^ 2 ≤ z.im ^ 2 :=
      magLo_sq_le (by rw [sub_div]; linarith) (by rw [add_div]; linarith)
    rw [magLo_scale, ← hr] at m1
    rw [magLo_scale, ← hi] at m2
    simp only [BW.magLH]
    push_cast
    rw [hn]
    have e : ((dist0 xr ur : ℝ) * dist0 xr ur + (dist0 xi ui : ℝ) * dist0 xi ui) / 10 ^ 24 =
        ((dist0 xr ur : ℝ) / 10 ^ 12) ^ 2 + ((dist0 xi ui : ℝ) / 10 ^ 12) ^ 2 := by ring
    rw [e]
    linarith
  · have b1 : |z.re| ≤ (|(xr : ℝ)| + ur) / 10 ^ 12 := by
      rw [abs_le]
      have := neg_abs_le (xr : ℝ)
      have := le_abs_self (xr : ℝ)
      constructor
      · rw [le_div_iff₀ hD] at *
        nlinarith
      · nlinarith
    have b2 : |z.im| ≤ (|(xi : ℝ)| + ui) / 10 ^ 12 := by
      rw [abs_le]
      have := neg_abs_le (xi : ℝ)
      have := le_abs_self (xi : ℝ)
      constructor
      · nlinarith
      · nlinarith
    have s1 : z.re ^ 2 ≤ ((|(xr : ℝ)| + ur) / 10 ^ 12) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b1 2
    have s2 : z.im ^ 2 ≤ ((|(xi : ℝ)| + ui) / 10 ^ 12) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b2 2
    simp only [BW.magLH, iabs_eq]
    push_cast
    rw [hn]
    have e : ((|(xr : ℝ)| + ur) * (|(xr : ℝ)| + ur) + (|(xi : ℝ)| + ui) * (|(xi : ℝ)| + ui)) /
        10 ^ 24 = ((|(xr : ℝ)| + ur) / 10 ^ 12) ^ 2 + ((|(xi : ℝ)| + ui) / 10 ^ 12) ^ 2 := by ring
    rw [e]
    linarith

/-- The band verdict: `a²·h₀ ≤ ℓ` with `|z₀|² ≤ h₀` and `ℓ ≤ |z|²` gives `a·|z₀| ≤ |z|`. -/
theorem bandOk_sound {a : ℚ} (ha : 0 < a) {h0 l : ℤ} (hb : BW.bandOk a h0 l = true) {z0 z : ℂ}
    (h1 : ‖z0‖ ^ 2 ≤ (h0 : ℝ) / 10 ^ 24) (h2 : (l : ℝ) / 10 ^ 24 ≤ ‖z‖ ^ 2) :
    (a : ℝ) * ‖z0‖ ≤ ‖z‖ := by
  simp only [BW.bandOk, decide_eq_true_eq] at hb
  have hb' : ((a.num : ℝ) * a.num * h0) ≤ ((a.den : ℝ) * a.den * l) := by exact_mod_cast hb
  have hd : (0 : ℝ) < a.den := by exact_mod_cast a.den_pos
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hav : (a : ℝ) = a.num / a.den := by rw [Rat.cast_def]
  have hsq : ((a : ℝ) * ‖z0‖) ^ 2 ≤ ‖z‖ ^ 2 := by
    have e1 : ((a : ℝ) * ‖z0‖) ^ 2 = (a : ℝ) ^ 2 * ‖z0‖ ^ 2 := by ring
    have e2 : (a : ℝ) ^ 2 * ((h0 : ℝ) / 10 ^ 24) = ((a.num : ℝ) * a.num * h0) / (a.den * a.den) /
        10 ^ 24 := by rw [hav]; field_simp
    have e3 : ((a.num : ℝ) * a.num * h0) / (a.den * a.den) ≤ l := by
      rw [div_le_iff₀ (by positivity)]; linarith
    calc ((a : ℝ) * ‖z0‖) ^ 2 = (a : ℝ) ^ 2 * ‖z0‖ ^ 2 := e1
      _ ≤ (a : ℝ) ^ 2 * ((h0 : ℝ) / 10 ^ 24) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = ((a.num : ℝ) * a.num * h0) / (a.den * a.den) / 10 ^ 24 := e2
      _ ≤ (l : ℝ) / 10 ^ 24 := by gcongr
      _ ≤ ‖z‖ ^ 2 := h2
  exact (sq_le_sq₀ (mul_nonneg ha'.le (norm_nonneg _)) (norm_nonneg _)).1 hsq

/-- The peak verdict: `h ≤ b²·ℓ₀` with `|z|² ≤ h` and `ℓ₀ ≤ |z₀|²` gives `|z| ≤ b·|z₀|`. -/
theorem peakOk_sound {b : ℚ} (hb0 : 0 ≤ b) {l0 h : ℤ} (hb : BW.peakOk b l0 h = true) {z0 z : ℂ}
    (h1 : ‖z‖ ^ 2 ≤ (h : ℝ) / 10 ^ 24) (h2 : (l0 : ℝ) / 10 ^ 24 ≤ ‖z0‖ ^ 2) :
    ‖z‖ ≤ (b : ℝ) * ‖z0‖ := by
  simp only [BW.peakOk, decide_eq_true_eq] at hb
  have hb' : ((b.den : ℝ) * b.den * h) ≤ ((b.num : ℝ) * b.num * l0) := by exact_mod_cast hb
  have hd : (0 : ℝ) < b.den := by exact_mod_cast b.den_pos
  have hb0' : (0 : ℝ) ≤ b := by exact_mod_cast hb0
  have hbv : (b : ℝ) = b.num / b.den := by rw [Rat.cast_def]
  have hsq : ‖z‖ ^ 2 ≤ ((b : ℝ) * ‖z0‖) ^ 2 := by
    have e2 : (b : ℝ) ^ 2 * ((l0 : ℝ) / 10 ^ 24) = ((b.num : ℝ) * b.num * l0) / (b.den * b.den) /
        10 ^ 24 := by rw [hbv]; field_simp
    have e3 : (h : ℝ) ≤ ((b.num : ℝ) * b.num * l0) / (b.den * b.den) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc ‖z‖ ^ 2 ≤ (h : ℝ) / 10 ^ 24 := h1
      _ ≤ ((b.num : ℝ) * b.num * l0) / (b.den * b.den) / 10 ^ 24 := by gcongr
      _ = (b : ℝ) ^ 2 * ((l0 : ℝ) / 10 ^ 24) := e2.symm
      _ ≤ (b : ℝ) ^ 2 * ‖z0‖ ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = ((b : ℝ) * ‖z0‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb0' (norm_nonneg _))).1 hsq

/-! ## The source-coupling entries enclose the `c_u` part -/

theorem ROK.single {Lt : ℕ} {σ : ℕ → ℝ} {j : ℕ} {F : NetCheck.Form} {v : ℝ} (hj : j < n)
    (hE : Form.Encl F σ v) (hW : Form.WF Lt F) :
    ROK (n := n) Lt σ [(j, F)] (fun i => if i.val = j then v else 0) := by
  refine ⟨[(j, F, v)], rfl, by simp [hj, hE, hW], fun i => ?_⟩
  by_cases h : i.val = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem sum_range_ite (v : ℕ → ℝ) (i : ℕ) :
    ∀ m : ℕ, ((List.range m).map fun i' => if i' = i then v i' else 0).sum =
      if i < m then v i else 0
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_ite v i m]
    by_cases h1 : i < m
    · have : m ≠ i := by omega
      simp [h1, this, show i < m + 1 by omega]
    · by_cases h2 : i = m
      · subst h2; simp
      · have : m ≠ i := fun e => h2 e.symm
        simp [h1, this, show ¬ i < m + 1 by omega]

/-- A real vector read at natural indices (`0` outside). -/
noncomputable def vecN (v : Fin n → ℝ) (i : ℕ) : ℝ := if h : i < n then v ⟨i, h⟩ else 0

theorem vecN_fin (v : Fin n → ℝ) (i : Fin n) : vecN v i.val = v i := by simp [vecN, i.isLt]

theorem cu_zero_of_box {cuc cur : List ℚ} {cu : Fin n → ℝ}
    (hcu : ∀ i : Fin n, |cu i - (cuc.getD i.val 0 : ℝ)| ≤ (cur.getD i.val 0 : ℝ)) {i : ℕ}
    (hc : cuc.getD i 0 = 0 ∧ cur.getD i 0 = 0) : vecN cu i = 0 := by
  unfold vecN
  split_ifs with hi
  · have := hcu ⟨i, hi⟩
    simp only [hc.1, hc.2, Rat.cast_zero, sub_zero] at this
    exact abs_nonpos_iff.mp this
  · rfl

/-- **`cuOmega` encloses the `ω·c_u` rows** for every `c_u` in the box, at `ω ∈ [wa, wb]`. -/
theorem cuOmega_rok {Lt : ℕ} {σ : ℕ → ℝ} (cuc cur : List ℚ) (cu : Fin n → ℝ)
    (hcu : ∀ i : Fin n, |cu i - (cuc.getD i.val 0 : ℝ)| ≤ (cur.getD i.val 0 : ℝ))
    (wa wb : ℕ) (hab : wa < wb) (ω : ℝ) (hω0 : 0 ≤ ω) (hωb : ω ≤ wb)
    (hε : σ Lt = (ω - (((((wa + wb : ℕ) : ℚ) / 2 : ℚ)) : ℝ)) / (((((wb - wa : ℕ) : ℚ) / 2 : ℚ)) : ℝ))
    (h1 : |σ Lt| ≤ 1) :
    ROK (n := n + n) (Lt + 1) σ (BW.cuOmega n Lt cuc cur wa wb)
      (fun I => -(Sum.elim (0 : Fin n → ℝ) (fun i => ω * cu i) (blkE.symm I))) := by
  set wc : ℚ := ((wa + wb : ℕ) : ℚ) / 2
  set wr : ℚ := ((wb - wa : ℕ) : ℚ) / 2
  have hwr : (0 : ℝ) < (wr : ℝ) := by
    simp only [wr]; push_cast
    have : (wa : ℝ) < wb := by exact_mod_cast hab
    rw [Nat.cast_sub hab.le]; linarith
  have h := ROK.flatMap (Lt := Lt + 1) (σ := σ) (n := n + n)
    (fun i => if cuc.getD i 0 = 0 ∧ cur.getD i 0 = 0 then []
      else [(n + i, (capW2 Lt wc wr (cuc.getD i 0) (cur.getD i 0) wb).neg)])
    (fun i I => if I.val = n + i then -(ω * vecN cu i) else 0) (List.range n) (fun i hi => ?_)
  · refine (h.congr ?_)
    funext I
    refine Fin.addCases (fun i => ?_) (fun i => ?_) I
    · have hz : ∀ i', ((Fin.castAdd n i : Fin (n + n)).val = n + i') = False := fun i' => by
        simp only [Fin.val_castAdd, eq_iff_iff, iff_false]; omega
      simp only [hz, if_false, List.map_const', List.sum_replicate, smul_zero]
      simp [finSumFinEquiv_symm_apply_castAdd]
    · have e : ∀ i', ((Fin.natAdd n i : Fin (n + n)).val = n + i') = (i' = i.val) := fun i' => by
        simp only [Fin.val_natAdd, eq_iff_iff]; omega
      have hb : blkE.symm (Fin.natAdd n i : Fin (n + n)) = Sum.inr i := blkE_symm_im i
      simp only [e, hb, Sum.elim_inr]
      rw [sum_range_ite (fun i' => -(ω * vecN cu i')) i.val n]
      simp [i.isLt, vecN_fin]
  · have hin : i < n := List.mem_range.mp hi
    by_cases hc : cuc.getD i 0 = 0 ∧ cur.getD i 0 = 0
    · rw [if_pos hc]
      refine ROK.nil.congr (funext fun I => ?_)
      simp [cu_zero_of_box hcu hc]
    · rw [if_neg hc]
      have hx : |vecN cu i - (cuc.getD i 0 : ℝ)| ≤ (cur.getD i 0 : ℝ) := by
        have := hcu ⟨i, hin⟩
        simpa [vecN, hin] using this
      obtain ⟨hE, hW⟩ := capW2_encl (cuc.getD i 0) (cur.getD i 0) wc wr wb Lt hwr hε h1 hω0 hωb hx
      exact ROK.single (by omega) (Form.neg_encl hE) (Form.neg_wf hW)

/-- **`cuMu` encloses the `c_u` rows of a `μ` slice** for every `c_u` in the box. -/
theorem cuMu_rok {Lt : ℕ} {σ : ℕ → ℝ} (cuc cur : List ℚ) (cu : Fin n → ℝ)
    (hcu : ∀ i : Fin n, |cu i - (cuc.getD i.val 0 : ℝ)| ≤ (cur.getD i.val 0 : ℝ)) :
    ROK (n := n + n) (Lt + 1) σ (BW.cuMu n Lt cuc cur) (fun I => -blkR cu I) := by
  have h := ROK.flatMap (Lt := Lt + 1) (σ := σ) (n := n + n)
    (fun i => if cuc.getD i 0 = 0 ∧ cur.getD i 0 = 0 then []
      else [(i, (muCapW Lt (cuc.getD i 0) (cur.getD i 0)).neg)])
    (fun i I => if I.val = i then -vecN cu i else 0) (List.range n) (fun i hi => ?_)
  · refine (h.congr ?_)
    funext I
    refine Fin.addCases (fun i => ?_) (fun i => ?_) I
    · have e : ∀ i', ((Fin.castAdd n i : Fin (n + n)).val = i') = (i' = i.val) := fun i' => by
        simp only [Fin.val_castAdd, eq_iff_iff]; omega
      simp only [e]
      rw [sum_range_ite (fun i' => -vecN cu i') i.val n]
      simp [i.isLt, vecN_fin, blkR, finSumFinEquiv_symm_apply_castAdd]
    · have hz : ∀ i', i' < n → ((Fin.natAdd n i : Fin (n + n)).val = i') = False := fun i' hi' => by
        simp only [Fin.val_natAdd, eq_iff_iff, iff_false]; omega
      have : ((List.range n).map fun i' =>
          if (Fin.natAdd n i : Fin (n + n)).val = i' then -vecN cu i' else 0) =
          (List.range n).map fun _ => (0 : ℝ) := by
        apply List.map_congr_left
        intro i' hi'
        have := List.mem_range.mp hi'
        simp only [Fin.val_natAdd]
        rw [if_neg (by omega)]
      have hb : blkE.symm (Fin.natAdd n i : Fin (n + n)) = Sum.inr i := blkE_symm_im i
      rw [this]
      simp only [blkR, Function.comp_apply, hb, Sum.elim_inr, Pi.zero_apply, neg_zero]
      simp
  · have hin : i < n := List.mem_range.mp hi
    by_cases hc : cuc.getD i 0 = 0 ∧ cur.getD i 0 = 0
    · rw [if_pos hc]
      refine ROK.nil.congr (funext fun I => ?_)
      simp [cu_zero_of_box hcu hc]
    · rw [if_neg hc]
      have hx : |vecN cu i - (cuc.getD i 0 : ℝ)| ≤ (cur.getD i 0 : ℝ) := by
        have := hcu ⟨i, hin⟩
        simpa [vecN, hin] using this
      obtain ⟨hE, hW⟩ := muCapW_encl (cuc.getD i 0) (cur.getD i 0) Lt σ hx
      exact ROK.single (by omega) (Form.neg_encl hE) (Form.neg_wf hW)

end NetSound
