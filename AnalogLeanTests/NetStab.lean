import AnalogLeanTests.NetFreq
import AnalogLean.Net.Dev.StabSem

/-!
# Closed-loop stability (spec §19): pins on the RC low-pass

`Net.StableAt2` holds at the RC low-pass's DC solution exactly for margins below its pole
(`rc_stable`, `rc_not_stable`); `Net.MeetsBW2` with the bandwidth and peaking bounds of a
first-order low-pass (`rc_bw`).
-/

/-! ## Pins on the RC low-pass (`AnalogLeanTests/NetFreq.lean`) -/

namespace NetFreqTest

open NetCheck Net Matrix Complex

theorem rc_isDC (p : Params 1) (v : Fin 1 → ℝ) (hv : v 0 = p.ext 0) : IsDCSolution rcnet p v := by
  rw [isDCSolution_iff, rc_residual]
  funext i
  simp [hv]

theorem rc_capAdm (p : Params 1) (v : Fin 1 → ℝ) (C : Matrix (Fin 1) (Fin 1) ℝ) :
    CapAdm rcnet p v C ↔ C = capM rcnet := capAdm_cox_zero rfl rfl p v C

/-- **Pin (ii)**: the RC low-pass is stable at its DC solution with any margin below its pole
`10⁶ rad/s` (`R·C = 1 µs`). -/
theorem rc_stable (p : Params 1) (v : Fin 1 → ℝ) (hv : v 0 = p.ext 0) (σ : ℚ) (h0 : 0 ≤ σ)
    (h1 : σ < 1000000) : StableAt2 rcnet p v σ := by
  refine ⟨by norm_num, h0, rc_isDC p v hv, ⟨capM rcnet, (rc_capAdm p v _).2 rfl⟩, oneJ 1000,
    rc_hasFDerivAt p v, fun C hC => ?_⟩
  rw [rc_capAdm] at hC
  subst hC
  rw [rc_capM]
  refine ⟨by
    have h := Matrix.det_unique (n := Fin 1) (Matrix.of fun _ _ => (1 / 1000 : ℝ))
    simp only [Matrix.of_apply] at h
    exact fun e => by rw [show (fun _ _ => (1 / 1000 : ℝ) : Matrix (Fin 1) (Fin 1) ℝ) =
      Matrix.of fun _ _ => (1 / 1000 : ℝ) from rfl, h] at e; norm_num at e,
    fun s x hx hax => ?_⟩
  have hx0 : x 0 ≠ 0 := fun e => hx (funext fun i => by fin_cases i; exact e)
  have h := congrFun hax 0
  simp [mulVec, dotProduct, acS, clmMat, oneJ] at h
  rcases h with h | h
  · have hs : s = -1000000 := by linear_combination 1000 * h
    subst hs
    have : (σ : ℝ) < 1000000 := by exact_mod_cast h1
    simp; linarith
  · exact absurd h hx0

/-- **Pin**: no margin at or beyond the pole `10⁶ rad/s` holds. -/
theorem rc_not_stable (p : Params 1) (v : Fin 1 → ℝ) (σ : ℚ) (h1 : 1000000 ≤ σ) :
    ¬ StableAt2 rcnet p v σ := by
  rintro ⟨-, -, -, -, J, hJ, hall⟩
  have e := hJ.unique (rc_hasFDerivAt p v)
  subst e
  have hC := (hall (capM rcnet) ((rc_capAdm p v _).2 rfl)).2 (-1000000 : ℂ) (fun _ => 1)
    (fun e => by simpa using congrFun e 0) (by
      funext i; fin_cases i
      simp [mulVec, dotProduct, acS, clmMat, oneJ, rc_capM]; norm_num)
  have : (1000000 : ℝ) ≤ σ := by exact_mod_cast h1
  simp at hC; linarith

theorem rc_norm_sq (t : ℝ) : ‖(1 : ℂ) + (t : ℂ) * I‖ ^ 2 = 1 + t ^ 2 := by
  rw [Complex.sq_norm]
  have := Complex.normSq_add_mul_I 1 t
  simpa using this

/-- **Pin (vi)**: the RC low-pass meets a `−3.02 dB` bandwidth (`a = 707/1000 ≥ 10^(−3.02/20)`)
of `f = 10⁶/(2π)` Hz (its pole) with no peaking (`b = 1`). -/
theorem rc_bw (p : Params 1) (v : Fin 1 → ℝ) (hv : v 0 = p.ext 0) :
    MeetsBW2 rcnet p v 0 0 (1000000 / (2 * Real.pi)) (707 / 1000) 1 := by
  have hcu : ∀ C cu, CapAdmU rcnet p v 0 C cu ↔ C = capM rcnet ∧ cu = capU rcnet 0 :=
    capAdmU_cox_zero rfl rfl p v 0
  have hT : ∀ ω, TransferAtC rcnet p v 0 0 (capM rcnet) (capU rcnet 0) ω
      (1 / (1 + ((ω * (1000 * (1 / 1000000000)) : ℝ) : ℂ) * I)) := fun ω =>
    (transferAtC_capM rcnet p v 0 0 ω _).2 ((rc_transferAt p v ω _).2 rfl)
  have hn : ∀ t : ℝ, ‖(1 : ℂ) / (1 + (t : ℂ) * I)‖ = 1 / ‖(1 : ℂ) + (t : ℂ) * I‖ := by
    intro t; rw [norm_div, norm_one]
  have hge : ∀ t : ℝ, 1 ≤ ‖(1 : ℂ) + (t : ℂ) * I‖ := by
    intro t
    have h := rc_norm_sq t
    nlinarith [norm_nonneg ((1 : ℂ) + (t : ℂ) * I), sq_nonneg t]
  refine ⟨by positivity, by norm_num, rc_isDC p v hv, ⟨_, _, (hcu _ _).2 ⟨rfl, rfl⟩⟩,
    fun C cu hC => ?_⟩
  obtain ⟨rfl, rfl⟩ := (hcu C cu).1 hC
  have h0 := hT 0
  simp only [zero_mul, Complex.ofReal_zero, add_zero, div_one] at h0
  refine ⟨1, by simpa using h0, one_ne_zero, fun ω hω0 hω1 => ⟨_, hT ω, ?_⟩,
    fun ω _ => ⟨_, hT ω, ?_⟩⟩
  · set t := ω * (1000 * (1 / 1000000000 : ℝ))
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      have : 2 * Real.pi * (1000000 / (2 * Real.pi)) = 1000000 := by
        field_simp
      rw [this] at hω1
      simp only [t]; nlinarith
    rw [hn, norm_one, mul_one]
    have h := rc_norm_sq t
    have hp := hge t
    rw [le_div_iff₀ (by linarith)]
    push_cast
    nlinarith [norm_nonneg ((1 : ℂ) + (t : ℂ) * I)]
  · have hp := hge (ω * (1000 * (1 / 1000000000)))
    rw [hn, norm_one, Rat.cast_one, one_mul, div_le_one (by linarith)]
    exact hp

end NetFreqTest
