import AnalogLean.Mosfet
/-
  Beta-multiplier (constant-gm) self-biased current reference:
  DC operating points and startup, machine-checked.

        VDD ──┬────────────┬──
              M3 ══════════ M4 (PMOS 1:1 mirror, diode on the M2 side)
              │            │
     inj ──▶  ├──┐         │        (startup current into the M1 branch)
              M1 ═══════════ M2     (M2 is K = s² times wider than M1)
              │            │
              │            R
             GND          GND

  M1 diode-connected, gate voltage vg. M2 shares the gate; its source sits at
  i2·R. The PMOS mirror copies M2's current into the M1 branch, so KCL at the
  M1 drain is   I_M1 = i2 + inj(vg).

  Modelling assumptions (stated, not hidden):
  • square law, λ = 0, matched V_th, no body effect on M2
  • enough supply headroom that every conducting NMOS is saturated
    (`NMOS.id_eq_sqLaw` below shows the device library agrees with `sqLaw` then)
  • ideal 1:1 PMOS mirror
-/

set_option linter.unusedVariables false

/-- Square-law current as a function of overdrive (cutoff → 0). -/
noncomputable def sqLaw (k vov : ℝ) : ℝ := if vov ≤ 0 then 0 else k / 2 * vov * vov

theorem sqLaw_off {k v : ℝ} (h : v ≤ 0) : sqLaw k v = 0 := by simp [sqLaw, h]
theorem sqLaw_on {k v : ℝ} (h : 0 < v) : sqLaw k v = k / 2 * v * v := by
  have : ¬ v ≤ 0 := by grind
  simp [sqLaw, this]

/-- Link to the device library: with λ = 0 and saturation headroom the
    full Level-1 model reduces to `sqLaw`. Bigger circuits reuse proofs this way. -/
theorem NMOS.id_eq_sqLaw (m : NMOS) {vgs vds : ℝ} (hl : m.lam = 0)
    (hhead : vgs - m.vth ≤ vds) : m.id vgs vds = sqLaw m.k (vgs - m.vth) := by
  by_cases hon : vgs ≤ m.vth
  · rw [sqLaw_off (by grind)]; simp [NMOS.id, hon]
  · rw [NMOS.id_sat m ⟨by grind, hhead⟩, sqLaw_on (by grind), hl]; grind

structure BetaMult where
  k  : ℝ   -- M1 transconductance parameter
  s  : ℝ   -- M2/M1 size ratio is K = s²
  R  : ℝ
  vt : ℝ
  hk : 0 < k
  hs : 1 < s
  hR : 0 < R

namespace BetaMult
variable (c : BetaMult)

/-- M2 overdrive at the good operating point. -/
noncomputable def yStar : ℝ := 2 * (c.s - 1) / (c.s * c.s * c.k * c.R)
/-- Reference current at the good operating point. -/
noncomputable def iStar : ℝ := c.s * c.s * c.k / 2 * c.yStar * c.yStar
/-- Gate voltage at the good operating point. -/
noncomputable def vgStar : ℝ := c.vt + c.s * c.yStar

/-- DC equilibrium with startup injection `inj`. -/
structure Equil (inj : ℝ → ℝ) (vg i2 : ℝ) : Prop where
  nonneg : 0 ≤ i2
  loop   : i2 = sqLaw (c.s * c.s * c.k) (vg - i2 * c.R - c.vt)   -- M2 + R
  kcl    : sqLaw c.k (vg - c.vt) = i2 + inj vg                     -- M1 node

theorem den_pos : 0 < c.s * c.s * c.k * c.R :=
  mul_pos (mul_pos (mul_pos (by have := c.hs; grind) (by have := c.hs; grind)) c.hk) c.hR

theorem hy : c.s * c.s * c.k * c.R / 2 * c.yStar = c.s - 1 := by
  have h := c.den_pos
  have : 2 * (c.s - 1) / (c.s * c.s * c.k * c.R) * (c.s * c.s * c.k * c.R) = 2 * (c.s - 1) :=
    div_mul_cancel₀ _ (ne_of_gt h)
  unfold yStar; grind

theorem yStar_pos : 0 < c.yStar := by
  have h := c.den_pos
  have h1 := c.hy
  have hs := c.hs
  -- if yStar ≤ 0 then the left side of hy would be ≤ 0 < s − 1
  apply Classical.byContradiction
  intro hn
  have : c.s * c.s * c.k * c.R / 2 * c.yStar ≤ 0 := by
    have := mul_le_mul_of_nonneg_left (show c.yStar ≤ 0 by grind)
      (show 0 ≤ c.s * c.s * c.k * c.R / 2 by grind)
    grind
  grind

/-- **Closed form**: I* = 2(s−1)² / (s²·k·R²)  (= 2/(kR²)·(1 − 1/√K)²).
    V_th does not appear: the reference current is threshold-independent. -/
theorem iStar_closed_form :
    c.iStar * (c.s * c.s * c.k * c.R * c.R) = 2 * (c.s - 1) * (c.s - 1) := by
  have h := c.hy
  unfold iStar; grind

/-- Key factorisation. With M2 on at overdrive y, M1 carries k/2·x² where
    x = y + i2·R. The net current excess factors as a positive term times (y − y*). -/
theorem excess_factor (y : ℝ) :
    let i2 := c.s * c.s * c.k / 2 * y * y
    let x  := y + i2 * c.R
    c.k / 2 * x * x - i2 =
      (c.k / 2 * (x + c.s * y) * y * (c.s * c.s * c.k * c.R / 2)) * (y - c.yStar) := by
  have h := c.hy
  grind

/-! ### Theorem 1 — the hazard: without startup, a whole family of dead states. -/
theorem dead_states_exist {vg : ℝ} (hoff : vg ≤ c.vt) :
    c.Equil (fun _ => 0) vg 0 := by
  refine ⟨by grind, ?_, ?_⟩
  · rw [sqLaw_off (by grind)]
  · rw [sqLaw_off (by grind)]; grind

/-! ### Theorem 2 — the good state is an equilibrium (any startup that is off there). -/
theorem good_state {inj : ℝ → ℝ} (hoff : inj c.vgStar = 0) :
    c.Equil inj c.vgStar c.iStar := by
  have hy0 := c.yStar_pos
  have h := c.hy
  have hs := c.hs
  -- i*·R = (s−1)·y*, so M2 overdrive is exactly y*
  have hIR : c.iStar * c.R = (c.s - 1) * c.yStar := by unfold iStar; grind
  have hov2 : c.vgStar - c.iStar * c.R - c.vt = c.yStar := by unfold vgStar; grind
  have hov1 : c.vgStar - c.vt = c.s * c.yStar := by unfold vgStar; grind
  refine ⟨?_, ?_, ?_⟩
  · unfold iStar
    exact mul_nonneg (mul_nonneg (by
      have := mul_pos (mul_pos (show (0:ℝ) < c.s by grind) (show (0:ℝ) < c.s by grind)) c.hk
      grind) (by grind)) (by grind)
  · rw [hov2, sqLaw_on hy0]; rfl
  · rw [hov1, sqLaw_on (mul_pos (by grind) hy0), hoff]
    unfold iStar; grind

/-- Any equilibrium in which M1 conducts has M2 conducting, with i2 = s²k/2·y². -/
theorem on_structure {inj : ℝ → ℝ} {vg i2 : ℝ} (e : c.Equil inj vg i2)
    (hon : c.vt < vg) :
    0 < vg - i2 * c.R - c.vt ∧
    i2 = c.s * c.s * c.k / 2 * (vg - i2 * c.R - c.vt) * (vg - i2 * c.R - c.vt) := by
  have hR := c.hR
  by_cases hy : vg - i2 * c.R - c.vt ≤ 0
  · -- M2 off ⇒ i2 = 0 ⇒ its overdrive is vg − vt > 0: contradiction
    have h0 : i2 = 0 := by have := e.loop; rw [sqLaw_off hy] at this; exact this
    subst h0; grind
  · have hy' : 0 < vg - i2 * c.R - c.vt := by grind
    exact ⟨hy', by have := e.loop; rw [sqLaw_on hy'] at this; exact this⟩

/-- Sign lemma: A > 0 and A·(y − y*) ≥ 0 ⇒ y ≥ y*. -/
private theorem ge_of_prod {A d : ℝ} (hA : 0 < A) (h : 0 ≤ A * d) : 0 ≤ d := by
  apply Classical.byContradiction; intro hn
  have := mul_lt_mul_of_pos_left (show d < 0 by grind) hA
  grind

/-! ### Theorem 3 — a nonnegative startup injection can only push the operating
    point up: every conducting equilibrium has M2 overdrive y ≥ y*.
    (A leaky startup biases the reference high, never low.) -/
theorem leaky_startup_shifts_up {inj : ℝ → ℝ} {vg i2 : ℝ} (e : c.Equil inj vg i2)
    (hinj : 0 ≤ inj vg) (hon : c.vt < vg) :
    c.yStar ≤ vg - i2 * c.R - c.vt := by
  obtain ⟨hy, hi2⟩ := c.on_structure e hon
  generalize hY : vg - i2 * c.R - c.vt = y at hy hi2
  have hx : vg - c.vt = y + i2 * c.R := by grind
  have hk := e.kcl
  rw [sqLaw_on (show 0 < vg - c.vt by grind), hx] at hk
  have hfac := c.excess_factor y
  simp only at hfac
  rw [← hi2] at hfac
  have hs := c.hs
  have hA : 0 < c.k / 2 * (y + i2 * c.R + c.s * y) * y * (c.s * c.s * c.k * c.R / 2) := by
    have hi2nn := e.nonneg
    have hR := c.hR
    have : 0 ≤ i2 * c.R := mul_nonneg hi2nn (by grind)
    have hsy : 0 < c.s * y := mul_pos (by grind) hy
    have := c.den_pos
    exact mul_pos (mul_pos (mul_pos (by have := c.hk; grind) (by grind)) hy) (by grind)
  have := ge_of_prod (d := y - c.yStar) hA (by grind)
  grind

/-! ### Theorem 4 — without startup, the conducting state is unique. -/
theorem unique_on_state {vg i2 : ℝ} (e : c.Equil (fun _ => 0) vg i2) (hon : c.vt < vg) :
    vg = c.vgStar ∧ i2 = c.iStar := by
  obtain ⟨hy, hi2⟩ := c.on_structure e hon
  generalize hY : vg - i2 * c.R - c.vt = y at hy hi2
  have hx : vg - c.vt = y + i2 * c.R := by grind
  have hk := e.kcl
  rw [sqLaw_on (show 0 < vg - c.vt by grind), hx] at hk
  have hfac := c.excess_factor y
  simp only at hfac
  rw [← hi2] at hfac
  have hs := c.hs
  have hA : 0 < c.k / 2 * (y + i2 * c.R + c.s * y) * y * (c.s * c.s * c.k * c.R / 2) := by
    have hR := c.hR
    have : 0 ≤ i2 * c.R := mul_nonneg e.nonneg (by grind)
    have hsy : 0 < c.s * y := mul_pos (by grind) hy
    have := c.den_pos
    exact mul_pos (mul_pos (mul_pos (by have := c.hk; grind) (by grind)) hy) (by grind)
  have h1 := ge_of_prod (d := y - c.yStar) hA (by grind)
  have h2 := ge_of_prod (d := c.yStar - y) hA (by grind)
  have hyy : y = c.yStar := by grind
  subst hyy
  have h := c.hy
  have hi : i2 = c.iStar := by unfold iStar; grind
  refine ⟨?_, hi⟩
  unfold vgStar; rw [hi] at hx; unfold iStar at hx; grind

/-! ### Theorem 5 — **startup correctness**.
    Startup contract:
      (S1) inj ≥ ε > 0 whenever M1 is off (vg ≤ V_th)
      (S2) inj ≥ 0 everywhere
      (S3) inj = 0 once vg ≥ vg*  (startup has shut off by the operating point)
    ⇒ the circuit has exactly one DC operating point, the good one. -/
theorem startup_correct {inj : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (S1 : ∀ v, v ≤ c.vt → ε ≤ inj v)
    (S2 : ∀ v, 0 ≤ inj v)
    (S3 : ∀ v, c.vgStar ≤ v → inj v = 0) :
    (c.Equil inj c.vgStar c.iStar) ∧
    (∀ vg i2, c.Equil inj vg i2 → vg = c.vgStar ∧ i2 = c.iStar) := by
  refine ⟨c.good_state (S3 _ (by grind)), ?_⟩
  intro vg i2 e
  have hR := c.hR
  by_cases hoff : vg ≤ c.vt
  · -- dead state is killed: both devices off, so 0 = 0 + inj ≥ ε
    exfalso
    have hi2 : i2 = 0 := by
      have := e.loop
      rw [sqLaw_off (show vg - i2 * c.R - c.vt ≤ 0 by
        have : 0 ≤ i2 * c.R := mul_nonneg e.nonneg (by grind); grind)] at this
      exact this
    have := e.kcl; rw [sqLaw_off (by grind), hi2] at this
    have := S1 vg hoff; grind
  · have hon : c.vt < vg := by grind
    -- y ≥ y*  ⇒  vg ≥ vg*  ⇒  startup is off  ⇒  reduces to Theorem 4
    have hyge := c.leaky_startup_shifts_up e (S2 vg) hon
    obtain ⟨hy, hi2⟩ := c.on_structure e hon
    have hy0 := c.yStar_pos
    have hs := c.hs
    generalize hY : vg - i2 * c.R - c.vt = y at hy hi2 hyge
    -- vg − vt = y + s²kR/2·y² ≥ y* + s²kR/2·y*² = s·y*
    have hsq : c.yStar * c.yStar ≤ y * y := by
      have a := mul_le_mul_of_nonneg_left hyge (show 0 ≤ c.yStar by grind)
      have b := mul_le_mul_of_nonneg_right hyge (show 0 ≤ y by grind)
      grind
    have hD : 0 ≤ c.s * c.s * c.k * c.R / 2 := by have := c.den_pos; grind
    have hm := mul_le_mul_of_nonneg_left hsq hD
    have h := c.hy
    have hge : c.vgStar ≤ vg := by
      unfold vgStar
      have : vg - c.vt = y + c.s * c.s * c.k * c.R / 2 * (y * y) := by
        rw [show vg - c.vt = y + i2 * c.R by grind, hi2]; grind
      have : c.s * c.yStar = c.yStar + c.s * c.s * c.k * c.R / 2 * (c.yStar * c.yStar) := by grind
      grind
    have e0 : c.Equil (fun _ => 0) vg i2 := ⟨e.nonneg, e.loop, by rw [e.kcl, S3 vg hge]⟩
    exact c.unique_on_state e0 hon

end BetaMult
