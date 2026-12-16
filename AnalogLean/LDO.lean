import AnalogLean.BetaMultiplier
/-
  LDO DC regulation from block contracts: no transistor equations at this level.

        V_in ─────────┬──────────
                      PASS  (control u)
        V_ref ─▶[+]   │
                 AMP ─┘ u = A·(V_ref + v_os − V_fb)
        V_fb ──▶[−]   ├── V_out ──▶ load I
                      β divider
  Each block is described only by its port behaviour (a contract). The top
  theorem quantifies over every value each contract allows.
-/

set_option linter.unusedVariables false

/-! ## Block contracts -/

/-- Reference: guaranteed output interval. -/
structure RefSpec where
  lo : ℝ
  hi : ℝ

/-- Error amplifier: finite gain A, input offset |v_os| ≤ Vos,
    output linear range [ulo, uhi]. -/
structure AmpSpec where
  A   : ℝ
  Vos : ℝ
  ulo : ℝ
  uhi : ℝ
  hA  : 0 < A

/-- Feedback divider: V_fb = β·V_out with β ∈ [bmin, bmax] (resistor tolerance). -/
structure DivSpec where
  bmin : ℝ
  bmax : ℝ
  hb   : 0 < bmin

/-- Pass device, abstracted: `need vin vout i` is the control voltage the pass
    element requires to deliver load current i. Contract: with at least `vdo`
    of headroom and 0 ≤ i ≤ Imax, the required control voltage lies inside the
    amplifier's linear output range. (Proven once per pass-device design.) -/
structure PassSpec (amp : AmpSpec) where
  need : ℝ → ℝ → ℝ → ℝ
  vdo  : ℝ
  Imax : ℝ
  contract : ∀ vin vout i, vdo ≤ vin - vout → 0 ≤ i → i ≤ Imax →
    amp.ulo ≤ need vin vout i ∧ need vin vout i ≤ amp.uhi

structure LDO where
  ref  : RefSpec
  amp  : AmpSpec
  dv   : DivSpec
  pass : PassSpec amp

namespace LDO
variable (L : LDO)

/-- A DC operating point, with every uncertain quantity explicit. -/
structure Op (vin i vref vos β vout u : ℝ) : Prop where
  ref  : L.ref.lo ≤ vref ∧ vref ≤ L.ref.hi
  off  : -L.amp.Vos ≤ vos ∧ vos ≤ L.amp.Vos
  div  : L.dv.bmin ≤ β ∧ β ≤ L.dv.bmax
  amp  : u = L.amp.A * (vref + vos - β * vout)
  pass : u = L.pass.need vin vout i
  load : 0 ≤ i ∧ i ≤ L.pass.Imax
  head : L.pass.vdo ≤ vin - vout

/-- The loop equation: A·β·V_out = A·(V_ref + v_os) − u. -/
theorem loop_eq {vin i vref vos β vout u : ℝ} (o : L.Op vin i vref vos β vout u) :
    L.amp.A * (β * vout) = L.amp.A * (vref + vos) - u := by
  have := o.amp; grind

/-! ### Theorem 1 — **DC regulation window**.
    If the worst-case loop numerator is positive, then for every allowed
    (V_in, I_load, V_ref, v_os, β):
      A·(lo − Vos) − uhi  ≤  A·bmax·V_out
      A·bmin·V_out        ≤  A·(hi + Vos) − ulo
    i.e.  V_out ∈ [ (lo − Vos − uhi/A)/bmax ,  (hi + Vos − ulo/A)/bmin ].
    Error terms read straight off: reference spread, offset, u/A (finite gain),
    and divider tolerance. -/
theorem regulation {vin i vref vos β vout u : ℝ} (o : L.Op vin i vref vos β vout u)
    (hpos : L.amp.uhi < L.amp.A * (L.ref.lo - L.amp.Vos)) :
    L.amp.A * (L.ref.lo - L.amp.Vos) - L.amp.uhi ≤ L.amp.A * L.dv.bmax * vout ∧
    L.amp.A * L.dv.bmin * vout ≤ L.amp.A * (L.ref.hi + L.amp.Vos) - L.amp.ulo := by
  have hA := L.amp.hA
  have hb := L.dv.hb
  obtain ⟨hr1, hr2⟩ := o.ref
  obtain ⟨ho1, ho2⟩ := o.off
  obtain ⟨hd1, hd2⟩ := o.div
  obtain ⟨hu1, hu2⟩ := L.pass.contract vin vout i o.head o.load.1 o.load.2
  have hu := o.pass
  have hl := L.loop_eq o
  -- A·(vref + vos) bounded through A > 0
  have n1 := mul_le_mul_of_nonneg_left (show L.ref.lo - L.amp.Vos ≤ vref + vos by grind)
    (show 0 ≤ L.amp.A by grind)
  have n2 := mul_le_mul_of_nonneg_left (show vref + vos ≤ L.ref.hi + L.amp.Vos by grind)
    (show 0 ≤ L.amp.A by grind)
  -- V_out > 0 : A·β·V_out equals a positive number and A·β > 0
  have hAb : 0 < L.amp.A * β := mul_pos hA (by grind)
  have hv : 0 < vout := by
    apply Classical.byContradiction; intro hn
    have := mul_le_mul_of_nonneg_left (show vout ≤ 0 by grind) (show 0 ≤ L.amp.A * β by grind)
    grind
  -- swap β for its extreme values
  have m1 := mul_le_mul_of_nonneg_right (show β ≤ L.dv.bmax by grind) (show 0 ≤ vout by grind)
  have m2 := mul_le_mul_of_nonneg_right (show L.dv.bmin ≤ β by grind) (show 0 ≤ vout by grind)
  have m1' := mul_le_mul_of_nonneg_left m1 (show 0 ≤ L.amp.A by grind)
  have m2' := mul_le_mul_of_nonneg_left m2 (show 0 ≤ L.amp.A by grind)
  constructor <;> grind

/-! ### Theorem 2 — **load (and line) regulation**.
    Two operating points sharing reference, offset and divider — at any two
    loads and input voltages in range — differ by at most
      |ΔV_out| ≤ (uhi − ulo) / (A·β).
    The whole load/line sensitivity is "pass-device control swing ÷ loop gain". -/
theorem load_line_regulation {vin₁ vin₂ i₁ i₂ vref vos β v₁ v₂ u₁ u₂ : ℝ}
    (o₁ : L.Op vin₁ i₁ vref vos β v₁ u₁) (o₂ : L.Op vin₂ i₂ vref vos β v₂ u₂) :
    -(L.amp.uhi - L.amp.ulo) ≤ L.amp.A * β * (v₁ - v₂) ∧
    L.amp.A * β * (v₁ - v₂) ≤ L.amp.uhi - L.amp.ulo := by
  have h1 := L.loop_eq o₁
  have h2 := L.loop_eq o₂
  obtain ⟨a1, b1⟩ := L.pass.contract vin₁ v₁ i₁ o₁.head o₁.load.1 o₁.load.2
  obtain ⟨a2, b2⟩ := L.pass.contract vin₂ v₂ i₂ o₂.head o₂.load.1 o₂.load.2
  have := o₁.pass; have := o₂.pass
  constructor <;> grind

end LDO

/-! ## Composition with the proven beta-multiplier

  Reference = beta-multiplier current I through a resistor R_ref:  V_ref = I·R_ref.
  Using `startup_correct`, every DC state of the startup-equipped reference (square-law model
  of `BetaMultiplier.lean`) gives V_ref = I*·R_ref, so the RefSpec contract is proved from that
  model, not assumed.
-/

namespace BetaMult

theorem ref_contract (c : BetaMult) {inj : ℝ → ℝ} {ε Rref lo hi vg i2 : ℝ}
    (hε : 0 < ε)
    (S1 : ∀ v, v ≤ c.vt → ε ≤ inj v) (S2 : ∀ v, 0 ≤ inj v)
    (S3 : ∀ v, c.vgStar ≤ v → inj v = 0)
    (hlo : lo ≤ c.iStar * Rref) (hhi : c.iStar * Rref ≤ hi)
    (e : c.Equil inj vg i2) :
    lo ≤ i2 * Rref ∧ i2 * Rref ≤ hi := by
  have := ((c.startup_correct hε S1 S2 S3).2 vg i2 e).2
  subst this; exact ⟨hlo, hhi⟩

end BetaMult

/-- **Top-level composed theorem.** An LDO whose reference is the
    startup-equipped beta-multiplier: for every DC state of the reference and
    every LDO operating point fed by it, V_out lies in the regulation window.
    Nothing here mentions a transistor — the device physics lives in the
    lemmas this proof reuses. -/
theorem LDO.regulation_with_beta_ref (L : LDO) (c : BetaMult) {inj : ℝ → ℝ}
    {ε Rref vg i2 vin i vos β vout u : ℝ}
    (hε : 0 < ε)
    (S1 : ∀ v, v ≤ c.vt → ε ≤ inj v) (S2 : ∀ v, 0 ≤ inj v)
    (S3 : ∀ v, c.vgStar ≤ v → inj v = 0)
    (hlo : L.ref.lo ≤ c.iStar * Rref) (hhi : c.iStar * Rref ≤ L.ref.hi)
    (eref : c.Equil inj vg i2)                    -- reference is in SOME DC state
    (hrest : -L.amp.Vos ≤ vos ∧ vos ≤ L.amp.Vos)
    (hdiv : L.dv.bmin ≤ β ∧ β ≤ L.dv.bmax)
    (hamp : u = L.amp.A * (i2 * Rref + vos - β * vout))
    (hpass : u = L.pass.need vin vout i)
    (hload : 0 ≤ i ∧ i ≤ L.pass.Imax)
    (hhead : L.pass.vdo ≤ vin - vout)
    (hpos : L.amp.uhi < L.amp.A * (L.ref.lo - L.amp.Vos)) :
    L.amp.A * (L.ref.lo - L.amp.Vos) - L.amp.uhi ≤ L.amp.A * L.dv.bmax * vout ∧
    L.amp.A * L.dv.bmin * vout ≤ L.amp.A * (L.ref.hi + L.amp.Vos) - L.amp.ulo :=
  L.regulation ⟨c.ref_contract hε S1 S2 S3 hlo hhi eref, hrest, hdiv, hamp, hpass, hload, hhead⟩ hpos
