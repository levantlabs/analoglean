import Mathlib
import AnalogLean.Net.Slope

/-!
# Slope-matrix uniqueness (route B), netlist instance: entry bounds of the KCL residual

For a netlist at a fixed parameter point and a node box `H = [Hlo, Hhi]`: when free node `j`
moves from `α` to `β` (both in `H`, the other nodes anywhere in `H`), row `i` of the residual
changes by between `Slo i j·(β − α)` and `Shi i j·(β − α)` (`row_step`), with
`Slo i j = Σ_e eLo Lm i j e`, `Shi i j = Σ_e eHi Lm i j e`:

* MOS: its drain current moves by at most `Lm e` per volt on each terminal sitting on node `j`
  (drain `[0, L]`, gate `[−L, L]`, source `[−L, 0]`; `TermSlope`, moved one terminal at a time,
  `step3`); its row entry is that interval times `[d = i] − [s = i]`;
* resistor: exact, `g·([a = i]·([a = j] − [b = j]) + [b = i]·([b = j] − [a = j]))`;
* sources and capacitors: `0`.

`TermSlope` of each MOS comes from `Slope.chanSlope` and the monotonicity of `Mono`
(`termSlope_mos_n`, `termSlope_mos_p`). `hrow_of_netlist` restates `row_step` in the tube
coordinates of `Slope.unique_of_slope_box`. Bulks must sit on a rail or ground (`BulkFixed`), as
the checker requires.
-/

namespace Net.SlopeNet

open Net Net.Mono Net.Slope NetCheck Matrix

variable {n r nx : ℕ}

/-! ## Three-terminal slope bounds -/

/-- One-terminal slope bounds of `f vd vg vs` on the box `[dL, dH] × [gL, gH] × [sL, sH]`:
a drain step raises `f` by `[0, L]` per volt, a gate step changes it by at most `L` per volt,
a source step lowers it by `[0, L]` per volt. -/
def TermSlope (f : ℝ → ℝ → ℝ → ℝ) (dL dH gL gH sL sH L : ℝ) : Prop :=
  (∀ vg vs a b, gL ≤ vg → vg ≤ gH → sL ≤ vs → vs ≤ sH → dL ≤ a → a ≤ b → b ≤ dH →
      0 ≤ f b vg vs - f a vg vs ∧ f b vg vs - f a vg vs ≤ L * (b - a)) ∧
  (∀ vd vs a b, dL ≤ vd → vd ≤ dH → sL ≤ vs → vs ≤ sH → gL ≤ a → a ≤ b → b ≤ gH →
      |f vd b vs - f vd a vs| ≤ L * (b - a)) ∧
  (∀ vd vg a b, dL ≤ vd → vd ≤ dH → gL ≤ vg → vg ≤ gH → sL ≤ a → a ≤ b → b ≤ sH →
      0 ≤ f vd vg a - f vd vg b ∧ f vd vg a - f vd vg b ≤ L * (b - a))

/-- NMOS-normalised channel: `ChanSlope` plus monotonicity. -/
theorem termSlope_chan (P : Level1T.Params) (T vb dL dH gL gH sL sH kH lH eH D X : ℝ)
    (hk0 : 0 ≤ Level1T.kT P T) (hkH : Level1T.kT P T ≤ kH) (hl : 0 ≤ P.lam)
    (hlH : P.lam ≤ lH) (he : 0 ≤ P.eta) (heH : P.eta ≤ eH) (hD0 : 0 ≤ D)
    (hD1 : ov P T gH sL vb ≤ D) (hD2 : ov P T gH dL vb ≤ D) (hX1 : dH - sL ≤ X)
    (hX2 : sH - dL ≤ X) :
    TermSlope (fun vd vg vs => chanCur P T vd vg vs vb) dL dH gL gH sL sH (Lsl kH lH eH D X) := by
  obtain ⟨c1, c2, c3⟩ :=
    chanSlope P T dL dH gL gH sL sH vb kH lH eH D X hk0 hkH hl hlH he heH hD0 hD1 hD2 hX1 hX2
  refine ⟨fun vg vs a b h1 h2 h3 h4 h5 h6 h7 => ⟨?_, c1 vg vs a b h1 h2 h3 h4 h5 h6 h7⟩, c2,
    fun vd vg a b h1 h2 h3 h4 h5 h6 h7 => ⟨?_, c3 vd vg a b h1 h2 h3 h4 h5 h6 h7⟩⟩
  · have := chanCur_mono_vd hk0 hl he (vg := vg) (vs := vs) (vb := vb) h6
    show 0 ≤ chanCur P T b vg vs vb - chanCur P T a vg vs vb
    linarith
  · have := chanCur_anti_vs hk0 hl he (vd := vd) (vg := vg) (vb := vb) h6
    show 0 ≤ chanCur P T vd vg a vb - chanCur P T vd vg b vb
    linarith

/-- Sign normalisation: bounds on the negated box carry over to `−f(−·)` with the same signs. -/
theorem termSlope_neg {f : ℝ → ℝ → ℝ → ℝ} {dL dH gL gH sL sH L : ℝ}
    (h : TermSlope f (-dH) (-dL) (-gH) (-gL) (-sH) (-sL) L) :
    TermSlope (fun vd vg vs => -f (-vd) (-vg) (-vs)) dL dH gL gH sL sH L := by
  obtain ⟨c1, c2, c3⟩ := h
  refine ⟨fun vg vs a b h1 h2 h3 h4 h5 h6 h7 => ?_, fun vd vs a b h1 h2 h3 h4 h5 h6 h7 => ?_,
    fun vd vg a b h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  · obtain ⟨l, u⟩ := c1 (-vg) (-vs) (-b) (-a) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    show 0 ≤ -f (-b) (-vg) (-vs) - -f (-a) (-vg) (-vs) ∧
      -f (-b) (-vg) (-vs) - -f (-a) (-vg) (-vs) ≤ L * (b - a)
    constructor <;> nlinarith [l, u]
  · have hc := c2 (-vd) (-vs) (-b) (-a) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    show |-f (-vd) (-b) (-vs) - -f (-vd) (-a) (-vs)| ≤ L * (b - a)
    have e1 : -f (-vd) (-b) (-vs) - -f (-vd) (-a) (-vs) = f (-vd) (-a) (-vs) - f (-vd) (-b) (-vs) := by
      ring
    have e2 : L * (-a - -b) = L * (b - a) := by ring
    rw [e1, ← e2]
    exact hc
  · obtain ⟨l, u⟩ := c3 (-vd) (-vg) (-b) (-a) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    show 0 ≤ -f (-vd) (-vg) (-a) - -f (-vd) (-vg) (-b) ∧
      -f (-vd) (-vg) (-a) - -f (-vd) (-vg) (-b) ≤ L * (b - a)
    constructor <;> nlinarith [l, u]

theorem termSlope_mos_n (P : Level1T.Params) (T vb dL dH gL gH sL sH kH lH eH D X : ℝ)
    (hk0 : 0 ≤ Level1T.kT P T) (hkH : Level1T.kT P T ≤ kH) (hl : 0 ≤ P.lam)
    (hlH : P.lam ≤ lH) (he : 0 ≤ P.eta) (heH : P.eta ≤ eH) (hD0 : 0 ≤ D)
    (hD1 : ov P T gH sL vb ≤ D) (hD2 : ov P T gH dL vb ≤ D) (hX1 : dH - sL ≤ X)
    (hX2 : sH - dL ≤ X) :
    TermSlope (fun vd vg vs => mosDrainCur P .n T vd vg vs vb) dL dH gL gH sL sH
      (Lsl kH lH eH D X) := by
  have hf : (fun vd vg vs => mosDrainCur P .n T vd vg vs vb) =
      fun vd vg vs => chanCur P T vd vg vs vb := by
    funext vd vg vs
    simp [mosDrainCur, sgn]
  rw [hf]
  exact termSlope_chan P T vb dL dH gL gH sL sH kH lH eH D X hk0 hkH hl hlH he heH hD0 hD1 hD2
    hX1 hX2

/-- PMOS: the conditions are those of the negated box (`d ↦ −d`, gate at `−gL`, bulk `−vb`). -/
theorem termSlope_mos_p (P : Level1T.Params) (T vb dL dH gL gH sL sH kH lH eH D X : ℝ)
    (hk0 : 0 ≤ Level1T.kT P T) (hkH : Level1T.kT P T ≤ kH) (hl : 0 ≤ P.lam)
    (hlH : P.lam ≤ lH) (he : 0 ≤ P.eta) (heH : P.eta ≤ eH) (hD0 : 0 ≤ D)
    (hD1 : ov P T (-gL) (-sH) (-vb) ≤ D) (hD2 : ov P T (-gL) (-dH) (-vb) ≤ D)
    (hX1 : -dL - -sH ≤ X) (hX2 : -sL - -dH ≤ X) :
    TermSlope (fun vd vg vs => mosDrainCur P .p T vd vg vs vb) dL dH gL gH sL sH
      (Lsl kH lH eH D X) := by
  have h := termSlope_chan P T (-vb) (-dH) (-dL) (-gH) (-gL) (-sH) (-sL) kH lH eH D X hk0 hkH
    hl hlH he heH hD0 hD1 hD2 hX1 hX2
  have hf : (fun vd vg vs => mosDrainCur P .p T vd vg vs vb) =
      fun vd vg vs => -(fun vd vg vs => chanCur P T vd vg vs (-vb)) (-vd) (-vg) (-vs) := by
    funext vd vg vs
    simp [mosDrainCur, sgn]
  rw [hf]
  exact termSlope_neg h

/-- Moving any subset of the three terminals by the same step `Δ ≥ 0` (indicators
`ed, eg, es ∈ {0, 1}`), one terminal at a time inside the box. -/
theorem step3 {f : ℝ → ℝ → ℝ → ℝ} {dL dH gL gH sL sH L Δ d1 g1 s1 ed eg es : ℝ}
    (hf : TermSlope f dL dH gL gH sL sH L) (hΔ : 0 ≤ Δ)
    (hed : ed = 0 ∨ ed = 1) (heg : eg = 0 ∨ eg = 1) (hes : es = 0 ∨ es = 1)
    (hd1 : dL ≤ d1 ∧ d1 ≤ dH) (hd2 : dL ≤ d1 + ed * Δ ∧ d1 + ed * Δ ≤ dH)
    (hg1 : gL ≤ g1 ∧ g1 ≤ gH) (hg2 : gL ≤ g1 + eg * Δ ∧ g1 + eg * Δ ≤ gH)
    (hs1 : sL ≤ s1 ∧ s1 ≤ sH) (hs2 : sL ≤ s1 + es * Δ ∧ s1 + es * Δ ≤ sH) :
    -(L * (eg + es)) * Δ ≤ f (d1 + ed * Δ) (g1 + eg * Δ) (s1 + es * Δ) - f d1 g1 s1 ∧
      f (d1 + ed * Δ) (g1 + eg * Δ) (s1 + es * Δ) - f d1 g1 s1 ≤ L * (ed + eg) * Δ := by
  obtain ⟨c1, c2, c3⟩ := hf
  have t1 : 0 ≤ f (d1 + ed * Δ) (g1 + eg * Δ) (s1 + es * Δ) - f d1 (g1 + eg * Δ) (s1 + es * Δ) ∧
      f (d1 + ed * Δ) (g1 + eg * Δ) (s1 + es * Δ) - f d1 (g1 + eg * Δ) (s1 + es * Δ) ≤
        ed * (L * Δ) := by
    rcases hed with h | h
    · subst h
      simp
    · subst h
      have hc := c1 _ _ d1 (d1 + 1 * Δ) hg2.1 hg2.2 hs2.1 hs2.2 hd1.1 (by linarith) hd2.2
      have e : L * (d1 + 1 * Δ - d1) = 1 * (L * Δ) := by ring
      rw [e] at hc
      exact hc
  have t2 : |f d1 (g1 + eg * Δ) (s1 + es * Δ) - f d1 g1 (s1 + es * Δ)| ≤ eg * (L * Δ) := by
    rcases heg with h | h
    · subst h
      simp
    · subst h
      have hc := c2 d1 (s1 + es * Δ) g1 (g1 + 1 * Δ) hd1.1 hd1.2 hs2.1 hs2.2 hg1.1
        (by linarith) hg2.2
      have e : L * (g1 + 1 * Δ - g1) = 1 * (L * Δ) := by ring
      rw [e] at hc
      exact hc
  have t3 : 0 ≤ f d1 g1 s1 - f d1 g1 (s1 + es * Δ) ∧
      f d1 g1 s1 - f d1 g1 (s1 + es * Δ) ≤ es * (L * Δ) := by
    rcases hes with h | h
    · subst h
      simp
    · subst h
      have hc := c3 d1 g1 s1 (s1 + 1 * Δ) hd1.1 hd1.2 hg1.1 hg1.2 hs1.1 (by linarith) hs2.2
      have e : L * (s1 + 1 * Δ - s1) = 1 * (L * Δ) := by ring
      rw [e] at hc
      exact hc
  rw [abs_le] at t2
  obtain ⟨t11, t12⟩ := t1
  obtain ⟨t21, t22⟩ := t2
  obtain ⟨t31, t32⟩ := t3
  constructor <;> nlinarith [t11, t12, t21, t22, t31, t32]

/-- `c·X` for `X ∈ [lo·Δ, hi·Δ]`, any sign of `c`. -/
theorem scale_bound {c lo hi X Δ : ℝ} (hΔ : 0 ≤ Δ) (h1 : lo * Δ ≤ X) (h2 : X ≤ hi * Δ) :
    min (c * lo) (c * hi) * Δ ≤ c * X ∧ c * X ≤ max (c * lo) (c * hi) * Δ := by
  rcases le_total 0 c with hc | hc
  · constructor
    · calc min (c * lo) (c * hi) * Δ ≤ c * lo * Δ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hΔ
        _ = c * (lo * Δ) := by ring
        _ ≤ c * X := mul_le_mul_of_nonneg_left h1 hc
    · calc c * X ≤ c * (hi * Δ) := mul_le_mul_of_nonneg_left h2 hc
        _ = c * hi * Δ := by ring
        _ ≤ max (c * lo) (c * hi) * Δ := mul_le_mul_of_nonneg_right (le_max_right _ _) hΔ
  · constructor
    · calc min (c * lo) (c * hi) * Δ ≤ c * hi * Δ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hΔ
        _ = c * (hi * Δ) := by ring
        _ ≤ c * X := mul_le_mul_of_nonpos_left h2 hc
    · calc c * X ≤ c * (lo * Δ) := mul_le_mul_of_nonpos_left h1 hc
        _ = c * lo * Δ := by ring
        _ ≤ max (c * lo) (c * hi) * Δ := mul_le_mul_of_nonneg_right (le_max_left _ _) hΔ

/-! ## Node indicators and terminal voltages -/

/-- `1` if terminal `x` is free node `j`, else `0`. -/
def onN (j : Fin n) (x : Node n r) : ℝ := if x = .free j then 1 else 0

theorem onN_cases (j : Fin n) (x : Node n r) : onN j x = 0 ∨ onN j x = 1 := by
  unfold onN
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Moving free node `j` from `α` to `β` moves terminal `x` by `onN j x · (β − α)`. -/
theorem volt_update (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (j : Fin n)
    (α β : ℝ) (x : Node n r) :
    volt N p (Function.update v j β) x =
      volt N p (Function.update v j α) x + onN j x * (β - α) := by
  cases x with
  | gnd => simp [volt, onN]
  | rail k => simp [volt, onN]
  | free k =>
    by_cases hk : k = j
    · subst hk
      simp [volt, onN]
    · have hne : (Node.free k : Node n r) ≠ .free j := fun h => hk (Node.free.inj h)
      simp [volt, onN, hne, Function.update_of_ne hk]

/-- Terminal voltages lie between their values at the box ends. -/
theorem volt_mem (N : Netlist n r nx) (p : Params nx) {Hlo Hhi v : Fin n → ℝ}
    (hv : Excl.InR Hlo Hhi v) (x : Node n r) :
    volt N p Hlo x ≤ volt N p v x ∧ volt N p v x ≤ volt N p Hhi x := by
  cases x with
  | gnd => simp [volt]
  | rail k => simp [volt]
  | free k => exact hv k

theorem inR_update {Hlo Hhi v : Fin n → ℝ} (hv : Excl.InR Hlo Hhi v) (j : Fin n) {α : ℝ}
    (h1 : Hlo j ≤ α) (h2 : α ≤ Hhi j) : Excl.InR Hlo Hhi (Function.update v j α) := by
  intro k
  by_cases hk : k = j
  · subst hk
    simp only [Function.update_self]
    exact ⟨h1, h2⟩
  · simp only [Function.update_of_ne hk]
    exact hv k

/-- Bulk on a rail or ground (the checker's structure rule). -/
def BulkFixed : Elem n r nx → Prop
  | .mos _ _ _ _ _ _ b _ _ => ∀ k, b ≠ .free k
  | _ => True

theorem volt_bulk (N : Netlist n r nx) (p : Params nx) {b : Node n r} (hb : ∀ k, b ≠ .free k)
    (v v' : Fin n → ℝ) : volt N p v b = volt N p v' b := by
  cases b with
  | gnd => rfl
  | rail k => rfl
  | free k => exact absurd rfl (hb k)

/-! ## Element and row bounds -/

/-- What the checker establishes per MOS (at the parameter point, on the box `H`): its drain
current has the terminal slope bounds with constant `Lm e` on its terminal box. -/
def DevOK (N : Netlist n r nx) (p : Params nx) (Hlo Hhi : Fin n → ℝ) (Lm : Elem n r nx → ℝ) :
    Elem n r nx → Prop
  | .mos nm md pol d g s b wl l =>
      TermSlope (fun vd vg vs => mosDrainCur (devParams N p pol wl l) pol p.T vd vg vs
          (volt N p Hlo b))
        (volt N p Hlo d) (volt N p Hhi d) (volt N p Hlo g) (volt N p Hhi g)
        (volt N p Hlo s) (volt N p Hhi s) (Lm (.mos nm md pol d g s b wl l))
  | _ => True

/-- Lower slope of element `e` in row `i`, column `j`. -/
noncomputable def eLo (Lm : Elem n r nx → ℝ) (i j : Fin n) : Elem n r nx → ℝ
  | .mos nm md pol d g s b wl l =>
      min ((onN i d - onN i s) * -(Lm (.mos nm md pol d g s b wl l) * (onN j g + onN j s)))
        ((onN i d - onN i s) * (Lm (.mos nm md pol d g s b wl l) * (onN j d + onN j g)))
  | .res _ a b g => (g : ℝ) * (onN i a * (onN j a - onN j b) + onN i b * (onN j b - onN j a))
  | _ => 0

/-- Upper slope of element `e` in row `i`, column `j`. -/
noncomputable def eHi (Lm : Elem n r nx → ℝ) (i j : Fin n) : Elem n r nx → ℝ
  | .mos nm md pol d g s b wl l =>
      max ((onN i d - onN i s) * -(Lm (.mos nm md pol d g s b wl l) * (onN j g + onN j s)))
        ((onN i d - onN i s) * (Lm (.mos nm md pol d g s b wl l) * (onN j d + onN j g)))
  | .res _ a b g => (g : ℝ) * (onN i a * (onN j a - onN j b) + onN i b * (onN j b - onN j a))
  | _ => 0

theorem elem_step (N : Netlist n r nx) (p : Params nx) {Hlo Hhi v : Fin n → ℝ}
    (Lm : Elem n r nx → ℝ) (i j : Fin n) {α β : ℝ} (hv : Excl.InR Hlo Hhi v)
    (hα : Hlo j ≤ α) (hαβ : α ≤ β) (hβ : β ≤ Hhi j) (e : Elem n r nx) (hb : BulkFixed e)
    (hd : DevOK N p Hlo Hhi Lm e) :
    eLo Lm i j e * (β - α) ≤
        elemOut N p (volt N p (Function.update v j β)) i e -
          elemOut N p (volt N p (Function.update v j α)) i e ∧
      elemOut N p (volt N p (Function.update v j β)) i e -
          elemOut N p (volt N p (Function.update v j α)) i e ≤ eHi Lm i j e * (β - α) := by
  have hΔ : 0 ≤ β - α := by linarith
  have h1 : Excl.InR Hlo Hhi (Function.update v j α) := inR_update hv j hα (hαβ.trans hβ)
  have h2 : Excl.InR Hlo Hhi (Function.update v j β) := inR_update hv j (hα.trans hαβ) hβ
  cases e with
  | mos nm md pol d g s b wl l =>
    set f : ℝ → ℝ → ℝ → ℝ := fun vd vg vs =>
      mosDrainCur (devParams N p pol wl l) pol p.T vd vg vs (volt N p Hlo b) with hfdef
    have hb' : ∀ k, b ≠ .free k := hb
    have hout : ∀ w : Fin n → ℝ, elemOut N p (volt N p w) i (.mos nm md pol d g s b wl l) =
        (onN i d - onN i s) * f (volt N p w d) (volt N p w g) (volt N p w s) := by
      intro w
      simp only [elemOut, hfdef, volt_bulk N p hb' w Hlo, onN]
      split_ifs <;> ring
    have hd' : TermSlope f (volt N p Hlo d) (volt N p Hhi d) (volt N p Hlo g) (volt N p Hhi g)
        (volt N p Hlo s) (volt N p Hhi s) (Lm (.mos nm md pol d g s b wl l)) := hd
    rw [hout, hout, ← mul_sub, volt_update N p v j α β d, volt_update N p v j α β g,
      volt_update N p v j α β s]
    have m1 := volt_mem N p h1
    have m2 := volt_mem N p h2
    have hd2 := m2 d
    have hg2 := m2 g
    have hs2 := m2 s
    rw [volt_update N p v j α β d] at hd2
    rw [volt_update N p v j α β g] at hg2
    rw [volt_update N p v j α β s] at hs2
    have hst := step3 hd' hΔ (onN_cases j d) (onN_cases j g) (onN_cases j s) (m1 d) hd2 (m1 g)
      hg2 (m1 s) hs2
    exact scale_bound hΔ hst.1 hst.2
  | res nm a b g =>
    have hE : elemOut N p (volt N p (Function.update v j β)) i (.res nm a b g) -
        elemOut N p (volt N p (Function.update v j α)) i (.res nm a b g) =
        eLo Lm i j (.res nm a b g) * (β - α) := by
      simp only [elemOut, eLo, volt_update N p v j α β a, volt_update N p v j α β b, onN]
      split_ifs <;> ring
    have hE' : eHi Lm i j (.res nm a b g) = eLo Lm i j (.res nm a b g) := rfl
    rw [hE', hE]
    exact ⟨le_rfl, le_rfl⟩
  | isrc nm a b val =>
    simp [elemOut, eLo, eHi]
  | cap nm a b c =>
    simp [elemOut, eLo, eHi]


/-- Sum of element bounds. -/
theorem sum_step {ι : Type*} (l : List ι) (lo hi F G : ι → ℝ) (Δ : ℝ)
    (h : ∀ e ∈ l, lo e * Δ ≤ F e - G e ∧ F e - G e ≤ hi e * Δ) :
    (l.map lo).sum * Δ ≤ (l.map F).sum - (l.map G).sum ∧
      (l.map F).sum - (l.map G).sum ≤ (l.map hi).sum * Δ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := h a (by simp)
    have ht := ih (fun e he => h e (by simp [he]))
    simp only [List.map_cons, List.sum_cons]
    constructor <;> nlinarith [ha.1, ha.2, ht.1, ht.2]

/-- **Row step.** Moving free node `j` from `α` to `β` inside the box changes KCL row `i` by
between `Σ_e eLo · (β − α)` and `Σ_e eHi · (β − α)`. -/
theorem row_step (N : Netlist n r nx) (p : Params nx) {Hlo Hhi v : Fin n → ℝ}
    (Lm : Elem n r nx → ℝ) (i j : Fin n) {α β : ℝ} (hv : Excl.InR Hlo Hhi v)
    (hα : Hlo j ≤ α) (hαβ : α ≤ β) (hβ : β ≤ Hhi j)
    (hbulk : ∀ e ∈ N.elems, BulkFixed e) (hdev : ∀ e ∈ N.elems, DevOK N p Hlo Hhi Lm e) :
    (N.elems.map (eLo Lm i j)).sum * (β - α) ≤
        residual N p (Function.update v j β) i - residual N p (Function.update v j α) i ∧
      residual N p (Function.update v j β) i - residual N p (Function.update v j α) i ≤
        (N.elems.map (eHi Lm i j)).sum * (β - α) :=
  sum_step N.elems (eLo Lm i j) (eHi Lm i j)
    (fun e => elemOut N p (volt N p (Function.update v j β)) i e)
    (fun e => elemOut N p (volt N p (Function.update v j α)) i e) (β - α)
    fun e he => elem_step N p Lm i j hv hα hαβ hβ e (hbulk e he) (hdev e he)

/-- The slope-matrix bounds of a netlist. -/
noncomputable def sLo (N : Netlist n r nx) (Lm : Elem n r nx → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (N.elems.map (eLo Lm i j)).sum

noncomputable def sHi (N : Netlist n r nx) (Lm : Elem n r nx → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (N.elems.map (eHi Lm i j)).sum

/-- `row_step` in the tube coordinates of `Slope.unique_of_slope_box` (`G y = residual (c + y)`),
for a tube `c ± w` inside the box `H`. -/
theorem hrow_of_netlist (N : Netlist n r nx) (p : Params nx) {Hlo Hhi c w : Fin n → ℝ}
    (Lm : Elem n r nx → ℝ) (hH : ∀ k, Hlo k ≤ c k - w k ∧ c k + w k ≤ Hhi k)
    (hbulk : ∀ e ∈ N.elems, BulkFixed e) (hdev : ∀ e ∈ N.elems, DevOK N p Hlo Hhi Lm e) :
    ∀ i j (z : Fin n → ℝ) (a b : ℝ), z ∈ tube w → |a| ≤ w j → |b| ≤ w j → a ≤ b →
      sLo N Lm i j * (b - a) ≤
          residual N p (c + Function.update z j b) i - residual N p (c + Function.update z j a) i ∧
        residual N p (c + Function.update z j b) i - residual N p (c + Function.update z j a) i ≤
          sHi N Lm i j * (b - a) := by
  intro i j z a b hz ha hb hab
  have hv : Excl.InR Hlo Hhi (c + z) := fun k => by
    have hzk := hz k
    rw [abs_le] at hzk
    obtain ⟨h1, h2⟩ := hH k
    simp only [Pi.add_apply]
    constructor <;> linarith [hzk.1, hzk.2]
  have hu : ∀ t, c + Function.update z j t = Function.update (c + z) j (c j + t) := by
    intro t
    funext k
    by_cases hk : k = j
    · subst hk
      simp
    · simp [Function.update_of_ne hk]
  rw [abs_le] at ha hb
  have hr := row_step N p Lm i j hv (α := c j + a) (β := c j + b) (by linarith [(hH j).1])
    (by linarith) (by linarith [(hH j).2]) hbulk hdev
  have e : c j + b - (c j + a) = b - a := by ring
  rw [e] at hr
  simp only [sLo, sHi, Matrix.of_apply, hu]
  exact hr

theorem eLo_le_eHi (Lm : Elem n r nx → ℝ) (i j : Fin n) (e : Elem n r nx) :
    eLo Lm i j e ≤ eHi Lm i j e := by
  cases e with
  | mos => exact min_le_max
  | res => exact le_rfl
  | isrc => exact le_rfl
  | cap => exact le_rfl

theorem sLo_le_sHi (N : Netlist n r nx) (Lm : Elem n r nx → ℝ) (i j : Fin n) :
    sLo N Lm i j ≤ sHi N Lm i j := by
  simp only [sLo, sHi, Matrix.of_apply]
  exact List.sum_le_sum fun e _ => eLo_le_eHi Lm i j e

/-- **Route B for a netlist.** At one parameter point: if every MOS has its terminal slope bound
`Lm e` on the box `H ⊇ c ± w` (`DevOK`; from `termSlope_mos_n`/`_p`), bulks are fixed, and the
interval bound `B ≥ |I − C·Sc| + |C|·Sr` of the netlist's slope intervals contracts
(`B·w ≤ q·w`, `q < 1`), the residual has at most one zero in `c ± w`. -/
theorem unique_of_netlist (N : Netlist n r nx) (p : Params nx) {Hlo Hhi c w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (Lm : Elem n r nx → ℝ) (C Bm : Matrix (Fin n) (Fin n) ℝ) (q : ℝ)
    (hq : q < 1) (hH : ∀ k, Hlo k ≤ c k - w k ∧ c k + w k ≤ Hhi k)
    (hbulk : ∀ e ∈ N.elems, BulkFixed e) (hdev : ∀ e ∈ N.elems, DevOK N p Hlo Hhi Lm e)
    (hB : ∀ i k, |(1 - C * Matrix.of (fun j k => (sLo N Lm j k + sHi N Lm j k) / 2)) i k| +
      ∑ j, |C i j| * ((sHi N Lm j k - sLo N Lm j k) / 2) ≤ Bm i k)
    (hBq : ∀ i, (Bm *ᵥ w) i ≤ q * w i) :
    ∀ y ∈ tube w, ∀ y' ∈ tube w, residual N p (c + y) = 0 → residual N p (c + y') = 0 →
      y' = y :=
  Slope.unique_of_slope_box (fun y => residual N p (c + y)) C Bm (sLo N Lm) (sHi N Lm) w hw q hq
    (hrow_of_netlist N p Lm hH hbulk hdev) (sLo_le_sHi N Lm) hB hBq

/-- `unique_of_netlist` with any slope intervals that contain the netlist's (`Slo ≤ sLo`,
`sHi ≤ Shi` entrywise), e.g. the checker's outward-rounded resistor entries (spec §14.8.4).
A wider interval still bounds every one-coordinate slope, so `unique_of_slope_box` applies to
it directly; no monotonicity of the `B` bound is needed. -/
theorem unique_of_netlist_wide (N : Netlist n r nx) (p : Params nx) {Hlo Hhi c w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (Lm : Elem n r nx → ℝ) (C Bm Slo Shi : Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ) (hq : q < 1) (hH : ∀ k, Hlo k ≤ c k - w k ∧ c k + w k ≤ Hhi k)
    (hbulk : ∀ e ∈ N.elems, BulkFixed e) (hdev : ∀ e ∈ N.elems, DevOK N p Hlo Hhi Lm e)
    (hlo : ∀ i j, Slo i j ≤ sLo N Lm i j) (hhi : ∀ i j, sHi N Lm i j ≤ Shi i j)
    (hB : ∀ i k, |(1 - C * Matrix.of (fun j k => (Slo j k + Shi j k) / 2)) i k| +
      ∑ j, |C i j| * ((Shi j k - Slo j k) / 2) ≤ Bm i k)
    (hBq : ∀ i, (Bm *ᵥ w) i ≤ q * w i) :
    ∀ y ∈ tube w, ∀ y' ∈ tube w, residual N p (c + y) = 0 → residual N p (c + y') = 0 →
      y' = y := by
  refine Slope.unique_of_slope_box (fun y => residual N p (c + y)) C Bm Slo Shi w hw q hq
    (fun i j z a b hz ha hb hab => ?_)
    (fun i j => (hlo i j).trans ((sLo_le_sHi N Lm i j).trans (hhi i j))) hB hBq
  obtain ⟨l, u⟩ := hrow_of_netlist N p Lm hH hbulk hdev i j z a b hz ha hb hab
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  exact ⟨(mul_le_mul_of_nonneg_right (hlo i j) hba).trans l,
    u.trans (mul_le_mul_of_nonneg_right (hhi i j) hba)⟩

end Net.SlopeNet
