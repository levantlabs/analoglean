import AnalogLean.Net.Theorems

/-!
# Small-signal DC gain on netlists (form 1: loop gain, form 2: transfer gain)

The gain definitions are trusted definitions beside `IsDCSolution`; they are stated on the
trusted residual `Net.residual` (its derivatives at the DC solution), never on checker data:

* `TransferGain N p v k o a`: the DC transfer gain from external parameter `k` (a ranged
  source) to free node `o` at the DC solution `v` is `a`, i.e. `a = ∂v_o/∂u_k`, the derivative of
  the solution with respect to that source (the linearised gain: `J·x = −∂F/∂u_k`, `a = x_o`).
* `residualBrk`, `LoopGain N p v dev T`: the return ratio `T` of the gate-voltage-controlled
  current `gm·v_g` of the MOS named `dev` (a gate break): that one gate is fed by an independent
  test voltage `vt` (the netlist `N.breakAt dev`), and `T = −∂v_g/∂vt` of the broken circuit at
  `vt = v_g`. The device keeps its own `−gm·v_s`, `gds` and body terms, so `1 + T = det J / det J'`;
  not Bode's return ratio of the parameter `gm` when its source is a free node.
* `MeetsGain N G p v`: the gain of the spec's kind exists (derivatives exist, the Jacobian is
  invertible) and is at least `G.min`.

Then the matrix lemma `linsolve_enclosure` (a Krawczyk/Neumann enclosure of the solution of a
linear system), the per-leaf contract `GainLeafSem` a checker establishes, `gain_of_leaf` and
the final theorem `dc_gain_of_check`. Sign conventions (docs/net-checker-spec.md §9.1): the
transfer gain is signed (an inverting stage has a negative gain); the loop gain is positive for
negative feedback. The definitions were cross-checked numerically against textbook formulas and
ngspice during development; that is not part of any proof.
-/

namespace Net

open NetCheck Filter Topology Matrix

variable {n r nx : ℕ}

/-! ## Parameters: varying one external parameter, appending the test voltage -/

/-- `p` with external parameter `k` set to `u`. -/
def Params.setExt (p : Params nx) (k : Fin nx) (u : ℝ) : Params nx :=
  { p with ext := Function.update p.ext k u }

/-- `p` with one more external parameter, the last, set to `vt` (the loop-break test voltage). -/
def Params.snocExt (p : Params nx) (vt : ℝ) : Params (nx + 1) :=
  { p with ext := Fin.snoc (α := fun _ => ℝ) p.ext vt }

@[simp] theorem Params.setExt_self (p : Params nx) (k : Fin nx) : p.setExt k (p.ext k) = p := by
  simp [Params.setExt]

@[simp] theorem Params.setExt_ext_self (p : Params nx) (k : Fin nx) (u : ℝ) :
    (p.setExt k u).ext k = u := by
  simp [Params.setExt]

@[simp] theorem Params.snocExt_last (p : Params nx) (vt : ℝ) :
    (p.snocExt vt).ext (Fin.last nx) = vt := by
  simp [Params.snocExt]

theorem Params.snocExt_setExt_last (p : Params nx) (a u : ℝ) :
    (p.snocExt a).setExt (Fin.last nx) u = p.snocExt u := by
  simp only [Params.setExt, Params.snocExt]
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp
  · simp [Function.update, Fin.castSucc_ne_last]

/-! ## Definitions (trusted) -/

/-- **Transfer gain.** `a` is the DC small-signal transfer gain from external parameter `k`
(a ranged source: a rail voltage, V, or a current source, µA, given as `.ext k`; if several
sources share the parameter they move together) to free node `o` at the voltages `v` (meant: a
DC solution, `IsDCSolution N p v`):

* the residual `F = residual N p` has a derivative `J = ∂F/∂v` at `v`, which is invertible
  (a bijection of `ℝⁿ`; stated, not assumed);
* `F` has a derivative `b = ∂F/∂u_k` in the parameter `u_k` at `p.ext k` (the voltages `v`
  held);
* `a = x_o` where `J·x = −b`.

This is the linearised (small-signal) gain `a = −(J⁻¹·∂F/∂u_k)_o`, the quantity SPICE
`.tf v(o) src` computes (V/V for a voltage source, V/µA for a current source). It equals
`∂v_o/∂u_k`, the derivative of the solution with respect to the source, when the residual is
`C¹` near the point (it is under the strict region guards, which is where the theorems assert
it). It is signed: an inverting stage has a negative gain (a common-source stage
with a resistor load has `a = −gm/(gds + G)`). It is the zero-frequency small-signal quantity of
the model (capacitors are open), at the operating point `v`. `k` is a bare external-parameter
index: nothing here requires it to be a source (a ranged `λ0` or a ranged model parameter is
also an external parameter); the checker requires a source (`modelFree`, the λ0 exclusion),
so a reader checks that the gain spec's `k` names a source of the netlist. -/
def TransferGain (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (k : Fin nx) (o : Fin n)
    (a : ℝ) : Prop :=
  ∃ (J : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (b x : Fin n → ℝ),
    HasFDerivAt (residual N p) J v ∧
    HasDerivAt (fun u => residual N (p.setExt k u) v) b (p.ext k) ∧
    Function.Bijective J ∧ J x = -b ∧ a = x o

/-- The residual with the loop broken at the gate of the MOS named `dev`: the same KCL residual
(`residual`) of the netlist in which that device's gate is driven by an independent test voltage
`vt` (an ideal source on a new rail, `Netlist.breakAt`) instead of its node. Only that one
gate moves: the device keeps its drain, source and bulk terminals (so its own `gds` and body
effect stay in the circuit), and every other device, including another gate on the same node,
is unchanged. Free nodes and their order are unchanged. -/
noncomputable def residualBrk (N : Netlist n r nx) (p : Params nx) (dev : String) (vt : ℝ)
    (v : Fin n → ℝ) : Fin n → ℝ :=
  residual (N.breakAt dev) (p.snocExt vt) v

/-- **Loop gain (return ratio) broken at a MOS gate.** `T` is the return ratio of the
gate-voltage-controlled current `gm·v_g` of the MOS named `dev` (a gate break; the device keeps
its own `−gm·v_s`, `gds` and body terms, so `1 + T = det J / det J'`; not Bode's return ratio of
the parameter `gm` when its source is a free node), at the voltages `v` (meant: a DC
solution):

* `N.brkGate dev = some g`: exactly one element is a MOS named `dev`, and its gate is on the
  free node `g` (otherwise there is no such loop and `LoopGain` is false for every `T`);
* with the test voltage at its operating value `vt = v g` (so the broken circuit has the same
  operating point), the broken residual `F' = residualBrk N p dev` has a derivative
  `J' = ∂F'/∂v` at `v`, which is invertible, and a derivative `b = ∂F'/∂vt`;
* `T = −x_g` where `J'·x = −b`.

So `T = −∂v_g/∂vt` of the broken circuit: drive the gate with a test step, the loop returns
`−T` times it to node `g`. In matrix terms `J'` is `J` with the device's `gm` removed from column
`g`, `b` is the removed column (`b_d = +gm`, `b_s = −gm`; rows for free `d`, `s` only: a
terminal on a rail or ground contributes no row), and `T = e_gᵀ J'⁻¹ b`
(docs/net-checker-spec.md §9.1). Positive for negative feedback: a diode-connected NMOS with a
resistor load has `T = gm/(gds + G)`. For an amplifier in unity feedback (output tied to its
inverting input, the gate broken) `T` is close to, not equal to, its forward gain
`a = ∂v_g/∂u` from the input source `u` with the loop broken (within a fraction of a percent
on the test circuits checked numerically in development: an observation, not a theorem), at the
operating point the feedback sets; the closed-loop DC transfer is `a/(1 + T)`. Zero-frequency
small-signal quantity of the model. -/
def LoopGain (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (dev : String) (T : ℝ) :
    Prop :=
  ∃ g, N.brkGate dev = some g ∧
    ∃ (J' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (b x : Fin n → ℝ),
      HasFDerivAt (residualBrk N p dev (v g)) J' v ∧
      HasDerivAt (fun vt => residualBrk N p dev vt v) b (v g) ∧
      Function.Bijective J' ∧ J' x = -b ∧ T = -x g

/-- Sign of the bounded quantity: `+1`, or `−1` for an inverting spec (`G.inverting`).
The real-valued counterpart of the checker's integer `NetCheck.gainSign` (same case split). -/
def gainSign (G : GainSpec n) : ℝ := if G.inverting then -1 else 1

/-- **The gain spec holds at `v`.** With `s = gainSign G` (`+1`, or `−1` when `G.inverting`):
* `transfer src o`: `src` is an external parameter (`src < nx`; otherwise false) and the
  transfer gain `a` from it to node `o` exists and `s·a ≥ G.min`. So a non-inverting spec says
  `a ≥ min`; an inverting one (e.g. a common-source stage, `a < 0`) says `a ≤ −min`.
* `loop dev`: the loop gain `T` broken at `dev`'s gate exists (in particular `dev` is the one MOS
  of that name and its gate is on a free node) and `s·T ≥ G.min` (normally non-inverting:
  `T ≥ min`).
"Exists" includes the invertibility of the (broken) Jacobian. Units of `min`: V/V, or V/µA for
a transfer gain from a current source. -/
def MeetsGain (N : Netlist n r nx) (G : GainSpec n) (p : Params nx) (v : Fin n → ℝ) : Prop :=
  match G.kind with
  | .transfer src o =>
      ∃ h : src < nx, ∃ a, TransferGain N p v ⟨src, h⟩ o a ∧ ((G.min : ℚ) : ℝ) ≤ gainSign G * a
  | .loop dev => ∃ T, LoopGain N p v dev T ∧ ((G.min : ℚ) : ℝ) ≤ gainSign G * T

/-- `s·x − w ≤ s·a` for `s = ±1` when `a` is within `w` of `x`. -/
theorem gainSign_le (G : GainSpec n) {a x w : ℝ} (h : |a - x| ≤ w) :
    gainSign G * x - w ≤ gainSign G * a := by
  have h' := abs_le.mp h
  unfold gainSign
  split <;> linarith [h'.1, h'.2]

/-! ## The definitions are functions -/

theorem TransferGain.unique {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ} {k : Fin nx}
    {o : Fin n} {a a' : ℝ} (h : TransferGain N p v k o a) (h' : TransferGain N p v k o a') :
    a = a' := by
  obtain ⟨J, b, x, hJ, hb, hbij, hx, rfl⟩ := h
  obtain ⟨J', b', x', hJ', hb', -, hx', rfl⟩ := h'
  have e1 : J = J' := hJ.unique hJ'
  have e2 : b = b' := hb.unique hb'
  subst e1 e2
  rw [hbij.1 (hx.trans hx'.symm)]

theorem LoopGain.unique {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ} {dev : String}
    {T T' : ℝ} (h : LoopGain N p v dev T) (h' : LoopGain N p v dev T') : T = T' := by
  obtain ⟨g, hg, J, b, x, hJ, hb, hbij, hx, rfl⟩ := h
  obtain ⟨g', hg', J', b', x', hJ', hb', -, hx', rfl⟩ := h'
  rw [hg] at hg'
  cases hg'
  have e1 : J = J' := hJ.unique hJ'
  have e2 : b = b' := hb.unique hb'
  subst e1 e2
  rw [hbij.1 (hx.trans hx'.symm)]

/-- The loop gain is minus the transfer gain from the test voltage (the last external parameter
of the broken netlist) to the gate node, at `vt = v g`. -/
theorem loopGain_iff (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (dev : String)
    (T : ℝ) : LoopGain N p v dev T ↔ ∃ g, N.brkGate dev = some g ∧
      TransferGain (N.breakAt dev) (p.snocExt (v g)) v (Fin.last nx) g (-T) := by
  have hfun : ∀ g : Fin n, (fun u => residual (N.breakAt dev)
      ((p.snocExt (v g)).setExt (Fin.last nx) u) v) = fun vt => residualBrk N p dev vt v := by
    intro g; funext u; simp [residualBrk, Params.snocExt_setExt_last]
  constructor
  · rintro ⟨g, hg, J, b, x, hJ, hb, hbij, hx, hT⟩
    refine ⟨g, hg, J, b, x, hJ, ?_, hbij, hx, by rw [hT, neg_neg]⟩
    rw [hfun g, Params.snocExt_last]; exact hb
  · rintro ⟨g, hg, J, b, x, hJ, hb, hbij, hx, hT⟩
    refine ⟨g, hg, J, b, x, hJ, ?_, hbij, hx, by rw [← hT, neg_neg]⟩
    rw [hfun g, Params.snocExt_last] at hb; exact hb

/-! ## The matrix lemma -/

/-- Weighted max-norm step: if `|e| ≤ B·|e| + R` entrywise with `B ≥ 0`, `B·w ≤ q·w` (`q < 1`)
and `R + B·w ≤ w`, `w > 0`, then `|e| ≤ w` entrywise. -/
theorem abs_le_of_le_Babs {n : ℕ} (Bm : Matrix (Fin n) (Fin n) ℝ) (e w R : Fin n → ℝ) (q : ℝ)
    (hw : ∀ i, 0 < w i) (hq : q < 1) (hB0 : ∀ i k, 0 ≤ Bm i k)
    (he : ∀ i, |e i| ≤ ∑ k, Bm i k * |e k| + R i)
    (hBq : ∀ i, (Bm *ᵥ w) i ≤ q * w i) (hself : ∀ i, R i + (Bm *ᵥ w) i ≤ w i) :
    ∀ i, |e i| ≤ w i := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · intro i; exact (IsEmpty.false i).elim
  obtain ⟨i0, hi0⟩ := Finite.exists_max (fun i => |e i| / w i)
  set μ := |e i0| / w i0 with hμdef
  have hek : ∀ k, |e k| ≤ μ * w k := fun k => by
    have := hi0 k; rwa [div_le_iff₀ (hw k)] at this
  have hμw : |e i0| = μ * w i0 := by rw [hμdef]; field_simp [(hw i0).ne']
  have h1 : |e i0| ≤ μ * (Bm *ᵥ w) i0 + R i0 := by
    have hs : ∑ k, Bm i0 k * |e k| ≤ μ * (Bm *ᵥ w) i0 := by
      calc ∑ k, Bm i0 k * |e k| ≤ ∑ k, Bm i0 k * (μ * w k) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hek k) (hB0 i0 k)
        _ = μ * (Bm *ᵥ w) i0 := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
    linarith [he i0]
  have hμ1 : μ ≤ 1 := by
    by_contra hcon
    have hcon : 1 < μ := not_le.mp hcon
    have hs := hself i0
    have hq' := mul_le_mul_of_nonneg_left (hBq i0) (by linarith : (0 : ℝ) ≤ μ - 1)
    have hpos : 0 < (μ - 1) * (1 - q) * w i0 :=
      mul_pos (mul_pos (by linarith) (by linarith)) (hw i0)
    nlinarith
  intro i
  calc |e i| ≤ μ * w i := hek i
    _ ≤ 1 * w i := mul_le_mul_of_nonneg_right hμ1 (hw i).le
    _ = w i := one_mul _

/-- **Verified linear solve (Krawczyk/Neumann enclosure).** Let `C` be any matrix (an
approximate inverse of `M`) and `x̃` any vector (an approximate solution of `M·x = r`). If
entrywise `|I − C·M| ≤ B`, `|C·(M·x̃ − r)| ≤ R`, and for a weight vector `w > 0`
`B·w ≤ q·w` with `q < 1` and `R + B·w ≤ w`, then `M` is invertible and the solution of
`M·x = r` lies within `w` of `x̃` entrywise: `|M⁻¹·r − x̃| ≤ w`. All hypotheses are exact
comparisons a checker can establish (`B`, `R` from interval enclosures of `M`, `r`; the checker
fixes `q = 9/10`). -/
theorem linsolve_enclosure {n : ℕ} (M C Bm : Matrix (Fin n) (Fin n) ℝ) (r xt w R : Fin n → ℝ)
    (q : ℝ) (hw : ∀ i, 0 < w i) (hq : q < 1)
    (hB : ∀ i k, |(1 - C * M) i k| ≤ Bm i k)
    (hR : ∀ i, |(C *ᵥ (M *ᵥ xt - r)) i| ≤ R i)
    (hBq : ∀ i, (Bm *ᵥ w) i ≤ q * w i) (hself : ∀ i, R i + (Bm *ᵥ w) i ≤ w i) :
    IsUnit M ∧ ∀ i, |(M⁻¹ *ᵥ r) i - xt i| ≤ w i := by
  have hB0 : ∀ i k, 0 ≤ Bm i k := fun i k => (abs_nonneg _).trans (hB i k)
  have hrow : ∀ (z : Fin n → ℝ) i, |((1 - C * M) *ᵥ z) i| ≤ ∑ k, Bm i k * |z k| := by
    intro z i
    simp only [Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hB i k) (abs_nonneg _)
  -- every solution is enclosed
  have hsol : ∀ x, M *ᵥ x = r → ∀ i, |x i - xt i| ≤ w i := by
    intro x hx
    have hid : x - xt = (1 - C * M) *ᵥ (x - xt) - C *ᵥ (M *ᵥ xt - r) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub,
        Matrix.mulVec_sub, hx, Matrix.mulVec_sub]
      abel
    refine abs_le_of_le_Babs Bm (x - xt) w R q hw hq hB0 (fun i => ?_) hBq hself
    have := congrFun hid i
    simp only [Pi.sub_apply] at this ⊢
    rw [this]
    refine (abs_sub _ _).trans (add_le_add ?_ (hR i))
    simpa using hrow (x - xt) i
  -- `M` has trivial kernel: scale the weights
  have hinj : Function.Injective M.mulVec := by
    intro a b hab
    have hz : M *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
    have hsmall : ∀ ε : ℝ, 0 < ε → ∀ i, |(a - b) i| ≤ ε * w i := by
      intro ε hε
      refine abs_le_of_le_Babs Bm (a - b) (fun i => ε * w i) 0 q
        (fun i => mul_pos hε (hw i)) hq hB0 (fun i => ?_) (fun i => ?_) (fun i => ?_)
      · have hid : a - b = (1 - C * M) *ᵥ (a - b) := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hz,
            Matrix.mulVec_zero, sub_zero]
        have := hrow (a - b) i
        rw [← hid] at this
        simpa using this
      · have h1 : (Bm *ᵥ fun i => ε * w i) i = ε * (Bm *ᵥ w) i := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [h1]
        nlinarith [hBq i]
      · have h1 : (Bm *ᵥ fun i => ε * w i) i = ε * (Bm *ᵥ w) i := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
        have hBw : (Bm *ᵥ w) i ≤ w i := by
          have : (0 : ℝ) ≤ (Bm *ᵥ w) i := by
            simp only [Matrix.mulVec, dotProduct]
            exact Finset.sum_nonneg fun k _ => mul_nonneg (hB0 i k) (hw k).le
          nlinarith [hBq i, hw i]
        simp only [Pi.zero_apply, zero_add, h1]
        exact mul_le_mul_of_nonneg_left hBw hε.le
    funext i
    have h0 : |(a - b) i| ≤ 0 := by
      by_contra hcon
      have hcon : 0 < |(a - b) i| := not_le.mp hcon
      have := hsmall (|(a - b) i| / (2 * w i)) (div_pos hcon (by linarith [hw i])) i
      rw [div_mul_eq_mul_div, mul_div_assoc, div_mul_cancel_right₀ (hw i).ne'] at this
      linarith
    have := abs_nonpos_iff.mp h0
    simpa [sub_eq_zero] using this
  have hU : IsUnit M := Matrix.mulVec_injective_iff_isUnit.mp hinj
  refine ⟨hU, hsol _ ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hU),
    Matrix.one_mulVec]

/-! ## Derivative in an external parameter -/

@[simp] theorem Params.setExt_T (p : Params nx) (k : Fin nx) (u : ℝ) : (p.setExt k u).T = p.T :=
  rfl

/-- Changing an external parameter changes a device's parameters at most in `lam` (through a
ranged `lambda0`). -/
theorem devParams_setExt (N : Netlist n r nx) (p : Params nx) (k : Fin nx) (u : ℝ) (pol : Pol)
    (wl l : ℚ) : devParams N (p.setExt k u) pol wl l =
      { devParams N p pol wl l with
        lam := srcVal (p.setExt k u) (N.tech pol).lambda0 / (l : ℝ) } := by
  cases pol <;> rfl

/-- The threshold of a device does not depend on the external parameters. -/
theorem devParams_vt_setExt (N : Netlist n r nx) (p : Params nx) (k : Fin nx) (u : ℝ)
    (pol : Pol) (wl l : ℚ) (T : ℝ) :
    Level1T.vt (devParams N (p.setExt k u) pol wl l) T = Level1T.vt (devParams N p pol wl l) T := by
  rw [devParams_setExt]; rfl

theorem srcVal_setExt_affine (p : Params nx) (k : Fin nx) (s : SrcVal nx) :
    ∃ α β : ℝ, ∀ u, srcVal (p.setExt k u) s = α * u + β := by
  cases s with
  | const c => exact ⟨0, c, fun u => by simp [srcVal]⟩
  | ext k' =>
    by_cases h : k' = k
    · subst h; exact ⟨1, 0, fun u => by simp [srcVal]⟩
    · exact ⟨0, p.ext k', fun u => by simp [srcVal, Params.setExt, Function.update, h]⟩

theorem volt_setExt_affine (N : Netlist n r nx) (p : Params nx) (k : Fin nx) (x : Fin n → ℝ)
    (a : Node n r) : ∃ α β : ℝ, ∀ u, volt N (p.setExt k u) x a = α * u + β := by
  cases a with
  | gnd => exact ⟨0, 0, fun u => by simp [volt]⟩
  | rail j => exact srcVal_setExt_affine p k _
  | free i => exact ⟨0, x i, fun u => by simp [volt]⟩

theorem differentiable_of_affine {f : ℝ → ℝ} (h : ∃ α β : ℝ, ∀ u, f u = α * u + β) :
    Differentiable ℝ f := by
  obtain ⟨α, β, h⟩ := h
  have : f = fun u => α * u + β := funext h
  rw [this]; fun_prop

/-- The tagged residual is differentiable in an external parameter (it is affine in it). -/
theorem residualTag_ext_differentiable (N : Netlist n r nx) (p : Params nx) (regs : List Region)
    (k : Fin nx) (x : Fin n → ℝ) :
    Differentiable ℝ (fun u => residualTag N (p.setExt k u) regs x) := by
  have hv : ∀ a : Node n r, Differentiable ℝ (fun u => volt N (p.setExt k u) x a) :=
    fun a => differentiable_of_affine (volt_setExt_affine N p k x a)
  have he : ∀ (e : Elem n r nx) (reg : Region),
      Differentiable ℝ (fun u => fun i => elemOutTag N (p.setExt k u) (volt N (p.setExt k u) x)
        i reg e) := by
    intro e reg
    rw [differentiable_pi]
    intro i
    cases e with
    | mos name model pol d g s b wl l =>
      have hI : Differentiable ℝ (fun u => regionDrainCur (devParams N (p.setExt k u) pol wl l)
          pol reg p.T (volt N (p.setExt k u) x d) (volt N (p.setExt k u) x g)
          (volt N (p.setExt k u) x s) (volt N (p.setExt k u) x b)) := by
        have := hv d; have := hv g; have := hv s; have := hv b
        have := differentiable_of_affine (srcVal_setExt_affine p k (N.tech pol).lambda0)
        cases reg <;>
          simp only [devParams_setExt, regionDrainCur, regionId, orientedBias, Level1T.satId,
            Level1T.kT, Level1T.vt, Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb] <;> fun_prop
      simp only [elemOutTag, Params.setExt_T]
      by_cases h1 : d = .free i <;> by_cases h2 : s = .free i <;>
        (try simp only [h1, h2] at hI) <;> simp only [h1, h2, ↓reduceIte] <;> fun_prop
    | res name a b g =>
      have ha := hv a; have hb := hv b
      simp only [elemOutTag]
      by_cases h1 : a = .free i <;> by_cases h2 : b = .free i <;>
        (try simp only [h1, h2] at ha hb) <;> simp only [h1, h2, ↓reduceIte] <;> fun_prop
    | isrc name a b val =>
      have hs := differentiable_of_affine (srcVal_setExt_affine p k val)
      simp only [elemOutTag]
      by_cases h1 : a = .free i <;> by_cases h2 : b = .free i <;>
        simp only [h1, h2, ↓reduceIte] <;> fun_prop
    | cap => exact differentiable_const _
  have hl : ∀ lp : List (Elem n r nx × Region), Differentiable ℝ
      (fun u => fun i =>
        (lp.map (fun et => elemOutTag N (p.setExt k u) (volt N (p.setExt k u) x) i et.2
          et.1)).sum) := by
    intro lp
    induction lp with
    | nil => simp
    | cons et lp ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (he et.1 et.2).add ih
  exact hl (N.elems.zip (expandTags N.elems regs))

/-- One element: strict guard at `p` ⇒ its current vector equals the tagged one for the
external parameter near `p.ext k`. -/
theorem elem_out_ext_eventuallyEq (N : Netlist n r nx) (p : Params nx) (k : Fin nx)
    (x : Fin n → ℝ) (reg : Region) (e : Elem n r nx) (hg : elemGuard N p (volt N p x) reg e) :
    (fun u => fun i => elemOut N (p.setExt k u) (volt N (p.setExt k u) x) i e) =ᶠ[𝓝 (p.ext k)]
      fun u => fun i => elemOutTag N (p.setExt k u) (volt N (p.setExt k u) x) i reg e := by
  have hc : ∀ a : Node n r, Continuous (fun u => volt N (p.setExt k u) x a) :=
    fun a => (differentiable_of_affine (volt_setExt_affine N p k x a)).continuous
  cases e with
  | mos name model pol d g s b wl l =>
    have hI := mosDrainCur_family_eventuallyEq (fun u => devParams N (p.setExt k u) pol wl l)
      pol reg p.T
      (fun u => volt N (p.setExt k u) x d) (fun u => volt N (p.setExt k u) x g)
      (fun u => volt N (p.setExt k u) x s) (fun u => volt N (p.setExt k u) x b)
      (hc d) (hc g) (hc s) (hc b) (p.ext k)
      (fun u => by simp only [devParams_vt_setExt]) (by simpa [elemGuard] using hg)
    filter_upwards [hI] with u hu
    funext i
    simp only [elemOut, elemOutTag, Params.setExt_T]
    rw [hu]
  | res => exact Eventually.of_forall fun _ => rfl
  | isrc => exact Eventually.of_forall fun _ => rfl
  | cap => exact Eventually.of_forall fun _ => rfl

theorem list_out_ext_eventuallyEq (N : Netlist n r nx) (p : Params nx) (k : Fin nx)
    (x : Fin n → ℝ) :
    ∀ (l : List (Elem n r nx)) (tags : List Region), tags.length = l.length →
      (∀ et ∈ l.zip tags, elemGuard N p (volt N p x) et.2 et.1) →
      (fun u => fun i => (l.map (fun e => elemOut N (p.setExt k u) (volt N (p.setExt k u) x)
        i e)).sum) =ᶠ[𝓝 (p.ext k)] fun u => fun i =>
          ((l.zip tags).map (fun et => elemOutTag N (p.setExt k u) (volt N (p.setExt k u) x) i
            et.2 et.1)).sum
  | [], _, _, _ => Eventually.of_forall fun _ => by funext i; simp
  | _ :: _, [], hlen, _ => by simp at hlen
  | e :: l, t :: ts, hlen, hg => by
    have h1 := elem_out_ext_eventuallyEq N p k x t e (hg (e, t) (by simp))
    have h2 := list_out_ext_eventuallyEq N p k x l ts (by simpa using hlen)
      (fun et het => hg et (by simp [het]))
    filter_upwards [h1, h2] with u hx1 hx2
    funext i
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [congrFun hx1 i, congrFun hx2 i]

/-- Where the strict guards hold, the true residual has the tagged residual's derivative in an
external parameter. -/
theorem residual_ext_hasDerivAt (N : Netlist n r nx) (p : Params nx) (regs : List Region)
    (k : Fin nx) (x : Fin n → ℝ) (hg : Guards N p regs x) :
    HasDerivAt (fun u => residual N (p.setExt k u) x)
      (deriv (fun u => residualTag N (p.setExt k u) regs x) (p.ext k)) (p.ext k) :=
  ((residualTag_ext_differentiable N p regs k x) _).hasDerivAt.congr_of_eventuallyEq
    (list_out_ext_eventuallyEq N p k x N.elems (expandTags N.elems regs)
      (length_expandTags N.elems regs) hg)

/-! ## The broken netlist -/

@[simp] theorem Params.snocExt_T (p : Params nx) (vt : ℝ) : (p.snocExt vt).T = p.T := rfl

theorem railVal_breakAt_castSucc (N : Netlist n r nx) (dev : String) (j : Fin r) :
    (N.breakAt dev).railVal j.castSucc = (N.railVal j).liftExt := by
  simp only [Netlist.railVal, Netlist.breakAt, Fin.val_castSucc]
  rw [List.getElem?_append_left (by simp)]
  simp

theorem railVal_breakAt_last (N : Netlist n r nx) (dev : String) :
    (N.breakAt dev).railVal (Fin.last r) = .ext (Fin.last nx) := by
  simp only [Netlist.railVal, Netlist.breakAt, Fin.val_last]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem srcVal_liftExt (p : Params nx) (vt : ℝ) (s : SrcVal nx) :
    srcVal (p.snocExt vt) s.liftExt = srcVal p s := by
  cases s <;> simp [SrcVal.liftExt, srcVal, Params.snocExt]

theorem devParams_breakAt (N : Netlist n r nx) (dev : String) (p : Params nx) (vt : ℝ)
    (pol : Pol) (wl l : ℚ) :
    devParams (N.breakAt dev) (p.snocExt vt) pol wl l = devParams N p pol wl l := by
  cases pol <;>
    simp only [devParams, Netlist.tech, Netlist.breakAt, Tech.liftExt, srcVal_liftExt] <;> rfl

theorem volt_breakAt_lift (N : Netlist n r nx) (dev : String) (p : Params nx) (vt : ℝ)
    (v : Fin n → ℝ) (a : Node n r) :
    volt (N.breakAt dev) (p.snocExt vt) v a.liftRail = volt N p v a := by
  cases a with
  | gnd => rfl
  | rail j => simp [Node.liftRail, volt, railVal_breakAt_castSucc, srcVal_liftExt]
  | free i => rfl

theorem volt_breakAt_last (N : Netlist n r nx) (dev : String) (p : Params nx) (vt : ℝ)
    (v : Fin n → ℝ) : volt (N.breakAt dev) (p.snocExt vt) v (.rail (Fin.last r)) = vt := by
  simp [volt, railVal_breakAt_last, srcVal]

theorem expandTags_breakAt (dev : String) :
    ∀ (es : List (Elem n r nx)) (ts : List Region),
      expandTags (es.map (Elem.breakGate dev)) ts = expandTags es ts
  | [], _ => rfl
  | e :: es, ts => by
    have hm : isMos (Elem.breakGate dev e) = isMos e := by cases e <;> rfl
    simp only [List.map_cons, expandTags, hm]
    split <;> simp [expandTags_breakAt dev es]

/-- `brkGate = some g`: every MOS named `dev` has its gate on the free node `g`. -/
theorem brkGate_gate {N : Netlist n r nx} {dev : String} {g : Fin n}
    (h : N.brkGate dev = some g) {name : String} {m : ModelId} {pol : Pol}
    {d g0 s b : Node n r} {wl l : ℚ} (hmem : Elem.mos name m pol d g0 s b wl l ∈ N.elems)
    (hname : name = dev) : g0 = .free g := by
  have hin : Elem.mos name m pol d g0 s b wl l ∈ N.elems.filter (Elem.isMosNamed dev) :=
    List.mem_filter.mpr ⟨hmem, by simp [Elem.isMosNamed, hname]⟩
  unfold Netlist.brkGate at h
  split at h
  · rename_i heq
    rw [heq] at hin
    simp only [List.mem_singleton, Elem.mos.injEq] at hin
    cases h
    exact hin.2.2.2.2.1
  · cases h

/-- At `vt = v g` the moved gate of a MOS named `dev` sees the voltage of its old node. -/
theorem volt_breakAt_gate {N : Netlist n r nx} {dev : String} {g : Fin n}
    (hb : N.brkGate dev = some g) (p : Params nx) (v : Fin n → ℝ) {name : String} {m : ModelId}
    {pol : Pol} {d g0 s b : Node n r} {wl l : ℚ}
    (hmem : Elem.mos name m pol d g0 s b wl l ∈ N.elems) :
    volt (N.breakAt dev) (p.snocExt (v g)) v
      (if (name == dev) = true then .rail (Fin.last r) else g0.liftRail) = volt N p v g0 := by
  by_cases hn : name = dev
  · have := brkGate_gate hb hmem hn
    subst this
    simp only [hn, beq_self_eq_true, ↓reduceIte]
    rw [volt_breakAt_last]; rfl
  · simp [hn, volt_breakAt_lift]

theorem liftRail_eq_free (a : Node n r) (i : Fin n) : a.liftRail = .free i ↔ a = .free i := by
  cases a <;> simp [Node.liftRail]

/-- At `vt = v g` the broken netlist has the same element guards (the moved gate sees the same
voltage). -/
theorem guards_breakAt {N : Netlist n r nx} {dev : String} {g : Fin n}
    (hb : N.brkGate dev = some g) (p : Params nx) (regs : List Region) (v : Fin n → ℝ)
    (hG : Guards N p regs v) : Guards (N.breakAt dev) (p.snocExt (v g)) regs v := by
  intro et het
  simp only [Netlist.breakAt, expandTags_breakAt, List.zip_map_left, List.mem_map] at het
  obtain ⟨⟨e, t⟩, het', rfl⟩ := het
  have hg := hG (e, t) het'
  have hmem : e ∈ N.elems := List.of_mem_zip het' |>.1
  cases e with
  | mos name m pol d g0 s b wl l =>
    simp only [Prod.map, id, Elem.breakGate, elemGuard] at hg ⊢
    rw [devParams_breakAt, Params.snocExt_T, volt_breakAt_lift, volt_breakAt_lift,
      volt_breakAt_lift]
    rw [volt_breakAt_gate hb p v hmem]; exact hg
  | res => trivial
  | isrc => trivial
  | cap => trivial

/-! ## The broken circuit at `vt = v g`: same residual, Jacobian split

These connect the loop contract (stated on `N.breakAt dev`) with the Jacobian of `N` itself:
at `vt = v g` the broken residual equals the original one (so the operating point is the same),
and `J = J' + b·e_gᵀ`: the Jacobian of `N` is the broken Jacobian plus the removed column `b`
(the derivative in the test voltage) in column `g`. Checker spec §9.3 builds `J'` and `b` this
way from the forms of `N`. -/

theorem residual_breakAt {N : Netlist n r nx} {dev : String} {g : Fin n}
    (hb : N.brkGate dev = some g) (p : Params nx) (v : Fin n → ℝ) :
    residual (N.breakAt dev) (p.snocExt (v g)) v = residual N p v := by
  funext i
  have hel : (N.breakAt dev).elems = N.elems.map (Elem.breakGate dev) := rfl
  simp only [residual]
  rw [hel, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e hmem
  cases e with
  | mos name m pol d g0 s b wl l =>
    simp only [Function.comp, Elem.breakGate, elemOut, liftRail_eq_free, devParams_breakAt,
      Params.snocExt_T, volt_breakAt_lift]
    rw [volt_breakAt_gate hb p v hmem]
  | res name a b c =>
    simp only [Function.comp, Elem.breakGate, elemOut, liftRail_eq_free, volt_breakAt_lift]
  | isrc name a b val =>
    simp only [Function.comp, Elem.breakGate, elemOut, liftRail_eq_free, srcVal_liftExt]
  | cap => rfl

/-- The operating point is unchanged by the break: `v` is a DC solution of `N` iff the broken
residual vanishes at `v` with the test voltage at `v g`. -/
theorem isDCSolution_iff_residualBrk {N : Netlist n r nx} {dev : String} {g : Fin n}
    (hb : N.brkGate dev = some g) (p : Params nx) (v : Fin n → ℝ) :
    IsDCSolution N p v ↔ residualBrk N p dev (v g) v = 0 := by
  rw [isDCSolution_iff, residualBrk, residual_breakAt hb]

theorem residualTag_breakAt {N : Netlist n r nx} {dev : String} {g : Fin n}
    (hb : N.brkGate dev = some g) (p : Params nx) (regs : List Region) (v : Fin n → ℝ) :
    residualTag (N.breakAt dev) (p.snocExt (v g)) regs v = residualTag N p regs v := by
  funext i
  have hel : (N.breakAt dev).elems = N.elems.map (Elem.breakGate dev) := rfl
  simp only [residualTag]
  rw [hel, expandTags_breakAt, List.zip_map_left, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨e, t⟩ het
  have hmem : e ∈ N.elems := (List.of_mem_zip het).1
  cases e with
  | mos name m pol d g0 s b wl l =>
    simp only [Function.comp, Prod.map, id, Elem.breakGate, elemOutTag, liftRail_eq_free,
      devParams_breakAt, Params.snocExt_T, volt_breakAt_lift]
    rw [volt_breakAt_gate hb p v hmem]
  | res name a b c =>
    simp only [Function.comp, Prod.map, id, Elem.breakGate, elemOutTag, liftRail_eq_free,
      volt_breakAt_lift]
  | isrc name a b val =>
    simp only [Function.comp, Prod.map, id, Elem.breakGate, elemOutTag, liftRail_eq_free,
      srcVal_liftExt]
  | cap => rfl

/-- The tagged residual is jointly differentiable in the external parameters (through any
differentiable family) and the node voltages. -/
theorem residualTag_family_differentiable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r' nx' : ℕ} (N : Netlist n r' nx') (p : Params nx') (regs : List Region)
    (ε : E → Fin nx' → ℝ) (X : E → Fin n → ℝ) (hε : Differentiable ℝ ε)
    (hX : Differentiable ℝ X) :
    Differentiable ℝ (fun z => residualTag N { p with ext := ε z } regs (X z)) := by
  have hdp : ∀ (z : E) (pol : Pol) (wl l : ℚ),
      devParams N { p with ext := ε z } pol wl l =
        { devParams N p pol wl l with
          lam := srcVal { p with ext := ε z } (N.tech pol).lambda0 / (l : ℝ) } := by
    intro z pol wl l; cases pol <;> rfl
  have hsv : ∀ sv : SrcVal nx', Differentiable ℝ (fun z => srcVal { p with ext := ε z } sv) := by
    intro sv
    cases sv with
    | const c => exact differentiable_const _
    | ext k => exact (differentiable_apply k).comp hε
  have hv : ∀ a : Node n r', Differentiable ℝ (fun z => volt N { p with ext := ε z } (X z) a) := by
    intro a
    cases a with
    | gnd => exact differentiable_const _
    | rail j => exact hsv _
    | free i => exact (differentiable_apply i).comp hX
  have he : ∀ (e : Elem n r' nx') (reg : Region),
      Differentiable ℝ (fun z => fun i => elemOutTag N { p with ext := ε z }
        (volt N { p with ext := ε z } (X z)) i reg e) := by
    intro e reg
    rw [differentiable_pi]
    intro i
    cases e with
    | mos name model pol d g s b wl l =>
      have hI : Differentiable ℝ (fun z => regionDrainCur
          (devParams N { p with ext := ε z } pol wl l)
          pol reg p.T (volt N { p with ext := ε z } (X z) d)
          (volt N { p with ext := ε z } (X z) g)
          (volt N { p with ext := ε z } (X z) s) (volt N { p with ext := ε z } (X z) b)) := by
        have := hv d; have := hv g; have := hv s; have := hv b
        have := hsv (N.tech pol).lambda0
        cases reg <;>
          simp only [hdp, regionDrainCur, regionId, orientedBias, Level1T.satId, Level1T.kT,
            Level1T.vt, Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb] <;> fun_prop
      simp only [elemOutTag]
      by_cases h1 : d = .free i <;> by_cases h2 : s = .free i <;>
        (try simp only [h1, h2] at hI) <;> simp only [h1, h2, ↓reduceIte] <;> fun_prop
    | res name a b g =>
      have ha := hv a; have hb := hv b
      simp only [elemOutTag]
      by_cases h1 : a = .free i <;> by_cases h2 : b = .free i <;>
        (try simp only [h1, h2] at ha hb) <;> simp only [h1, h2, ↓reduceIte] <;> fun_prop
    | isrc name a b val =>
      have hs := hsv val
      simp only [elemOutTag]
      by_cases h1 : a = .free i <;> by_cases h2 : b = .free i <;>
        simp only [h1, h2, ↓reduceIte] <;> fun_prop
    | cap => exact differentiable_const _
  have hl : ∀ lp : List (Elem n r' nx' × Region), Differentiable ℝ
      (fun z => fun i =>
        (lp.map (fun et => elemOutTag N { p with ext := ε z }
          (volt N { p with ext := ε z } (X z)) i et.2 et.1)).sum) := by
    intro lp
    induction lp with
    | nil => simp
    | cons et lp ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (he et.1 et.2).add ih
  exact hl (N.elems.zip (expandTags N.elems regs))

/-! ## A linear map on `ℝⁿ` as a matrix -/

/-- The matrix of a continuous linear map on `Fin n → ℝ`: column `k` is its value at `e_k`. -/
theorem clm_apply_eq_mulVec (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (z : Fin n → ℝ) :
    L z = (fun i k => L (Pi.single k 1) i : Matrix (Fin n) (Fin n) ℝ) *ᵥ z := by
  have hz : z = ∑ k, z k • (Pi.single k (1 : ℝ) : Fin n → ℝ) := by
    funext j; simp [Pi.single_apply]
  funext i
  conv_lhs => rw [hz]
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ## The per-leaf gain contract -/

/-- The Jacobian matrix of the tagged residual at `x` (entry `(i, k)` = `∂F_i/∂v_k`), the matrix
the checker's J pass encloses (`NetSound.forms_encl`). -/
noncomputable def jacM {r' nx' : ℕ} (N : Netlist n r' nx') (p : Params nx') (regs : List Region)
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k => fderiv ℝ (residualTag N p regs) x (Pi.single k 1) i

/-- The derivative of the tagged residual at `x` in external parameter `k`. -/
noncomputable def extDer {r' nx' : ℕ} (N : Netlist n r' nx') (p : Params nx') (regs : List Region)
    (x : Fin n → ℝ) (k : Fin nx') : Fin n → ℝ :=
  deriv (fun u => residualTag N (p.setExt k u) regs x) (p.ext k)

/-- **Jacobian split at the break** (`J = J' + b·e_gᵀ`): with `brkGate = some g`, the tagged
Jacobian of `N` at `x` is the tagged Jacobian of `N.breakAt dev` at `vt = x g` plus, in column
`g` only, the derivative `b` of the broken tagged residual in the test voltage (the device's
`gm` column, removed from `J'`). -/
theorem jacM_breakAt {N : Netlist n r nx} {dev : String} {g : Fin n}
    (hb : N.brkGate dev = some g) (p : Params nx) (regs : List Region) (x : Fin n → ℝ) :
    jacM N p regs x = fun i k => jacM (N.breakAt dev) (p.snocExt (x g)) regs x i k +
      if k = g then extDer (N.breakAt dev) (p.snocExt (x g)) regs x (Fin.last nx) i else 0 := by
  set N' := N.breakAt dev
  set Φ : ℝ × (Fin n → ℝ) → Fin n → ℝ := fun z => residualTag N' (p.snocExt z.1) regs z.2
    with hΦdef
  have hε : Differentiable ℝ
      (fun z : ℝ × (Fin n → ℝ) => (Fin.snoc (α := fun _ => ℝ) p.ext z.1 : Fin (nx + 1) → ℝ)) := by
    rw [differentiable_pi]
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]; exact differentiable_fst
    · simp only [Fin.snoc_castSucc]; exact differentiable_const _
  have hΦd : Differentiable ℝ Φ :=
    residualTag_family_differentiable N' (p.snocExt 0) regs _ Prod.snd hε differentiable_snd
  set D := fderiv ℝ Φ (x g, x)
  have hΦ : HasFDerivAt Φ D (x g, x) := (hΦd _).hasFDerivAt
  have hF : HasFDerivAt (residualTag N p regs)
      (D.comp ((ContinuousLinearMap.proj g).prod (ContinuousLinearMap.id ℝ _))) x := by
    have hpair : HasFDerivAt (fun y : Fin n → ℝ => (y g, y))
        ((ContinuousLinearMap.proj g).prod (ContinuousLinearMap.id ℝ _)) x :=
      (hasFDerivAt_apply g x).prodMk (hasFDerivAt_id x)
    have h := HasFDerivAt.comp (g := Φ) (f := fun y : Fin n → ℝ => (y g, y)) x hΦ hpair
    have he : (Φ ∘ fun y : Fin n → ℝ => (y g, y)) = residualTag N p regs :=
      funext fun y => residualTag_breakAt hb p regs y
    rw [he] at h
    exact h
  have hJ' : HasFDerivAt (residualTag N' (p.snocExt (x g)) regs)
      (D.comp ((0 : (Fin n → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _))) x :=
    hΦ.comp x ((hasFDerivAt_const (x g) x).prodMk (hasFDerivAt_id x))
  have hpair2 : HasDerivAt (fun u : ℝ => (u, x)) ((1 : ℝ), (0 : Fin n → ℝ)) (x g) :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have hbd : HasDerivAt (fun u => residualTag N' (p.snocExt u) regs x) (D (1, 0)) (x g) :=
    HasFDerivAt.comp_hasDerivAt (l := Φ) (f := fun u : ℝ => (u, x)) (x g) hΦ hpair2
  have hext : extDer N' (p.snocExt (x g)) regs x (Fin.last nx) = D (1, 0) := by
    simp only [extDer, Params.snocExt_last, Params.snocExt_setExt_last]
    exact hbd.deriv
  funext i k
  rw [hext]
  simp only [jacM, hF.fderiv, hJ'.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.id_apply,
    zero_apply]
  have hsplit : ((Pi.single k (1 : ℝ) : Fin n → ℝ) g, (Pi.single k (1 : ℝ) : Fin n → ℝ)) =
      ((Pi.single k (1 : ℝ) : Fin n → ℝ) g) • ((1 : ℝ), (0 : Fin n → ℝ)) +
        ((0 : ℝ), (Pi.single k (1 : ℝ) : Fin n → ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul]
  by_cases hk : k = g
  · subst hk; simp [add_comm]
  · simp [hk, Ne.symm hk]

/-- The point version: where the guards hold strictly and the enclosure hypotheses hold for the
tagged Jacobian `M` and source derivative `b` at `x`, the transfer gain to every node `o` exists
and lies within `w o` of `x̃ o`. -/
theorem transferGain_of_bounds {r' nx' : ℕ} (N : Netlist n r' nx') (p : Params nx')
    (regs : List Region) (k : Fin nx') (x : Fin n → ℝ) (hG : Guards N p regs x)
    (C Bm : Matrix (Fin n) (Fin n) ℝ) (xt w R : Fin n → ℝ) (q : ℝ) (hw : ∀ i, 0 < w i)
    (hq : q < 1) (hBq : ∀ i, (Bm *ᵥ w) i ≤ q * w i) (hself : ∀ i, R i + (Bm *ᵥ w) i ≤ w i)
    (hB : ∀ i k', |(1 - C * jacM N p regs x) i k'| ≤ Bm i k')
    (hR : ∀ i, |(C *ᵥ (jacM N p regs x *ᵥ xt + extDer N p regs x k)) i| ≤ R i)
    (o : Fin n) : ∃ a, TransferGain N p x k o a ∧ |a - xt o| ≤ w o := by
  set M := jacM N p regs x
  set b := extDer N p regs x k
  obtain ⟨hU, hbd⟩ := linsolve_enclosure M C Bm (-b) xt w R q hw hq hB
    (by simpa [sub_neg_eq_add] using hR) hBq hself
  set J := fderiv ℝ (residualTag N p regs) x
  have hJM : ∀ z, J z = M *ᵥ z := fun z => clm_apply_eq_mulVec J z
  refine ⟨(M⁻¹ *ᵥ -b) o, ⟨J, b, M⁻¹ *ᵥ -b, residual_hasFDerivAt N p regs x hG,
    residual_ext_hasDerivAt N p regs k x hG, ⟨fun z z' hz => ?_, fun z => ?_⟩, ?_, rfl⟩, hbd o⟩
  · rw [hJM, hJM] at hz
    exact Matrix.mulVec_injective_iff_isUnit.mpr hU hz
  · obtain ⟨z', hz'⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hU z
    exact ⟨z', by rw [hJM, hz']⟩
  · rw [hJM, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hU), Matrix.one_mulVec]

/-- Certificate data of the gain solve on one leaf, in real numbers: a preconditioner `C`
(approximate inverse of the (broken) Jacobian), an approximate solution `xt` (`x̃`), weights
`w` (the enclosure half-widths of the solution: distinct from the DC tube widths) and the
contraction constant `q` (the checker fixes `9/10`). Untrusted: the theorem holds for any
values that pass. -/
structure GainCert (n : ℕ) where
  C : Matrix (Fin n) (Fin n) ℝ
  xt : Fin n → ℝ
  w : Fin n → ℝ
  q : ℝ

/-- The two enclosure bounds at one point: `|I − C·M| ≤ Bm` and `|C·(M·x̃ + b)| ≤ R`, with `M`
the tagged Jacobian of `N` at `x` and `b` its derivative in external parameter `k`. -/
def GainBounds {r' nx' : ℕ} (N : Netlist n r' nx') (p : Params nx') (regs : List Region)
    (k : Fin nx') (x : Fin n → ℝ) (Gc : GainCert n) (Bm : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin n → ℝ) : Prop :=
  (∀ i k', |(1 - Gc.C * jacM N p regs x) i k'| ≤ Bm i k') ∧
    ∀ i, |(Gc.C *ᵥ (jacM N p regs x *ᵥ Gc.xt + extDer N p regs x k)) i| ≤ R i

/-- **What a passing gain leaf means**, in real numbers: the contract the gain checker must meet,
for the DC leaf certificate `L` of the same leaf (same centre `c(p)`, tube, region tags) and the
gain certificate `Gc`. `Bm` and `R` are computed by the checker and are constant over the
leaf. With `x = c(p) + y` for `p` in the box and `y` in the DC tube:
* `transfer src o`: `src < nx`; `M`, `b` = tagged Jacobian of `N` at `p` and its derivative in
  external parameter `src`; and `s·x̃_o − w_o ≥ min`;
* `loop dev`: `N.brkGate dev = some g`; `M`, `b` = tagged Jacobian of the broken netlist
  `N.breakAt dev` at `p.snocExt (x g)` (test voltage at the gate node's voltage) and its
  derivative in the test voltage; and `s·(−x̃_g) − w_g ≥ min`
(`s = gainSign G`: `+1`, or `−1` for an inverting spec).
In both cases `w > 0`, `q < 1`, `Bm·w ≤ q·w`, `R + Bm·w ≤ w`, `|I − C·M| ≤ Bm`,
`|C·(M·x̃ + b)| ≤ R` (`x̃` approximates the solution of `M·x = −b`). -/
def GainLeafSem (N : Netlist n r nx) (G : GainSpec n) (B : Box (7 + nx)) (L : LeafCert n nx)
    (Gc : GainCert n) : Prop :=
  (∀ i, 0 < Gc.w i) ∧ Gc.q < 1 ∧
  ∃ (Bm : Matrix (Fin n) (Fin n) ℝ) (R : Fin n → ℝ),
    (∀ i, (Bm *ᵥ Gc.w) i ≤ Gc.q * Gc.w i) ∧ (∀ i, R i + (Bm *ᵥ Gc.w) i ≤ Gc.w i) ∧
    match G.kind with
    | .transfer src o =>
        ∃ h : src < nx, ((G.min : ℚ) : ℝ) ≤ gainSign G * Gc.xt o - Gc.w o ∧
          ∀ p : Params nx, B.Mem p.toVec → ∀ y ∈ tube L.w,
            GainBounds N p L.regs ⟨src, h⟩ (L.centre N.T0 p + y) Gc Bm R
    | .loop dev =>
        ∃ g, N.brkGate dev = some g ∧ ((G.min : ℚ) : ℝ) ≤ gainSign G * (-Gc.xt g) - Gc.w g ∧
          ∀ p : Params nx, B.Mem p.toVec → ∀ y ∈ tube L.w,
            GainBounds (N.breakAt dev) (p.snocExt ((L.centre N.T0 p + y) g)) L.regs
              (Fin.last nx) (L.centre N.T0 p + y) Gc Bm R

/-- The gain contract at a point of the DC tube where the guards hold gives `MeetsGain`. -/
theorem meetsGain_of_leaf (N : Netlist n r nx) (G : GainSpec n) (B : Box (7 + nx))
    (L : LeafCert n nx) (Gc : GainCert n) (h : GainLeafSem N G B L Gc) (p : Params nx)
    (hp : B.Mem p.toVec) (y : Fin n → ℝ) (hy : y ∈ tube L.w)
    (hG : Guards N p L.regs (L.centre N.T0 p + y)) :
    MeetsGain N G p (L.centre N.T0 p + y) := by
  obtain ⟨hw, hq, Bm, R, hBq, hself, hk⟩ := h
  unfold MeetsGain
  revert hk
  cases hkind : G.kind with
  | transfer src o =>
    rintro ⟨hsrc, hmin, hall⟩
    obtain ⟨hB, hR⟩ := hall p hp y hy
    obtain ⟨a, ha, hab⟩ := transferGain_of_bounds N p L.regs ⟨src, hsrc⟩ _ hG Gc.C Bm Gc.xt
      Gc.w R Gc.q hw hq hBq hself hB hR o
    exact ⟨hsrc, a, ha, hmin.trans (gainSign_le G hab)⟩
  | loop dev =>
    rintro ⟨g, hg, hmin, hall⟩
    obtain ⟨hB, hR⟩ := hall p hp y hy
    obtain ⟨a, ha, hab⟩ := transferGain_of_bounds (N.breakAt dev)
      (p.snocExt ((L.centre N.T0 p + y) g)) L.regs (Fin.last nx) _
      (guards_breakAt hg p L.regs _ hG) Gc.C Bm Gc.xt Gc.w R Gc.q hw hq hBq hself hB hR g
    refine ⟨-a, (loopGain_iff N p _ dev (-a)).mpr ⟨g, hg, by rwa [neg_neg]⟩, ?_⟩
    refine hmin.trans (gainSign_le G ?_)
    rw [show -a - -Gc.xt g = -(a - Gc.xt g) by ring, abs_neg]
    exact hab

/-- **Leaf theorem with gain.** DC contract `LeafSem` and gain contract `GainLeafSem` of the same
leaf ⇒ for every `p` in the box, the DC solution of the leaf (the one `leaf_sound` gives: in the
tube, meeting the specs, isolated within `Sp.rad`) meets the gain spec. -/
theorem gain_of_leaf (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n) (B : Box (7 + nx))
    (L : LeafCert n nx) (Gc : GainCert n) (h : LeafSem N Sp B L) (hg : GainLeafSem N G B L Gc)
    (p : Params nx) (hp : B.Mem p.toVec) :
    ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ ((Sp.rad i : ℚ) : ℝ)) → v' = v) ∧
      MeetsGain N G p v := by
  obtain ⟨y, hy, hsol, hin, huniq⟩ := leaf_unique_in_tube N Sp B L h p hp
  obtain ⟨-, -, -, -, hrad, Bm, ρ, -, -, hall⟩ := h
  have hty := (hall p hp).2 y hy
  refine ⟨L.centre N.T0 p + y, hsol, hty.2.1, fun v' hv' hnear => ?_,
    meetsGain_of_leaf N G B L Gc hg p hp y hy hty.1⟩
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

/-! ## Gain cover (`NetCheck.GTree`) and the final theorem -/

/-- The real gain certificate of a leaf (spec §9.7): every integer is a fixed point at
`D = 10^12`; `q = 9/10`. Missing entries read as `0` (the checker rejects wrong shapes). -/
noncomputable def GainCert.ofData (g : GainData) : GainCert n where
  C := fun i k => ofFx ((g.C.getD i.val []).getD k.val 0)
  xt := fun i => ofFx (g.x.getD i.val 0)
  w := fun i => ofFx (g.w.getD i.val 0)
  q := 9 / 10

/-- Every leaf of a gain tree satisfies `ok` on the integer box the tree assigns to it (the
splits as in `Tree.AllLeaves`). -/
def GTree.AllLeaves {m : ℕ} (ok : IBox m → LeafData → GainData → Prop) : GTree → IBox m → Prop
  | .leaf d g, B => ok B d g
  | .split dim cut lo hi, B =>
      dim < m ∧ GTree.AllLeaves ok lo (B.lower dim cut) ∧ GTree.AllLeaves ok hi (B.upper dim cut)

/-- Cover: every point of the root box lies in the box of some leaf satisfying `ok`. -/
theorem GTree.cover {m : ℕ} (ok : IBox m → LeafData → GainData → Prop) (tr : GTree) :
    ∀ (B : IBox m), GTree.AllLeaves ok tr B → ∀ x, B.toBox.Mem x →
      ∃ B' d g, ok B' d g ∧ B'.toBox.Mem x := by
  induction tr with
  | leaf d g => intro B h x hx; exact ⟨B, d, g, h, hx⟩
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

/-- Final theorem, generic in a gain cover: every leaf satisfies both contracts for one DC
certificate. -/
theorem dc_gain_of_cover (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (G : GainSpec n)
    (B0 : IBox (7 + nx)) (hroot : ∀ p : Params nx, p.In R → B0.toBox.Mem p.toVec) (cov : GTree)
    (hcov : GTree.AllLeaves (fun B _ _ => ∃ (L : LeafCert n nx) (Gc : GainCert n),
      LeafSem N Sp B.toBox L ∧ GainLeafSem N G B.toBox L Gc) cov B0) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGain N G p v := by
  intro p hp
  obtain ⟨B, d, g, ⟨L, Gc, hL, hG⟩, hmem⟩ := GTree.cover _ cov B0 hcov p.toVec (hroot p hp)
  exact gain_of_leaf N Sp G B.toBox L Gc hL hG p hmem

/-- **Final theorem (DC operating point and gain).** For a leaf check `check` on the leaves of a
gain cover (`NetCheck.GTree`: each leaf carries its DC data `d` and gain data `g`; the
checker runs the DC leaf check and the gain leaf check) whose `true` implies the DC
contract and the gain contract for one DC leaf certificate, and a cover whose every leaf
passes: for every parameter point in the ranges there is a DC solution that meets the specs,
is the only DC solution within `Sp.rad i` of it at every node, and meets the gain spec `G`
(`MeetsGain`: the gain exists, with an invertible (broken) Jacobian, and its signed value
`gainSign G · gain` is `≥ G.min`). The conclusion mentions no certificate data. -/
theorem dc_gain_of_check (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (G : GainSpec n)
    (check : IBox (7 + nx) → LeafData → GainData → Bool)
    (check_sound : ∀ B d g, check B d g = true → ∃ (L : LeafCert n nx) (Gc : GainCert n),
      LeafSem N Sp B.toBox L ∧ GainLeafSem N G B.toBox L Gc)
    (B0 : IBox (7 + nx)) (hroot : ∀ p : Params nx, p.In R → B0.toBox.Mem p.toVec) (cov : GTree)
    (hcov : GTree.AllLeaves (fun B d g => check B d g = true) cov B0) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGain N G p v := by
  intro p hp
  obtain ⟨B, d, g, hc, hmem⟩ := GTree.cover _ cov B0 hcov p.toVec (hroot p hp)
  obtain ⟨L, Gc, hL, hG⟩ := check_sound B d g hc
  exact gain_of_leaf N Sp G B.toBox L Gc hL hG p hmem

end Net
