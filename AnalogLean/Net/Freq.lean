import AnalogLean.Net.Gain

/-!
# Small-signal frequency response, stage S1 (constant capacitances, spec §13): trusted definitions

The definitions a designer audits for the frequency theorems:

* `capM N`: the small-signal capacitance matrix over the free nodes (µF, so that `ω·C` with
  `ω` in rad/s is in µS like the Jacobian), stamped from two-terminal capacitors. These
  are the netlist's capacitor elements and, per MOS, its constant gate overlap capacitances
  (`Cgs = cgso·W`, `Cgd = cgdo·W`, from the netlist's `ovN`/`ovP`, default `0`). Constant
  capacitances only; `capM` does not depend on the operating point. No intrinsic (Meyer) or
  junction capacitance; relative to a full device model the effect of the omitted capacitances
  is unknown in sign (stage S2, `AnalogLean/Net/FreqS2.lean`, adds the Meyer gate capacitance
  per region). Pins: `capM_symm`, `capCharge_eq` (`capM`, `capU` are the derivatives
  of the capacitor charge `capCharge`), `dotProduct_capM` and `capM_psd` (`xᵀCx = Σ c'·(x_a −
  x_b)² ≥ 0` for nonnegative values); a textbook RC low-pass instance is in
  `AnalogLeanTests/NetFreq.lean`.
* `capU N k`: the capacitive coupling of each free node to the rails driven by external
  parameter `k` (the `jω·c_u` term of the right-hand side: a source's AC voltage pushes current
  through the capacitors on its rail).
* `TransferAt`: the transfer function `H(jω)` from external parameter `k` to node `o`:
  `(J + jωC)·x = −(b + jω·c_u)`, `H = x_o`, with `J`, `b` exactly those of `TransferGain`.
* `LoopGainAt`: the return ratio `T(jω)` of the gate-voltage-controlled current `gm·v_g` of a
  MOS: `J'`, `b` of the broken netlist (exactly those of `LoopGain`), the capacitances of the
  ORIGINAL netlist (every capacitor stays connected, the broken device's gate capacitances on
  its original gate node: only the device's dependence on `v_g` is redirected to the test
  source; it keeps its own `−gm·v_s`, `gds` and body terms), `(J' + jωC)·x = −b`, `T = −x_g`.
  Equivalently `1 + T = det(J + jωC)/det(J' + jωC)` (`J = J' + b·e_gᵀ`). Not Bode's return
  ratio of the parameter `gm` when the device's source is a free node.
* `MeetsUGF`: `f > 0` and the loop gain has modulus at least 1 on the whole band `[0, 2πf]`
  (rad/s), so its first unity crossing is at or above `f` (Hz).
* `MeetsPM`: at every frequency the loop gain exists, and where `|T| ≥ 1` its angle from the
  negative real axis is at least `arctan t` (`t` rational, no `π`).

The DC semantics is unchanged: `residual` ignores capacitors (a capacitor is an open circuit
at DC, `elemOut`), so the operating point `v` these functions are evaluated at is the DC
solution of the same netlist. The definitions accept any capacitance value; a negative one is
not a physical capacitor and is rejected outside the semantics: by the front end (capacitor
cards) and by the frequency checker's structure stage (`NetCheck.ugfStructureOk`: every
capacitor `c ≥ 0` and overlap `≥ 0`; no DC or gain check reads capacitances).

At `ω = 0` the two functions are the DC quantities (`transferAt_zero`, `loopGainAt_zero`).
The complex system is equivalent to the real `2n` system `[[M, −ωC], [ωC, M]]` (`acM_iff_blk`),
which is what the checker encloses.

Not modelled: junction (drain/source–bulk) capacitances, gate–bulk overlap (CGBO), the intrinsic
Meyer gate capacitances (stage S2), any bias dependence of a capacitance, and inductors.
-/

namespace Net

open NetCheck Matrix Complex

variable {n r nx : ℕ}

/-! ## Capacitances (stage S1: constant) -/

/-- Weight of a terminal at free node `i`: `1` if it is that node, else `0` (ground and rails
are not unknowns). -/
def nodeW (a : Node n r) (i : Fin n) : ℝ := if a = .free i then 1 else 0

/-- Weight of a terminal in external parameter `k`: `1` if it is a rail whose voltage is
`.ext k`, else `0`. -/
def railW (N : Netlist n r nx) (k : Fin nx) : Node n r → ℝ
  | .rail j => if N.railVal j = .ext k then 1 else 0
  | _ => 0

/-- Gate overlap capacitances `(cgso, cgdo)` of a polarity, F per µm of gate width: the
netlist's `ovN` / `ovP` (default `0`). The loop break keeps them (`breakAt_ovN`, `breakAt_ovP`). -/
def ovCaps (N : Netlist n r nx) (pol : Pol) : ℚ × ℚ := ((N.ov pol).cgso, (N.ov pol).cgdo)

theorem breakAt_ovN (N : Netlist n r nx) (dev : String) : (N.breakAt dev).ovN = N.ovN := rfl

theorem breakAt_ovP (N : Netlist n r nx) (dev : String) : (N.breakAt dev).ovP = N.ovP := rfl

theorem ovCaps_breakAt (N : Netlist n r nx) (dev : String) (pol : Pol) :
    ovCaps (N.breakAt dev) pol = ovCaps N pol := by
  cases pol <;> rfl

/-- The two-terminal capacitors `(a, b, c)` (farads) of one element: a capacitor element; for a
MOS of width `W = wl·l` (µm, multiplicity included) its gate–source overlap `cgso·W` and
gate–drain overlap `cgdo·W` (`ovCaps` of its polarity, from the netlist's `ovN`/`ovP`); nothing for the
others. -/
def elemCaps (N : Netlist n r nx) : Elem n r nx → List (Node n r × Node n r × ℚ)
  | .cap _ a b c => [(a, b, c)]
  | .mos _ _ pol d g s _ wl l =>
      [(g, s, (ovCaps N pol).1 * (wl * l)), (g, d, (ovCaps N pol).2 * (wl * l))]
  | _ => []

/-- All two-terminal capacitors of the netlist, in element order. -/
def capList (N : Netlist n r nx) : List (Node n r × Node n r × ℚ) :=
  N.elems.flatMap (elemCaps N)

/-- **The capacitance matrix** (µF): `C i k = Σ 10⁶·c·(wₐ(i) − w_b(i))·(wₐ(k) − w_b(k))` over the
capacitors `(a, b, c)`, `w = nodeW`: the derivative of the charge leaving node `i` through the
capacitors with respect to the voltage of node `k`. A capacitor between two free nodes stamps
`+c` on both diagonals and `−c` off the diagonal; one to ground or a rail stamps its free
node's diagonal only. -/
noncomputable def capM (N : Netlist n r nx) : Matrix (Fin n) (Fin n) ℝ := fun i k =>
  ((capList N).map fun c =>
    10 ^ 6 * (c.2.2 : ℝ) * (nodeW c.1 i - nodeW c.2.1 i) * (nodeW c.1 k - nodeW c.2.1 k)).sum

/-- **The source coupling** (µF): `c_u i = Σ 10⁶·c·(wₐ(i) − w_b(i))·(ρₐ − ρ_b)` with `ρ = railW N k`:
the derivative of the charge leaving node `i` through the capacitors with respect to the value
of external parameter `k` (the voltage of the rails it drives). -/
noncomputable def capU (N : Netlist n r nx) (k : Fin nx) : Fin n → ℝ := fun i =>
  ((capList N).map fun c =>
    10 ^ 6 * (c.2.2 : ℝ) * (nodeW c.1 i - nodeW c.2.1 i) *
      (railW N k c.1 - railW N k c.2.1)).sum

/-! ## The complex system -/

/-- The matrix of a linear map on `ℝⁿ` (column `k` = its value at `e_k`). -/
def clmMat (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k => L (Pi.single k 1) i

/-- `M + jω·C` as a complex matrix. -/
noncomputable def acM (M C : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i k => (M i k : ℂ) + ((ω * C i k : ℝ) : ℂ) * I

/-- **Transfer function** `H(jω)` from external parameter `k` (a ranged source) to free node
`o` at the voltages `v` (meant: a DC solution) and angular frequency `ω` (rad/s):

* `J = ∂F/∂v` and `b = ∂F/∂u_k`: exactly as in `TransferGain` (the DC residual's derivatives);
* `C = capM N`, `c_u = capU N k`;
* `J + jωC` is invertible (stated, not assumed), and `z = x_o` where
  `(J + jωC)·x = −(b + jω·c_u)`.

This is the linearised (small-signal) response of the model with its capacitors, the quantity
SPICE `.ac` computes for `v(o)` with an AC source of amplitude 1 on `k` (V/V or V/µA) when `k`
is a source. When `k` is a ranged `λ0` parameter the definition still applies (a sensitivity
with `c_u = 0`) but has no SPICE `.ac` meaning. At `ω = 0` it is `TransferGain`
(`transferAt_zero`). -/
def TransferAt (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (k : Fin nx) (o : Fin n)
    (ω : ℝ) (z : ℂ) : Prop :=
  ∃ (J : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (b : Fin n → ℝ) (x : Fin n → ℂ),
    HasFDerivAt (residual N p) J v ∧
    HasDerivAt (fun u => residual N (p.setExt k u) v) b (p.ext k) ∧
    IsUnit (acM (clmMat J) (capM N) ω) ∧
    acM (clmMat J) (capM N) ω *ᵥ x = (fun i => -((b i : ℂ) + ((ω * capU N k i : ℝ) : ℂ) * I)) ∧
    z = x o

/-- **Loop gain (return ratio) at angular frequency `ω`**, broken at the gate of the MOS named
`dev`, at the voltages `v` (meant: a DC solution):

* `N.brkGate dev = some g` (as in `LoopGain`);
* `J' = ∂F'/∂v` and `b = ∂F'/∂vt` of the broken residual at the test voltage `vt = v g`:
  exactly as in `LoopGain`;
* `C = capM N`, the capacitances of the ORIGINAL netlist: every capacitor stays connected,
  including the broken device's own gate overlap capacitances, which stay on its original gate
  node `g` (the gate loading stays on `g`). Only the device's dependence on `v_g` is redirected
  to the test source: `J' = J − b·e_gᵀ` removes `gm` from column `g` only, and the device keeps
  its own `−gm·v_s`, `gds` and body terms. So `T` is the return ratio of the
  gate-voltage-controlled current `gm·v_g` of `dev`; equivalently
  `1 + T = det(J + jωC)/det(J' + jωC)` (matrix determinant lemma; not proven in Lean). It is not Bode's return ratio of the parameter `gm`
  when the device's source is a free node, not Middlebrook's or Tian's measured `T`, and not a
  plain L/C break (which would move the device's gate capacitances with its gate);
* `J' + jωC` is invertible (stated), and `T = −x_g` where `(J' + jωC)·x = −b`.

At `ω = 0` it is `LoopGain` (`loopGainAt_zero`). Positive real at low frequency for negative
feedback. -/
def LoopGainAt (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (dev : String) (ω : ℝ)
    (T : ℂ) : Prop :=
  ∃ g, N.brkGate dev = some g ∧
    ∃ (J' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (b : Fin n → ℝ) (x : Fin n → ℂ),
      HasFDerivAt (residualBrk N p dev (v g)) J' v ∧
      HasDerivAt (fun vt => residualBrk N p dev vt v) b (v g) ∧
      IsUnit (acM (clmMat J') (capM N) ω) ∧
      acM (clmMat J') (capM N) ω *ᵥ x = (fun i => -(b i : ℂ)) ∧ T = -x g

/-- **Unity-gain frequency spec**: `f > 0` (Hz), and at every angular frequency
`ω ∈ [0, 2π·f]` the loop gain broken at `dev` exists (its system is invertible) and has modulus
at least `1`. So `|T| ≥ 1` on the whole band: the loop's first unity crossing is at or above `f`
(later crossings are not excluded). A statement about the magnitude only: it says nothing about
the phase, stability or the closed-loop response. `C = capM N` holds explicit capacitors and
constant gate overlaps only (no Meyer or junction capacitance); relative to a full device
model the effect of the omitted capacitances is unknown in sign. -/
def MeetsUGF (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (dev : String) (f : ℝ) :
    Prop :=
  0 < f ∧ ∀ ω : ℝ, 0 ≤ ω → ω ≤ 2 * Real.pi * f → ∃ T, LoopGainAt N p v dev ω T ∧ 1 ≤ ‖T‖

/-- **Phase-margin spec** with rational `t > 0` (meant: `t ≥ tan φ` for a margin `φ`, so
`arctan t ≥ φ`; `0 < t` is part of the statement): at every angular frequency `ω ≥ 0` the loop gain broken at `dev` exists (its
system is invertible), and wherever `|T| ≥ 1` the angle between `T` and the negative real axis,
`|arg(−T)|` (radians, in `[0, π]`), is at least `arctan t`. With `T` the return ratio (positive
at DC for negative feedback) the return difference is `1 + T`, and `|arg(−T)|` at `|T| = 1` is
the usual phase margin: `|arg(−T)|` is the angle at `0` between `T` and the critical point `−1`,
and since `T(jω)` is continuous in `ω` the bound keeps the locus away from `−1` wherever
`|T| ≥ 1`. No crossover frequency is named and none is required: the statement holds at every
frequency where the loop gain is at least `1`, including several crossings.

What it is not: not a stability proof (nothing about open-loop right-half-plane poles,
encirclements of `−1` or the gain margin); vacuous in its phase part when `|T| < 1` everywhere,
e.g. `|T(0)| < 1` (pair it with a gain or UGF spec); margins of `90°` or more are not
expressible (`arctan t < π/2`). `t ≤ 0` would make the phase part trivial (`arctan t ≤ 0`),
so the statement requires `0 < t`. -/
def MeetsPM (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (dev : String) (t : ℚ) :
    Prop :=
  0 < t ∧ ∀ ω : ℝ, 0 ≤ ω → ∃ T, LoopGainAt N p v dev ω T ∧
    (1 ≤ ‖T‖ → Real.arctan (t : ℝ) ≤ |Complex.arg (-T)|)

/-! ## Pins of the capacitance matrix -/

/-- `capM` is symmetric. -/
theorem capM_symm (N : Netlist n r nx) (i k : Fin n) : capM N i k = capM N k i := by
  unfold capM
  congr 1
  apply List.map_congr_left
  intro c _
  ring

/-- Voltage of a terminal, linear part: the free-node voltages `v` and the external parameter
values `u` (a rail held at a constant contributes `0`: constants do not change the derivatives). -/
noncomputable def nodeLin (N : Netlist n r nx) (v : Fin n → ℝ) (u : Fin nx → ℝ) (a : Node n r) :
    ℝ :=
  ∑ i, nodeW a i * v i + ∑ k, railW N k a * u k

/-- **Capacitor charge** (pC with µF and V): the charge leaving free node `i` through the
capacitors, `Σ 10⁶·c·(w_a(i) − w_b(i))·(V_a − V_b)` over the capacitors `(a, b, c)`. -/
noncomputable def capCharge (N : Netlist n r nx) (v : Fin n → ℝ) (u : Fin nx → ℝ) : Fin n → ℝ :=
  fun i => ((capList N).map fun c =>
    10 ^ 6 * (c.2.2 : ℝ) * (nodeW c.1 i - nodeW c.2.1 i) *
      (nodeLin N v u c.1 - nodeLin N v u c.2.1)).sum

/-- One capacitor's charge term, split into its `v` and `u` parts. -/
theorem cap_term_split (N : Netlist n r nx) (v : Fin n → ℝ) (u : Fin nx → ℝ) (s : ℝ)
    (a b : Node n r) :
    s * (nodeLin N v u a - nodeLin N v u b) =
      ∑ k, s * (nodeW a k - nodeW b k) * v k + ∑ k, u k * (s * (railW N k a - railW N k b)) := by
  have h1 : ∑ i, nodeW a i * v i - ∑ i, nodeW b i * v i = ∑ i, (nodeW a i - nodeW b i) * v i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ k, railW N k a * u k - ∑ k, railW N k b * u k =
      ∑ k, (railW N k a - railW N k b) * u k := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  calc s * (nodeLin N v u a - nodeLin N v u b)
      = s * (∑ i, (nodeW a i - nodeW b i) * v i) + s * (∑ k, (railW N k a - railW N k b) * u k) := by
        rw [← h1, ← h2]; unfold nodeLin; ring
    _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun i _ => by ring
        · exact Finset.sum_congr rfl fun k _ => by ring

/-- **Pin: `capM` and `capU` are the derivatives of the charge.** The charge is affine in the
voltages and the external parameters: `q(v, u) = C·v + Σ_k u_k·c_u(k)`, so `C = ∂q/∂v` and
`c_u(k) = ∂q/∂u_k`. -/
theorem capCharge_eq (N : Netlist n r nx) (v : Fin n → ℝ) (u : Fin nx → ℝ) :
    capCharge N v u = capM N *ᵥ v + ∑ k, u k • capU N k := by
  funext i
  simp only [capCharge, capM, capU, Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  induction capList N with
  | nil => simp
  | cons c L ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, mul_add, Finset.sum_add_distrib]
    have hc := cap_term_split N v u (10 ^ 6 * (c.2.2 : ℝ) * (nodeW c.1 i - nodeW c.2.1 i)) c.1 c.2.1
    linear_combination ih + hc

/-- **Pin: the quadratic form of `capM`**: `xᵀ·C·x = Σ 10⁶·c·(x_a − x_b)²` over the capacitors
(`x_a` the voltage of terminal `a` with every rail at `0`). -/
theorem dotProduct_capM (N : Netlist n r nx) (x : Fin n → ℝ) :
    x ⬝ᵥ (capM N *ᵥ x) = ((capList N).map fun c =>
      10 ^ 6 * (c.2.2 : ℝ) * (nodeLin N x 0 c.1 - nodeLin N x 0 c.2.1) ^ 2).sum := by
  have hq := capCharge_eq N x 0
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hq
  rw [← hq]
  have hw : ∀ a b : Node n r, ∑ i, x i * (nodeW a i - nodeW b i) =
      nodeLin N x 0 a - nodeLin N x 0 b := by
    intro a b
    simp only [nodeLin, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [capCharge, dotProduct]
  induction capList N with
  | nil => simp
  | cons c L ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
    rw [← ih]
    congr 1
    have := hw c.1 c.2.1
    calc ∑ i, x i * (10 ^ 6 * (c.2.2 : ℝ) * (nodeW c.1 i - nodeW c.2.1 i) *
          (nodeLin N x 0 c.1 - nodeLin N x 0 c.2.1))
        = 10 ^ 6 * (c.2.2 : ℝ) * (nodeLin N x 0 c.1 - nodeLin N x 0 c.2.1) *
            ∑ i, x i * (nodeW c.1 i - nodeW c.2.1 i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [this]; ring

/-- **Pin: `capM` is positive semidefinite** when every capacitance is nonnegative. -/
theorem capM_psd (N : Netlist n r nx) (h : ∀ c ∈ capList N, 0 ≤ c.2.2) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (capM N *ᵥ x) := by
  rw [dotProduct_capM]
  refine List.sum_nonneg fun y hy => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
  have : (0 : ℝ) ≤ (c.2.2 : ℝ) := by exact_mod_cast h c hc
  positivity

/-! ## At zero frequency: the DC quantities -/

theorem clmMat_mulVec (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (z : Fin n → ℝ) :
    clmMat L *ᵥ z = L z :=
  (clm_apply_eq_mulVec L z).symm

theorem acM_zero (M C : Matrix (Fin n) (Fin n) ℝ) :
    acM M C 0 = M.map (fun a : ℝ => (a : ℂ)) := by
  funext i k; simp [acM]

theorem map_ofReal_mulVec (M : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    M.map (fun a : ℝ => (a : ℂ)) *ᵥ (fun i => (y i : ℂ)) = fun i => ((M *ᵥ y) i : ℂ) := by
  funext i; simp [Matrix.mulVec, dotProduct]

theorem isUnit_map_ofReal (M : Matrix (Fin n) (Fin n) ℝ) :
    IsUnit (M.map (fun a : ℝ => (a : ℂ))) ↔ IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    isUnit_iff_ne_zero]
  have : (M.map (fun a : ℝ => (a : ℂ))).det = (M.det : ℂ) := by
    exact (RingHom.map_det Complex.ofRealHom M).symm
  rw [this, Complex.ofReal_ne_zero]

/-- A complex system with a real matrix and a real right-hand side: invertible with solution
`x` iff the real system is, with a real solution `y` and `x = y`. -/
theorem ofReal_sys_iff (M : Matrix (Fin n) (Fin n) ℝ) (rhs : Fin n → ℝ) (x : Fin n → ℂ) :
    (IsUnit (M.map (fun a : ℝ => (a : ℂ))) ∧
        M.map (fun a : ℝ => (a : ℂ)) *ᵥ x = fun i => (rhs i : ℂ)) ↔
      ∃ y : Fin n → ℝ, IsUnit M ∧ M *ᵥ y = rhs ∧ x = fun i => (y i : ℂ) := by
  constructor
  · rintro ⟨hU, hx⟩
    have hU' := (isUnit_map_ofReal M).mp hU
    refine ⟨M⁻¹ *ᵥ rhs, hU', ?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hU'),
        Matrix.one_mulVec]
    · apply Matrix.mulVec_injective_iff_isUnit.mpr hU
      rw [hx, map_ofReal_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hU'), Matrix.one_mulVec]
  · rintro ⟨y, hU, hy, rfl⟩
    exact ⟨(isUnit_map_ofReal M).mpr hU, by rw [map_ofReal_mulVec, hy]⟩

/-- A linear map on `ℝⁿ` is bijective iff its matrix is invertible. -/
theorem bijective_iff_isUnit (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    Function.Bijective L ↔ IsUnit (clmMat L) := by
  have hL : ⇑L = fun z => clmMat L *ᵥ z := funext fun z => (clmMat_mulVec L z).symm
  rw [hL]
  constructor
  · exact fun h => Matrix.mulVec_injective_iff_isUnit.mp h.1
  · exact fun h => ⟨Matrix.mulVec_injective_iff_isUnit.mpr h,
      Matrix.mulVec_surjective_iff_isUnit.mpr h⟩

/-- **Pin: at `ω = 0` the transfer function is the DC transfer gain.** -/
theorem transferAt_zero (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (k : Fin nx)
    (o : Fin n) (z : ℂ) :
    TransferAt N p v k o 0 z ↔ ∃ a : ℝ, TransferGain N p v k o a ∧ z = a := by
  constructor
  · rintro ⟨J, b, x, hJ, hb, hU, hx, rfl⟩
    rw [acM_zero] at hU hx
    have hx' : (clmMat J).map (fun a : ℝ => (a : ℂ)) *ᵥ x = fun i => ((-b i : ℝ) : ℂ) := by
      rw [hx]; funext i; simp
    obtain ⟨y, hU', hy, rfl⟩ := (ofReal_sys_iff _ _ x).mp ⟨hU, hx'⟩
    refine ⟨y o, ⟨J, b, y, hJ, hb, (bijective_iff_isUnit J).mpr hU', ?_, rfl⟩, rfl⟩
    rw [← clmMat_mulVec, hy]; rfl
  · rintro ⟨a, ⟨J, b, y, hJ, hb, hbij, hy, rfl⟩, rfl⟩
    have hU := (bijective_iff_isUnit J).mp hbij
    obtain ⟨hUc, hxc⟩ := (ofReal_sys_iff (clmMat J) (fun i => -b i) (fun i => (y i : ℂ))).mpr
      ⟨y, hU, by rw [clmMat_mulVec, hy]; rfl, rfl⟩
    refine ⟨J, b, fun i => (y i : ℂ), hJ, hb, by rw [acM_zero]; exact hUc, ?_, rfl⟩
    rw [acM_zero, hxc]; funext i; simp

/-- **Pin: at `ω = 0` the loop gain is the DC loop gain.** -/
theorem loopGainAt_zero (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (dev : String)
    (T : ℂ) : LoopGainAt N p v dev 0 T ↔ ∃ t : ℝ, LoopGain N p v dev t ∧ T = t := by
  constructor
  · rintro ⟨g, hg, J, b, x, hJ, hb, hU, hx, rfl⟩
    rw [acM_zero] at hU hx
    have hx' : (clmMat J).map (fun a : ℝ => (a : ℂ)) *ᵥ x = fun i => ((-b i : ℝ) : ℂ) := by
      rw [hx]; funext i; simp
    obtain ⟨y, hU', hy, rfl⟩ := (ofReal_sys_iff _ _ x).mp ⟨hU, hx'⟩
    refine ⟨-y g, ⟨g, hg, J, b, y, hJ, hb, (bijective_iff_isUnit J).mpr hU', ?_, rfl⟩, by simp⟩
    rw [← clmMat_mulVec, hy]; rfl
  · rintro ⟨t, ⟨g, hg, J, b, y, hJ, hb, hbij, hy, rfl⟩, rfl⟩
    have hU := (bijective_iff_isUnit J).mp hbij
    obtain ⟨hUc, hxc⟩ := (ofReal_sys_iff (clmMat J) (fun i => -b i) (fun i => (y i : ℂ))).mpr
      ⟨y, hU, by rw [clmMat_mulVec, hy]; rfl, rfl⟩
    refine ⟨g, hg, J, b, fun i => (y i : ℂ), hJ, hb, by rw [acM_zero]; exact hUc, ?_, by simp⟩
    rw [acM_zero, hxc]; funext i; simp

/-! ## The real `2n` system -/

/-- The real block matrix `[[M, −ωC], [ωC, M]]` of `M + jωC`, indexed by `Fin n ⊕ Fin n`
(real parts, then imaginary parts). -/
def blkM (M C : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks M (-(ω • C)) (ω • C) M

/-- A complex vector as its real and imaginary parts. -/
def reIm (x : Fin n → ℂ) : Fin n ⊕ Fin n → ℝ := Sum.elim (fun i => (x i).re) (fun i => (x i).im)

theorem reIm_injective : Function.Injective (reIm (n := n)) := by
  intro x y h
  funext i
  apply Complex.ext
  · exact congrFun h (Sum.inl i)
  · exact congrFun h (Sum.inr i)

theorem reIm_surjective : Function.Surjective (reIm (n := n)) := by
  intro z
  refine ⟨fun i => ⟨z (Sum.inl i), z (Sum.inr i)⟩, ?_⟩
  funext s; cases s <;> rfl

theorem blkM_mulVec (M C : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) (x : Fin n → ℂ) :
    blkM M C ω *ᵥ reIm x = reIm (acM M C ω *ᵥ x) := by
  funext s
  cases s with
  | inl i =>
    simp [blkM, reIm, acM, Matrix.mulVec, dotProduct, Complex.re_sum]
    ring
  | inr i =>
    simp [blkM, reIm, acM, Matrix.mulVec, dotProduct, Complex.im_sum]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => add_comm _ _

/-- **The complex system is the real `2n` system**: `M + jωC` is invertible iff the block matrix
is, and `(M + jωC)·x = y` iff `[[M, −ωC], [ωC, M]]·(Re x, Im x) = (Re y, Im y)`. -/
theorem acM_iff_blk (M C : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) (x y : Fin n → ℂ) :
    (IsUnit (acM M C ω) ↔ IsUnit (blkM M C ω)) ∧
      (acM M C ω *ᵥ x = y ↔ blkM M C ω *ᵥ reIm x = reIm y) := by
  refine ⟨?_, ?_⟩
  · rw [← Matrix.mulVec_injective_iff_isUnit, ← Matrix.mulVec_injective_iff_isUnit]
    constructor
    · intro h z z' hz
      obtain ⟨a, rfl⟩ := reIm_surjective z
      obtain ⟨a', rfl⟩ := reIm_surjective z'
      rw [blkM_mulVec, blkM_mulVec] at hz
      exact congrArg reIm (h (reIm_injective hz))
    · intro h a a' ha
      apply reIm_injective
      apply h
      simp only [blkM_mulVec, ha]
  · rw [blkM_mulVec]
    exact ⟨fun h => by rw [h], fun h => reIm_injective h⟩

end Net
