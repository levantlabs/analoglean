import AnalogLean.Net.Dev.FreqS2Sem

/-!
# Closed-loop stability and closed-loop bandwidth/peaking, stage S2 (trusted definition)

**Dynamics.** At a DC solution `v` of the netlist at the parameter point `p` the node
equations are `F(v) + C·dv/dt = 0`, `F = residual N p` (KCL, current leaving each node, µA)
and `C` the capacitance matrix (derivative of the charge leaving each node, µF). Linearised at
`v`: `C·ẋ = −J·x`, `J = DF(v)`. A *natural frequency* is an `s ∈ ℂ` with `(J + s·C)·x = 0`
for some `x ≠ 0` (a solution `x·e^{s·t}` of the linearisation; `s` in rad/s). `C` ranges over
the admissible set of the S2 frequency specs (`CapAdm`: capacitor elements, overlaps and every
Meyer value inside its region's box), and every statement holds for EVERY admissible `C`.

**`PencilStable M C σ`**: `C` is invertible and every natural frequency of the pencil
`M + s·C` has `Re s < −σ`. With `C` invertible these are exactly the eigenvalues of `−C⁻¹M`
(`pencilStable_iff_spectrum`).

**`StableAt2 N p v σ`** (`σ` rational, rad/s, the damping margin; `σ = 0` allowed):
* `0 < n` and `0 ≤ σ`;
* `v` is a DC solution at `p` (`IsDCSolution`);
* the admissible set is non-empty (so the `∀ C` is not vacuous);
* the residual has a derivative `J` at `v` (unique; a non-differentiable residual makes the
  statement false);
* `PencilStable J C σ` for every admissible `C`.

**Algebraic modes and `C.det ≠ 0`.** An `x ≠ 0` with `C·x = 0` is a node combination carrying
no capacitance. For it the pencil condition reads `J·x = 0`, independent of `s`: if `J·x = 0`
every `s` (`s = 0` included) is a natural frequency and the statement is false
(`not_pencilStable_of_common_kernel`); if `J·x ≠ 0` no `s` is, and a clause on finite natural
frequencies alone would say nothing about it. The definition therefore requires `C.det ≠ 0`
for every admissible `C`: no algebraic modes at all. This **fails closed**: `C` is singular
whenever, at some admissible `C`, a SET of nodes has no capacitive path to ground or a rail —
a single node with no capacitance (a zero row, `not_pencilStable_of_zero_row`), but also two
nodes joined only by a floating capacitor (every row nonzero, the sum of the two node voltages
uncharged, det 0), or a Miller-compensation node pair whose other capacitances are Meyer boxes
containing 0. Such a netlist gets no stability theorem (`not_stableAt2_of_det_eq_zero`); there
is no DAE semantics. The generator names the node sets (the kernel of `C` at the offending
admissible choice). The certificate (`X` symmetric and `X ≻ 0`, and
`CᵀXJ + JᵀXC − 2σ·CᵀXC ≻ 0` on the leaf) proves `C` invertible itself.

**Limits.**
* Linearised stability only: local asymptotic stability of the nonlinear circuit by
  Lyapunov's indirect method is not proven (it would need `F` to be `C¹` near `v` and the
  ODE's existence theory); no region of attraction.
* The capacitance model is S2's: capacitor elements, gate overlaps and Meyer gate capacitances
  in their region's box. Meyer's model is not charge-conserving. Junction capacitances and
  gate–bulk overlap (CGBO) are not modelled, and **the effect of the omitted capacitances is
  unknown in sign** (they can move natural frequencies and peaking either way). Resistive
  parasitics, inductance, substrate and package are absent.
* Only the DC solution `v` it names: nothing about other DC states, start-up, large-signal
  behaviour or slewing.
* `σ` is a decay-rate margin (`Re s < −σ`), not a phase margin or a settling-time bound.
* `n = 0` makes the statement trivially true; the certificate audit requires `n > 0`.

**`MeetsBW2 N p v k o f a b`** (closed-loop bandwidth and peaking of the transfer function
from external parameter `k` to node `o`, S2 functions `TransferAtC`): `0 < f`, `0 < a`, `v` a
DC solution, the admissible pairs `(C, c_u)` non-empty, and for EVERY admissible pair, with
`z₀` the transfer at `ω = 0` (`z₀ ≠ 0`, the DC gain):
* bandwidth: `|H(jω)| ≥ a·|z₀|` for every `ω ∈ [0, 2π·f]` (`f` in Hz);
* peaking: `|H(jω)| ≤ b·|z₀|` for every `ω ≥ 0`;
* the transfer exists at every `ω ≥ 0` (`TransferAtC` requires `J + jωC` invertible).
dB direction: `a` and `b` are rationals; a claim "within `x` dB to `f`" needs
`a ≥ 10^(−x/20)`, a claim "peaking at most `y` dB" needs `b ≤ 10^(y/20)`; the generator prints
the dB values computed from the rationals, rounded conservatively (`x` up, `y` up).
Not claimed: that the band ends at `f`, any phase, or stability: `MeetsBW2` alone means
nothing for an unstable circuit (an unstable loop can have a perfectly bounded `|H(jω)|`), so
the bandwidth theorem template also states `StableAt2` at the same `v`.

**Further trusted definitions** besides `acS`, `PencilStable`, `StableAt2`, `MeetsBW2`: the
model-generic `StableAt2M`, `MeetsBW2M` and their parts `termStampU`, `elemStampU`, `CapAdmUM`,
`TransferAtCM`. The bridge lemmas to the reference model are proven in `Dev/BWBridge.lean` and
listed in the axiom audit (`AnalogLeanTests/Axioms.lean`): `termStampU_meyerTerm` (the stamp of
Meyer's terminal matrix is the three `stampU`s, as `termStampM_meyerTerm`), `forall₂_transfer2`
(a pair version of `forall₂_transfer`: one choice list for `C` and `c_u`), `capAdmUM_level1t`
and `meetsBW2M_level1t`. `StableAt2` and `MeetsBW2` talk
about the same matrices: the `C`-projection of `CapAdmU` is `CapAdm` (`capAdmU_fst`).
`n = 0` makes every statement about natural frequencies empty; `StableAt2` requires `0 < n`.
-/

namespace Net

open NetCheck Matrix Complex

variable {n r nx : ℕ}

/-- The pencil matrix `M + s·C` over `ℂ` (`acM M C ω = acS M C (ω·j)`, `acM_eq_acS`). -/
noncomputable def acS (M C : Matrix (Fin n) (Fin n) ℝ) (s : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i k => (M i k : ℂ) + s * (C i k : ℂ)

/-- **Pencil stability with margin `σ`**: `C` invertible, and every `s` with
`(M + s·C)·x = 0` for some `x ≠ 0` has `Re s < −σ`. -/
def PencilStable (M C : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) : Prop :=
  C.det ≠ 0 ∧ ∀ (s : ℂ) (x : Fin n → ℂ), x ≠ 0 → acS M C s *ᵥ x = 0 → s.re < -σ

/-- **Closed-loop stability at `(p, v)` with margin `σ`, S2** (module docstring). -/
def StableAt2 (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (σ : ℚ) : Prop :=
  0 < n ∧ 0 ≤ σ ∧ IsDCSolution N p v ∧ (∃ C, CapAdm N p v C) ∧
    ∃ J : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ), HasFDerivAt (residual N p) J v ∧
      ∀ C, CapAdm N p v C → PencilStable (clmMat J) C σ

/-- **Closed-loop bandwidth and peaking, S2** (module docstring). -/
def MeetsBW2 (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (k : Fin nx) (o : Fin n)
    (f : ℝ) (a b : ℚ) : Prop :=
  0 < f ∧ 0 < a ∧ IsDCSolution N p v ∧ (∃ C cu, CapAdmU N p v k C cu) ∧
    ∀ C cu, CapAdmU N p v k C cu →
      ∃ z₀ : ℂ, TransferAtC N p v k o C cu 0 z₀ ∧ z₀ ≠ 0 ∧
        (∀ ω : ℝ, 0 ≤ ω → ω ≤ 2 * Real.pi * f →
          ∃ z, TransferAtC N p v k o C cu ω z ∧ (a : ℝ) * ‖z₀‖ ≤ ‖z‖) ∧
        (∀ ω : ℝ, 0 ≤ ω → ∃ z, TransferAtC N p v k o C cu ω z ∧ ‖z‖ ≤ (b : ℝ) * ‖z₀‖)

/-! ## Under a device model `(Md, Mc)` -/

/-- `StableAt2` under `(Md, Mc)`. -/
def StableAt2M (Md : DevModel) (Mc : CapModel Md) (N : Netlist n r nx) (p : Params nx)
    (v : Fin n → ℝ) (σ : ℚ) : Prop :=
  0 < n ∧ 0 ≤ σ ∧ IsDCSolutionM Md N p v ∧ (∃ C, CapAdmM Md Mc N p v C) ∧
    ∃ J : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ), HasFDerivAt (residualM Md N p) J v ∧
      ∀ C, CapAdmM Md Mc N p v C → PencilStable (clmMat J) C σ

/-- The source-coupling stamp (µF) of a terminal matrix `M` (F) on terminals `ns`: the
derivative of the charge leaving node `i` through `M` with respect to external parameter `k`
(the rails it drives), as `capU` for capacitors. -/
noncomputable def termStampU (N : Netlist n r nx) (k : Fin nx) (ns : Fin 4 → Node n r)
    (M : Matrix (Fin 4) (Fin 4) ℝ) : Fin n → ℝ := fun i =>
  10 ^ 6 * ∑ t, ∑ u, nodeW (ns t) i * M t u * railW N k (ns u)

/-- The source-coupling stamp of element `e` for the choice `M` (0 for other elements). -/
noncomputable def elemStampU (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (k : Fin nx) :
    Elem n r nx → Matrix (Fin 4) (Fin 4) ℝ → Fin n → ℝ
  | .mos _ _ pol d g s b _ _, M => termStampU N k (actNodes N p v pol d g s b) M
  | _, _ => 0

/-- Admissible pairs `(C, c_u)` under `(Md, Mc)` (the same choice in both). -/
def CapAdmUM (Md : DevModel) (Mc : CapModel Md) (N : Netlist n r nx) (p : Params nx)
    (v : Fin n → ℝ) (k : Fin nx) (C : Matrix (Fin n) (Fin n) ℝ) (cu : Fin n → ℝ) : Prop :=
  ∃ Ms : List (Matrix (Fin 4) (Fin 4) ℝ), List.Forall₂ (ElemAdmM Md Mc N p v) N.elems Ms ∧
    C = capM N + ((N.elems.zip Ms).map fun eM => elemStampM N p v eM.1 eM.2).sum ∧
    cu = capU N k + ((N.elems.zip Ms).map fun eM => elemStampU N p v k eM.1 eM.2).sum

/-- `TransferAtC` under the model `Md`. -/
def TransferAtCM (Md : DevModel) (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ)
    (k : Fin nx) (o : Fin n) (C : Matrix (Fin n) (Fin n) ℝ) (cu : Fin n → ℝ) (ω : ℝ) (z : ℂ) :
    Prop :=
  ∃ (J : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (b : Fin n → ℝ) (x : Fin n → ℂ),
    HasFDerivAt (residualM Md N p) J v ∧
    HasDerivAt (fun u => residualM Md N (p.setExt k u) v) b (p.ext k) ∧
    IsUnit (acM (clmMat J) C ω) ∧
    acM (clmMat J) C ω *ᵥ x = (fun i => -((b i : ℂ) + ((ω * cu i : ℝ) : ℂ) * I)) ∧
    z = x o

/-- `MeetsBW2` under `(Md, Mc)`. -/
def MeetsBW2M (Md : DevModel) (Mc : CapModel Md) (N : Netlist n r nx) (p : Params nx)
    (v : Fin n → ℝ) (k : Fin nx) (o : Fin n) (f : ℝ) (a b : ℚ) : Prop :=
  0 < f ∧ 0 < a ∧ IsDCSolutionM Md N p v ∧ (∃ C cu, CapAdmUM Md Mc N p v k C cu) ∧
    ∀ C cu, CapAdmUM Md Mc N p v k C cu →
      ∃ z₀ : ℂ, TransferAtCM Md N p v k o C cu 0 z₀ ∧ z₀ ≠ 0 ∧
        (∀ ω : ℝ, 0 ≤ ω → ω ≤ 2 * Real.pi * f →
          ∃ z, TransferAtCM Md N p v k o C cu ω z ∧ (a : ℝ) * ‖z₀‖ ≤ ‖z‖) ∧
        (∀ ω : ℝ, 0 ≤ ω → ∃ z, TransferAtCM Md N p v k o C cu ω z ∧ ‖z‖ ≤ (b : ℝ) * ‖z₀‖)

/-! ## Pins (proof side) -/

/-- The complexification of a real matrix. -/
noncomputable abbrev toC (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  M.map Complex.ofRealHom

theorem acS_eq (M C : Matrix (Fin n) (Fin n) ℝ) (s : ℂ) : acS M C s = toC M + s • toC C := by
  funext i k
  simp [acS]

/-- `acM` is `acS` on the imaginary axis. -/
theorem acM_eq_acS (M C : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) :
    acM M C ω = acS M C ((ω : ℂ) * I) := by
  funext i k
  simp only [acM, acS]
  push_cast
  ring

theorem det_toC (M : Matrix (Fin n) (Fin n) ℝ) : (toC M).det = (M.det : ℂ) :=
  (RingHom.map_det Complex.ofRealHom M).symm

/-- `PencilStable` through determinants. -/
theorem pencilStable_iff_det (M C : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) :
    PencilStable M C σ ↔ C.det ≠ 0 ∧ ∀ s : ℂ, (acS M C s).det = 0 → s.re < -σ := by
  unfold PencilStable
  refine and_congr Iff.rfl ⟨fun h s hs => ?_, fun h s x hx hax => h s ?_⟩
  · obtain ⟨x, hx, hax⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hs
    exact h s x hx hax
  · exact Matrix.exists_mulVec_eq_zero_iff.1 ⟨x, hx, hax⟩

/-- **Pin (i)**: `PencilStable` is "`C` invertible and every eigenvalue of `−C⁻¹M` has real
part below `−σ`". -/
theorem pencilStable_iff_spectrum (M C : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) :
    PencilStable M C σ ↔
      C.det ≠ 0 ∧ ∀ μ ∈ spectrum ℂ (-((toC C)⁻¹ * toC M)), μ.re < -σ := by
  rw [pencilStable_iff_det]
  refine and_congr_right fun hC => ?_
  have hCc : IsUnit (toC C).det := by
    rw [det_toC]; exact isUnit_iff_ne_zero.2 (by exact_mod_cast hC)
  have key : ∀ μ : ℂ, (acS M C μ).det = 0 ↔ μ ∈ spectrum ℂ (-((toC C)⁻¹ * toC M)) := by
    intro μ
    have hfac : acS M C μ = toC C * (algebraMap ℂ _ μ - -((toC C)⁻¹ * toC M)) := by
      rw [acS_eq, sub_neg_eq_add, mul_add, ← mul_assoc, Matrix.mul_nonsing_inv _ hCc, one_mul,
        Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, mul_one, add_comm]
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, hfac,
      Matrix.det_mul]
    exact ⟨fun h => (mul_eq_zero.1 h).resolve_left hCc.ne_zero,
      fun h => by rw [h, mul_zero]⟩
  exact forall_congr' fun μ => by rw [key]

/-- A common kernel vector of `M` and `C` makes every `s` a natural frequency. -/
theorem natFreq_of_common_kernel (M C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℂ)
    (hJ : toC M *ᵥ x = 0) (hC : toC C *ᵥ x = 0) (s : ℂ) : acS M C s *ᵥ x = 0 := by
  rw [acS_eq, Matrix.add_mulVec, Matrix.smul_mulVec, hJ, hC, smul_zero, add_zero]

theorem not_pencilStable_of_common_kernel (M C : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (x : Fin n → ℂ) (hx : x ≠ 0) (hJ : toC M *ᵥ x = 0) (hC : toC C *ᵥ x = 0) :
    ¬ PencilStable M C σ := fun h => by
  have := h.2 (|σ| : ℝ) x hx (natFreq_of_common_kernel M C x hJ hC _)
  simp only [Complex.ofReal_re] at this
  linarith [neg_abs_le σ]

/-- **Pin (iv)**: a node with no capacitance (a zero row of `C`) is never pencil-stable. -/
theorem not_pencilStable_of_zero_row (M C : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (i : Fin n)
    (h : ∀ k, C i k = 0) : ¬ PencilStable M C σ := fun hs =>
  hs.1 (Matrix.det_eq_zero_of_row_eq_zero i h)

/-- **Pin**: an admissible `C` with `det C = 0` rules the stability statement out. -/
theorem not_stableAt2_of_det_eq_zero {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ}
    {σ : ℚ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : CapAdm N p v C) (h0 : C.det = 0) :
    ¬ StableAt2 N p v σ := by
  rintro ⟨-, -, -, -, J, -, hall⟩
  exact (hall C hC).1 h0

/-- **Pin (iii)**: a node with negative conductance `−g` (`g > 0`) and capacitance `c > 0`
has the natural frequency `g/c > 0`. -/
theorem not_pencilStable_negG (g c σ : ℝ) (hg : 0 < g) (hc : 0 < c) (hσ : 0 ≤ σ) :
    ¬ PencilStable (n := 1) (fun _ _ => -g) (fun _ _ => c) σ := by
  intro h
  have hx : (fun _ : Fin 1 => (1 : ℂ)) ≠ 0 := fun e => by simpa using congrFun e 0
  have := h.2 ((g / c : ℝ) : ℂ) (fun _ => 1) hx (by
    funext i
    simp only [mulVec, dotProduct, acS, Fin.sum_univ_one, mul_one, Pi.zero_apply]
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    push_cast
    field_simp
    ring)
  simp only [Complex.ofReal_re] at this
  have : 0 < g / c := div_pos hg hc
  linarith

/-- **Pin (v)**: the lossless 2 × 2 oscillator `J = [[0, 1], [−1, 0]]`, `C = 1` (poles `±j`) is
not stable, not even with margin `0`. -/
theorem not_pencilStable_osc :
    ¬ PencilStable (n := 2) !![0, 1; -1, 0] 1 0 := by
  intro h
  have hx : (![1, -I] : Fin 2 → ℂ) ≠ 0 := fun e => by simpa using congrFun e 0
  have := h.2 I ![1, -I] hx (by
    funext i; fin_cases i <;>
      simp [mulVec, dotProduct, acS, Fin.sum_univ_two, Matrix.one_apply])
  simp at this

/-- At the reference model `StableAt2M` is `StableAt2`. -/
theorem stableAt2M_level1t (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (σ : ℚ) :
    StableAt2M level1tModel level1tCap N p v σ ↔ StableAt2 N p v σ := by
  simp only [StableAt2M, StableAt2, capAdmM_level1t_eq]
  exact Iff.rfl

theorem transferAtCM_level1t (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (k : Fin nx)
    (o : Fin n) (C : Matrix (Fin n) (Fin n) ℝ) (cu : Fin n → ℝ) (ω : ℝ) (z : ℂ) :
    TransferAtCM level1tModel N p v k o C cu ω z ↔ TransferAtC N p v k o C cu ω z := Iff.rfl

/-- `StableAt2` and `MeetsBW2` talk about the same capacitance matrices. -/
theorem capAdmU_fst (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (k : Fin nx)
    (C : Matrix (Fin n) (Fin n) ℝ) : (∃ cu, CapAdmU N p v k C cu) ↔ CapAdm N p v C := by
  constructor
  · rintro ⟨cu, cs, hF, hC, -⟩
    exact ⟨cs, hF, hC⟩
  · rintro ⟨cs, hF, hC⟩
    exact ⟨_, cs, hF, hC, rfl⟩

/-! ### `cox = 0`: the admissible pairs -/

section coxZero

variable {N : Netlist n r nx} (h0 : N.coxN = 0) (h0' : N.coxP = 0)
include h0 h0'

theorem meyerU_zero (p : Params nx) (v : Fin n → ℝ) (k : Fin nx) (e : Elem n r nx)
    (c : ℝ × ℝ × ℝ) (h : ElemAdm N p v e c) : meyerU N p v k e c = 0 := by
  cases e with
  | mos nm md pol d g s b wl l =>
    have h' := h
    simp only [ElemAdm, meyerX_zero h0 h0'] at h'
    obtain ⟨a1, a2, a3⟩ := meyerAdm_zero h'
    simp [meyerU, a1, a2, a3, stampU_zero]
  | res => rfl
  | isrc => rfl
  | cap => rfl

/-- With `cox = 0` the admissible pairs are `{(capM N, capU N k)}`. -/
theorem capAdmU_cox_zero (p : Params nx) (v : Fin n → ℝ) (k : Fin nx)
    (C : Matrix (Fin n) (Fin n) ℝ) (cu : Fin n → ℝ) :
    CapAdmU N p v k C cu ↔ C = capM N ∧ cu = capU N k := by
  have hM : ∀ cs, List.Forall₂ (ElemAdm N p v) N.elems cs → meyerSum N p v cs = 0 := by
    intro cs hF
    refine List.sum_eq_zero fun M hM => ?_
    obtain ⟨⟨e, c⟩, hec, rfl⟩ := List.mem_map.1 hM
    exact meyerM_zero h0 h0' p v e c (forall₂_mem_zip hF hec)
  have hU : ∀ cs, List.Forall₂ (ElemAdm N p v) N.elems cs →
      ((N.elems.zip cs).map fun ec => meyerU N p v k ec.1 ec.2).sum = 0 := by
    intro cs hF
    refine List.sum_eq_zero fun u hu => ?_
    obtain ⟨⟨e, c⟩, hec, rfl⟩ := List.mem_map.1 hu
    exact meyerU_zero h0 h0' p v k e c (forall₂_mem_zip hF hec)
  constructor
  · rintro ⟨cs, hF, rfl, rfl⟩
    exact ⟨by rw [hM cs hF, add_zero], by rw [hU cs hF, add_zero]⟩
  · rintro ⟨rfl, rfl⟩
    have hF := forall₂_map_const ((0 : ℝ), (0 : ℝ), (0 : ℝ)) N.elems
      fun e _ => elemAdm_zero h0 h0' p v e
    exact ⟨_, hF, by rw [hM _ hF, add_zero], by rw [hU _ hF, add_zero]⟩

end coxZero

end Net

