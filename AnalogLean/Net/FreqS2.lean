import AnalogLean.Net.Freq

/-!
# Small-signal frequency response, stage S2: intrinsic gate capacitance (trusted definitions)

S1 (`AnalogLean/Net/Freq.lean`) uses one capacitance matrix `capM N`: capacitor elements and
constant gate overlaps. S2 adds each MOS device's intrinsic (Meyer) gate capacitance, which
depends on the device's region at the operating point. `Level1T` has no surface potential `φ`
(which the Meyer formulas need in cutoff), and the triode value depends on the bias, so S2 does
not fix one value. It states the specs for EVERY capacitance matrix in an admissible set
(`CapAdm N p v C`), chosen by each device's true region at `(p, v)`:

* `X = cox·W·L` (F), `W·L = wl·l·l` (µm², multiplicity included), `cox` the polarity's
  gate-oxide capacitance per area (`Netlist.coxN` / `coxP`, F/µm², default `0`);
* region (`mosRegion`): the device's sign-normalised bias in the orientation of `chanCur` (the
  terminal at the lower normalised voltage acts as the source; `vsb` from it), overdrive
  `vov = vgs − vt(p, vsb)`: cutoff if `vov ≤ 0`, triode if `vds < vov`, saturation otherwise;
* per device three two-terminal capacitors gate–source `cgs`, gate–drain `cgd`, gate–bulk `cgb`
  (source and drain as acting in that orientation), with `(cgs, cgd, cgb)/X` in the box of its
  region (`MeyerAdm`):
  - saturation: `{2/3} × {0} × {0}` (one point);
  - triode: `[1/2, 2/3] × [0, 1/2] × {0}`;
  - cutoff: `[0, 2/3] × {0} × [0, 1]`;
* `C = capM N + Σ` the stamps of these capacitors, stamped exactly as `capM` stamps a capacitor.

Informal claim, not proven in Lean: the boxes contain ngspice MOS1's (LEVEL=1, `DEVqmeyer`)
Meyer values for every `φ > 0`. It rests on the derivation in spec §13.10 and the ngspice
cross-check. In saturation the set is a single point. For the loop gain, `C` is that of the
original netlist at the operating point `(p, v)`: the broken device's intrinsic `Cgs`, `Cgd`,
`Cgb` load the node its gate is wired to in the original netlist, with its region taken at its
true bias (gate at `v g`), and nothing capacitive touches the test rail.

Specs (`MeetsUGF2`, `MeetsPM2`): the admissible set is non-empty, and the S1 statement holds
for every `C` in it (`LoopGainAtC`: `LoopGainAt` with `C` given). With `cox = 0` for both
polarities the set is `{capM N}` (`capAdm_cox_zero`) and the S2 specs are the S1 specs
(`meetsUGF2_iff`, `meetsPM2_iff`); no S1 definition or theorem changes.

Pins: every admissible `C` is symmetric (`capAdm_symm`) and positive semidefinite for
nonnegative capacitances (`capAdm_psd`); at `ω = 0` the loop gain is the DC loop gain for every
`C` (`loopGainAtC_zero`). Not modelled: junction capacitances, gate–bulk overlap (CGBO), the
bias dependence inside the triode and cutoff boxes (taken as the whole box), charge
conservation (Meyer's model is not charge-conserving; nor is ngspice MOS1's). Relative to
a full device model the effect of the omitted capacitances is unknown in sign; the S2 bounds
are not bounds on silicon. `Cgb`
outside cutoff is zero in MOS1's Meyer model but not in BSIM-class models.
-/

namespace Net

open NetCheck Matrix Complex

variable {n r nx : ℕ}

/-! ## Region of a device at the operating point -/

/-- Region from the (normalised, oriented) overdrive and drain–source voltage. -/
noncomputable def regionOf (vov vds : ℝ) : Region :=
  if vov ≤ 0 then .cutoff else if vds < vov then .triode else .sat

/-- **Region of a MOS** at terminal voltages `vd vg vs vb`: sign-normalised (PMOS: all four
negated), oriented as `chanCur` (if the normalised source is above the normalised drain, the two
swap roles and `vsb` is taken from the labelled drain). -/
noncomputable def mosRegion (P : Level1T.Params) (pol : Pol) (T vd vg vs vb : ℝ) : Region :=
  if sgn pol * vs ≤ sgn pol * vd then
    regionOf (sgn pol * vg - sgn pol * vs - Level1T.vt P T (sgn pol * vs - sgn pol * vb))
      (sgn pol * vd - sgn pol * vs)
  else
    regionOf (sgn pol * vg - sgn pol * vd - Level1T.vt P T (sgn pol * vd - sgn pol * vb))
      (sgn pol * vs - sgn pol * vd)

/-- **Meyer box** of a region: `(cgs, cgd, cgb)` admissible for gate capacitance scale `X`. -/
def MeyerAdm : Region → ℝ → ℝ → ℝ → ℝ → Prop
  | .sat, X, cgs, cgd, cgb => cgs = 2 / 3 * X ∧ cgd = 0 ∧ cgb = 0
  | .triode, X, cgs, cgd, cgb =>
      X / 2 ≤ cgs ∧ cgs ≤ 2 / 3 * X ∧ 0 ≤ cgd ∧ cgd ≤ X / 2 ∧ cgb = 0
  | .cutoff, X, cgs, cgd, cgb =>
      0 ≤ cgs ∧ cgs ≤ 2 / 3 * X ∧ cgd = 0 ∧ 0 ≤ cgb ∧ cgb ≤ X

/-! ## Stamps and the admissible set -/

/-- The matrix stamp (µF) of one capacitor `c` (F) between terminals `a` and `b`, as in `capM`. -/
noncomputable def stampM (a b : Node n r) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i k =>
  10 ^ 6 * c * (nodeW a i - nodeW b i) * (nodeW a k - nodeW b k)

/-- The source-coupling stamp of one capacitor, as in `capU`. -/
noncomputable def stampU (N : Netlist n r nx) (k : Fin nx) (a b : Node n r) (c : ℝ) :
    Fin n → ℝ := fun i =>
  10 ^ 6 * c * (nodeW a i - nodeW b i) * (railW N k a - railW N k b)

/-- Gate capacitance scale `X = cox·W·L` (F) of a device of polarity `pol`, `W/L = wl`, `L = l`. -/
noncomputable def meyerX (N : Netlist n r nx) (pol : Pol) (wl l : ℚ) : ℝ :=
  (N.cox pol : ℝ) * (wl : ℝ) * (l : ℝ) * (l : ℝ)

/-- Intrinsic stamps of element `e` for the choice `c = (cgs, cgd, cgb)`: for a MOS, gate to the
acting source, gate to the acting drain (orientation of `chanCur` at `v`), gate to bulk; `0` for
other elements. -/
noncomputable def meyerM (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) :
    Elem n r nx → ℝ × ℝ × ℝ → Matrix (Fin n) (Fin n) ℝ
  | .mos _ _ pol d g s b _ _, c =>
      if sgn pol * volt N p v s ≤ sgn pol * volt N p v d then
        stampM g s c.1 + stampM g d c.2.1 + stampM g b c.2.2
      else stampM g d c.1 + stampM g s c.2.1 + stampM g b c.2.2
  | _, _ => 0

/-- The source-coupling counterpart of `meyerM`. -/
noncomputable def meyerU (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (k : Fin nx) :
    Elem n r nx → ℝ × ℝ × ℝ → Fin n → ℝ
  | .mos _ _ pol d g s b _ _, c =>
      if sgn pol * volt N p v s ≤ sgn pol * volt N p v d then
        stampU N k g s c.1 + stampU N k g d c.2.1 + stampU N k g b c.2.2
      else stampU N k g d c.1 + stampU N k g s c.2.1 + stampU N k g b c.2.2
  | _, _ => 0

/-- Choice `c` admissible for element `e` at `(p, v)`: a MOS's `c` lies in the Meyer box of its
true region (scale `meyerX`); other elements take `(0, 0, 0)`. -/
def ElemAdm (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) :
    Elem n r nx → ℝ × ℝ × ℝ → Prop
  | .mos _ _ pol d g s b wl l, c =>
      MeyerAdm (mosRegion (devParams N p pol wl l) pol p.T (volt N p v d) (volt N p v g)
        (volt N p v s) (volt N p v b)) (meyerX N pol wl l) c.1 c.2.1 c.2.2
  | _, c => c = (0, 0, 0)

/-- Sum of the intrinsic stamps for one choice per element (in element order). -/
noncomputable def meyerSum (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ)
    (cs : List (ℝ × ℝ × ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  ((N.elems.zip cs).map fun ec => meyerM N p v ec.1 ec.2).sum

/-- **Admissible capacitance matrices** at `(p, v)`: `capM N` (capacitor elements and overlaps)
plus the intrinsic stamps of an admissible choice for every element. -/
def CapAdm (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ cs : List (ℝ × ℝ × ℝ), List.Forall₂ (ElemAdm N p v) N.elems cs ∧
    C = capM N + meyerSum N p v cs

/-- Admissible pairs `(C, c_u)` for a transfer function from external parameter `k` (the same
choice in both). -/
def CapAdmU (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (k : Fin nx)
    (C : Matrix (Fin n) (Fin n) ℝ) (cu : Fin n → ℝ) : Prop :=
  ∃ cs : List (ℝ × ℝ × ℝ), List.Forall₂ (ElemAdm N p v) N.elems cs ∧
    C = capM N + meyerSum N p v cs ∧
    cu = capU N k + ((N.elems.zip cs).map fun ec => meyerU N p v k ec.1 ec.2).sum

/-! ## The S1 functions with a given capacitance -/

/-- `LoopGainAt` with the capacitance matrix `C` given (S1: `C = capM N`). -/
def LoopGainAtC (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (dev : String)
    (C : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) (T : ℂ) : Prop :=
  ∃ g, N.brkGate dev = some g ∧
    ∃ (J' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (b : Fin n → ℝ) (x : Fin n → ℂ),
      HasFDerivAt (residualBrk N p dev (v g)) J' v ∧
      HasDerivAt (fun vt => residualBrk N p dev vt v) b (v g) ∧
      IsUnit (acM (clmMat J') C ω) ∧
      acM (clmMat J') C ω *ᵥ x = (fun i => -(b i : ℂ)) ∧ T = -x g

/-- `TransferAt` with `(C, c_u)` given (S1: `capM N`, `capU N k`). -/
def TransferAtC (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (k : Fin nx) (o : Fin n)
    (C : Matrix (Fin n) (Fin n) ℝ) (cu : Fin n → ℝ) (ω : ℝ) (z : ℂ) : Prop :=
  ∃ (J : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (b : Fin n → ℝ) (x : Fin n → ℂ),
    HasFDerivAt (residual N p) J v ∧
    HasDerivAt (fun u => residual N (p.setExt k u) v) b (p.ext k) ∧
    IsUnit (acM (clmMat J) C ω) ∧
    acM (clmMat J) C ω *ᵥ x = (fun i => -((b i : ℂ) + ((ω * cu i : ℝ) : ℂ) * I)) ∧
    z = x o

theorem loopGainAtC_capM (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (dev : String)
    (ω : ℝ) (T : ℂ) : LoopGainAtC N p v dev (capM N) ω T ↔ LoopGainAt N p v dev ω T :=
  Iff.rfl

theorem transferAtC_capM (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (k : Fin nx)
    (o : Fin n) (ω : ℝ) (z : ℂ) :
    TransferAtC N p v k o (capM N) (capU N k) ω z ↔ TransferAt N p v k o ω z :=
  Iff.rfl

/-! ## S2 specs -/

/-- **Unity-gain frequency spec, S2**: `f > 0`, the admissible capacitance set at `(p, v)` is
non-empty, and for EVERY admissible `C` and every `ω ∈ [0, 2π·f]` the loop gain broken at `dev`
exists and has modulus at least `1`. Whatever Meyer value inside the region's box the device
has, the loop's first unity crossing is at or above `f`. Same limits as `MeetsUGF` otherwise. -/
def MeetsUGF2 (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (dev : String) (f : ℝ) :
    Prop :=
  0 < f ∧ (∃ C, CapAdm N p v C) ∧
    ∀ C, CapAdm N p v C → ∀ ω : ℝ, 0 ≤ ω → ω ≤ 2 * Real.pi * f →
      ∃ T, LoopGainAtC N p v dev C ω T ∧ 1 ≤ ‖T‖

/-- **Phase-margin spec, S2**: `0 < t`, the admissible set is non-empty and `MeetsPM`'s
condition holds for every admissible `C`. -/
def MeetsPM2 (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (dev : String) (t : ℚ) :
    Prop :=
  0 < t ∧ (∃ C, CapAdm N p v C) ∧
    ∀ C, CapAdm N p v C → ∀ ω : ℝ, 0 ≤ ω → ∃ T, LoopGainAtC N p v dev C ω T ∧
      (1 ≤ ‖T‖ → Real.arctan (t : ℝ) ≤ |Complex.arg (-T)|)

/-! ## Pins -/

theorem stampM_symm (a b : Node n r) (c : ℝ) (i k : Fin n) :
    stampM a b c i k = stampM a b c k i := by
  unfold stampM
  ring

theorem stampM_zero (a b : Node n r) : stampM a b (0 : ℝ) = 0 := by
  funext i k
  simp [stampM]

theorem stampU_zero (N : Netlist n r nx) (k : Fin nx) (a b : Node n r) :
    stampU N k a b (0 : ℝ) = 0 := by
  funext i
  simp [stampU]

theorem meyerM_symm (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (e : Elem n r nx)
    (c : ℝ × ℝ × ℝ) (i k : Fin n) : meyerM N p v e c i k = meyerM N p v e c k i := by
  cases e with
  | mos nm md pol d g s b wl l =>
    simp only [meyerM]
    split_ifs <;> simp only [Matrix.add_apply, stampM] <;> ring
  | res => rfl
  | isrc => rfl
  | cap => rfl

theorem listSum_symm (L : List (Matrix (Fin n) (Fin n) ℝ))
    (h : ∀ M ∈ L, ∀ i k, M i k = M k i) (i k : Fin n) : L.sum i k = L.sum k i := by
  induction L with
  | nil => simp
  | cons M L ih =>
    simp only [List.sum_cons, Matrix.add_apply]
    rw [h M (by simp) i k, ih (fun M' hM' => h M' (by simp [hM']))]

/-- **Pin: every admissible capacitance matrix is symmetric.** -/
theorem capAdm_symm {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : CapAdm N p v C) (i k : Fin n) : C i k = C k i := by
  obtain ⟨cs, -, rfl⟩ := hC
  have hL : ∀ M ∈ (N.elems.zip cs).map (fun ec => meyerM N p v ec.1 ec.2),
      ∀ i k, M i k = M k i := by
    intro M hM i k
    obtain ⟨ec, -, rfl⟩ := List.mem_map.1 hM
    exact meyerM_symm N p v ec.1 ec.2 i k
  simp only [Matrix.add_apply, meyerSum]
  rw [capM_symm N i k, listSum_symm _ hL i k]

theorem dotProduct_stampM (a b : Node n r) (c : ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (stampM a b c *ᵥ x) = 10 ^ 6 * c * (∑ i, (nodeW a i - nodeW b i) * x i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, stampM]
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem dotProduct_listSum (L : List (Matrix (Fin n) (Fin n) ℝ)) (x : Fin n → ℝ) :
    x ⬝ᵥ (L.sum *ᵥ x) = (L.map fun M => x ⬝ᵥ (M *ᵥ x)).sum := by
  induction L with
  | nil => simp
  | cons M L ih => simp only [List.sum_cons, List.map_cons, Matrix.add_mulVec, dotProduct_add, ih]

theorem stampM_psd (a b : Node n r) {c : ℝ} (hc : 0 ≤ c) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (stampM a b c *ᵥ x) := by
  rw [dotProduct_stampM]
  exact mul_nonneg (mul_nonneg (by norm_num) hc) (sq_nonneg _)

theorem meyerAdm_nonneg {ρ : Region} {X a b c : ℝ} (hX : 0 ≤ X) (h : MeyerAdm ρ X a b c) :
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c := by
  cases ρ with
  | cutoff =>
    obtain ⟨h1, -, h3, h4, -⟩ := h
    exact ⟨h1, le_of_eq h3.symm, h4⟩
  | triode =>
    obtain ⟨h1, -, h3, -, h5⟩ := h
    exact ⟨by linarith, h3, le_of_eq h5.symm⟩
  | sat =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨by rw [h1]; linarith, le_of_eq h2.symm, le_of_eq h3.symm⟩

theorem meyerAdm_zero {ρ : Region} {a b c : ℝ} (h : MeyerAdm ρ 0 a b c) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  cases ρ with
  | cutoff =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨by linarith, h3, by linarith⟩
  | triode =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨by linarith, by linarith, h5⟩
  | sat =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨by rw [h1]; ring, h2, h3⟩

theorem meyerAdm_zero_self (ρ : Region) : MeyerAdm ρ 0 0 0 0 := by
  cases ρ <;> simp [MeyerAdm]

/-- The device scale is nonnegative (`cox ≥ 0`, `wl ≥ 0`: checked by the structure stage). -/
def XNonneg (N : Netlist n r nx) : Elem n r nx → Prop
  | .mos _ _ pol _ _ _ _ wl l => 0 ≤ meyerX N pol wl l
  | _ => True

theorem forall₂_mem_zip {α β : Type*} {R : α → β → Prop} :
    ∀ {l : List α} {cs : List β}, List.Forall₂ R l cs → ∀ {a b}, (a, b) ∈ l.zip cs → R a b
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hr hrest, a, b, h => by
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact hr
      · exact forall₂_mem_zip hrest h

theorem forall₂_map_const {α β : Type*} {R : α → β → Prop} (c : β) :
    ∀ (l : List α), (∀ a ∈ l, R a c) → List.Forall₂ R l (l.map fun _ => c)
  | [], _ => List.Forall₂.nil
  | a :: l, h => List.Forall₂.cons (h a (by simp))
      (forall₂_map_const c l fun a' ha' => h a' (by simp [ha']))

theorem forall₂_exists {α β : Type*} {R : α → β → Prop} :
    ∀ (l : List α), (∀ a ∈ l, ∃ b, R a b) → ∃ cs, List.Forall₂ R l cs
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | a :: l, h => by
      obtain ⟨b, hb⟩ := h a (by simp)
      obtain ⟨cs, hcs⟩ := forall₂_exists l fun a' ha' => h a' (by simp [ha'])
      exact ⟨b :: cs, List.Forall₂.cons hb hcs⟩

theorem meyerM_psd (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (e : Elem n r nx)
    (c : ℝ × ℝ × ℝ) (hX : XNonneg N e) (h : ElemAdm N p v e c) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (meyerM N p v e c *ᵥ x) := by
  cases e with
  | mos nm md pol d g s b wl l =>
    obtain ⟨h1, h2, h3⟩ := meyerAdm_nonneg hX h
    simp only [meyerM]
    split_ifs <;>
      simp only [Matrix.add_mulVec, dotProduct_add] <;>
      exact add_nonneg (add_nonneg (stampM_psd _ _ h1 x) (stampM_psd _ _ h2 x))
        (stampM_psd _ _ h3 x)
  | res => simp [meyerM]
  | isrc => simp [meyerM]
  | cap => simp [meyerM]

/-- **Pin: every admissible capacitance matrix is positive semidefinite** when the capacitor
elements and overlaps are nonnegative and every device scale `X` is. -/
theorem capAdm_psd {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : CapAdm N p v C) (h1 : ∀ c ∈ capList N, 0 ≤ c.2.2)
    (hX : ∀ e ∈ N.elems, XNonneg N e) (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ (C *ᵥ x) := by
  unfold CapAdm at hC
  obtain ⟨cs, hF, hCe⟩ := hC
  subst hCe
  rw [Matrix.add_mulVec, dotProduct_add]
  refine add_nonneg (capM_psd N h1 x) ?_
  rw [meyerSum, dotProduct_listSum]
  refine List.sum_nonneg fun y hy => ?_
  obtain ⟨M, hM, rfl⟩ := List.mem_map.1 hy
  obtain ⟨⟨e, c⟩, hec, rfl⟩ := List.mem_map.1 hM
  exact meyerM_psd N p v e c (hX e (List.of_mem_zip hec).1) (forall₂_mem_zip hF hec) x

/-! ## `cox = 0`: the S1 statements -/

section coxZero

variable {N : Netlist n r nx} (h0 : N.coxN = 0) (h0' : N.coxP = 0)
include h0 h0'

theorem meyerX_zero (pol : Pol) (wl l : ℚ) : meyerX N pol wl l = 0 := by
  cases pol <;> simp [meyerX, Netlist.cox, h0, h0']

theorem meyerM_zero (p : Params nx) (v : Fin n → ℝ) (e : Elem n r nx) (c : ℝ × ℝ × ℝ)
    (h : ElemAdm N p v e c) : meyerM N p v e c = 0 := by
  cases e with
  | mos nm md pol d g s b wl l =>
    have h' := h
    simp only [ElemAdm, meyerX_zero h0 h0'] at h'
    obtain ⟨a1, a2, a3⟩ := meyerAdm_zero h'
    simp [meyerM, a1, a2, a3, stampM_zero]
  | res => rfl
  | isrc => rfl
  | cap => rfl

theorem elemAdm_zero (p : Params nx) (v : Fin n → ℝ) (e : Elem n r nx) :
    ElemAdm N p v e (0, 0, 0) := by
  cases e with
  | mos nm md pol d g s b wl l =>
    simp only [ElemAdm, meyerX_zero h0 h0']
    exact meyerAdm_zero_self _
  | res => rfl
  | isrc => rfl
  | cap => rfl

/-- **With `cox = 0` the admissible set is `{capM N}`.** -/
theorem capAdm_cox_zero (p : Params nx) (v : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    CapAdm N p v C ↔ C = capM N := by
  have hsum : ∀ cs, List.Forall₂ (ElemAdm N p v) N.elems cs → meyerSum N p v cs = 0 := by
    intro cs hF
    refine List.sum_eq_zero fun M hM => ?_
    obtain ⟨⟨e, c⟩, hec, rfl⟩ := List.mem_map.1 hM
    exact meyerM_zero h0 h0' p v e c (forall₂_mem_zip hF hec)
  constructor
  · rintro ⟨cs, hF, rfl⟩
    rw [hsum cs hF, add_zero]
  · rintro rfl
    have hF := forall₂_map_const ((0 : ℝ), (0 : ℝ), (0 : ℝ)) N.elems
      fun e _ => elemAdm_zero h0 h0' p v e
    exact ⟨_, hF, by rw [hsum _ hF, add_zero]⟩

theorem meetsUGF2_iff (p : Params nx) (v : Fin n → ℝ) (dev : String) (f : ℝ) :
    MeetsUGF2 N p v dev f ↔ MeetsUGF N p v dev f := by
  simp only [MeetsUGF2, MeetsUGF, capAdm_cox_zero h0 h0', forall_eq, exists_eq, true_and,
    loopGainAtC_capM]

theorem meetsPM2_iff (p : Params nx) (v : Fin n → ℝ) (dev : String) (t : ℚ) :
    MeetsPM2 N p v dev t ↔ MeetsPM N p v dev t := by
  simp only [MeetsPM2, MeetsPM, capAdm_cox_zero h0 h0', forall_eq, exists_eq, true_and,
    loopGainAtC_capM]

end coxZero

/-- **Pin: the admissible set is non-empty** when every device scale is nonnegative. -/
theorem capAdm_nonempty (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ)
    (hX : ∀ e ∈ N.elems, XNonneg N e) : ∃ C, CapAdm N p v C := by
  have pick : ∀ e ∈ N.elems, ∃ c, ElemAdm N p v e c := by
    intro e he
    cases e with
    | mos nm md pol d g s b wl l =>
      have hx : 0 ≤ meyerX N pol wl l := hX _ he
      simp only [ElemAdm]
      generalize mosRegion (devParams N p pol wl l) pol p.T (volt N p v d) (volt N p v g)
        (volt N p v s) (volt N p v b) = ρ
      cases ρ with
      | cutoff =>
        refine ⟨(0, 0, 0), ?_⟩
        rw [MeyerAdm]
        exact ⟨le_rfl, by linarith, rfl, le_rfl, hx⟩
      | triode =>
        refine ⟨(meyerX N pol wl l / 2, 0, 0), ?_⟩
        rw [MeyerAdm]
        exact ⟨le_rfl, by linarith, le_rfl, by linarith, rfl⟩
      | sat =>
        refine ⟨(2 / 3 * meyerX N pol wl l, 0, 0), ?_⟩
        rw [MeyerAdm]
        exact ⟨rfl, rfl, rfl⟩
    | res => exact ⟨(0, 0, 0), rfl⟩
    | isrc => exact ⟨(0, 0, 0), rfl⟩
    | cap => exact ⟨(0, 0, 0), rfl⟩
  obtain ⟨cs, hcs⟩ := forall₂_exists N.elems pick
  exact ⟨_, cs, hcs, rfl⟩

/-- **Pin: at `ω = 0` the loop gain is the DC loop gain, for every `C`.** -/
theorem loopGainAtC_zero (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (dev : String)
    (C : Matrix (Fin n) (Fin n) ℝ) (T : ℂ) :
    LoopGainAtC N p v dev C 0 T ↔ ∃ t : ℝ, LoopGain N p v dev t ∧ T = t := by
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


/-- **Pin: the loop gain is unique.** `LoopGainAtC … C ω T` determines `T` (the gate node, the
derivatives and the solution of the invertible system are unique), so `∃ T, LoopGainAtC … ∧ P T`
in the specs speaks of the loop gain. -/
theorem loopGainAtC_unique {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ} {dev : String}
    {C : Matrix (Fin n) (Fin n) ℝ} {ω : ℝ} {T T' : ℂ} (h : LoopGainAtC N p v dev C ω T)
    (h' : LoopGainAtC N p v dev C ω T') : T = T' := by
  obtain ⟨g, hg, J, b, x, hJ, hb, hU, hx, rfl⟩ := h
  obtain ⟨g', hg', J', b', x', hJ', hb', -, hx', rfl⟩ := h'
  rw [hg, Option.some.injEq] at hg'
  subst hg'
  have hJJ : J = J' := hJ.unique hJ'
  have hbb : b = b' := hb.unique hb'
  subst hJJ hbb
  have := Matrix.mulVec_injective_iff_isUnit.mpr hU (hx.trans hx'.symm)
  rw [this]

/-- `LoopGainAt` is unique (`loopGainAtC_unique` at `C = capM N`). -/
theorem loopGainAt_unique {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ} {dev : String}
    {ω : ℝ} {T T' : ℂ} (h : LoopGainAt N p v dev ω T) (h' : LoopGainAt N p v dev ω T') :
    T = T' :=
  loopGainAtC_unique (C := capM N) h h'

end Net
