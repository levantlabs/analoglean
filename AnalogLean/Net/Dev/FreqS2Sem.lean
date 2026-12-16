import AnalogLean.Net.Dev.FreqSem
import AnalogLean.Net.FreqXover

/-!
# Frequency response over a device model, stages S2 and S3 (trusted definition)

The S2 statements (`AnalogLean/Net/FreqS2.lean`) and the crossover statements
(`AnalogLean/Net/FreqXover.lean`) with the device model swappable: the DC current law from the
model `Md` (`residualBrkM`, as `LoopGainAtM`), the intrinsic device capacitances from a
capacitance model `Mc : CapModel Md`.

**Per device, a 4 × 4 terminal capacitance matrix.** Terminals are numbered `0 = d`, `1 = g`,
`2 = s`, `3 = b` in the ACTING orientation (`actNodes`: the terminal at the lower sign-normalised
voltage acts as the source, as `chanCur` and `meyerM` take it). Entry `M t u = ∂Q_t/∂V_u` in
farad (F), `Q_t` the charge flowing INTO the device at terminal `t`, `V_u` terminal `u`'s
voltage. So a two-terminal capacitor `c` between terminals `a` and `b` is `+c` at `(a, a)` and
`(b, b)` and `−c` at `(a, b)` and `(b, a)` (`capPat`). The semantics stamps `M` into the node
matrix as `termStampM`: entry `(i, k)` is `10⁶ · Σ_{t,u} w_t(i) · M t u · w_u(k)` with `w_t(i)`
= `nodeW` (1 if terminal `t` sits on free node `i`, 0 for rails and other nodes); the factor
`10⁶` converts F to µF, the unit of `capM` and of every capacitance in the slice systems (as
`stampM` does for one capacitor). Nothing requires symmetry (a charge-based model's
transcapacitance matrix is in general not symmetric) or zero row/column sums. Meyer's matrices are
symmetric with zero row/column sums; Meyer's non-conservation of charge is a large-signal
property (its capacitances do not integrate to a charge function), not visible in `M`.

**PMOS: `M` is the physical matrix, with no sign flip.** The bias handed to the model is
sign-normalised (`orientedBias`), but `M` is not: for a PMOS with charges
`Q_p(V) = −Q_n(−V)` the derivative is `J_p(V) = J_n(−V)`, so the physical matrix of a PMOS
equals the normalised device's matrix at the normalised bias, and the semantics stamps it as is.
A model author must not negate `M` for a PMOS. `adm` does not receive the polarity: a model can
tell NMOS from PMOS only through the record `P` or its data `cvals`.

**A set, not a function.** `Mc.adm P T b g M` says `M` is ADMISSIBLE for a device with record
`P` at temperature `T` (K), at bias `b` (the sign-normalised `(vgs, vds, vsb)` in the acting
orientation, V; `vdb = vds + vsb`), with geometry and capacitance data `g`. The specs hold for
EVERY admissible choice at every device. A model that does not determine one value (Level1T has
no surface potential and its triode and cutoff values depend on the bias) gives a set; a model
that determines one gives a singleton. **The theorem is only as conservative as the set:** a
smaller set is a weaker, more optimistic theorem (the set `{0}` gives back stage S1). An empty
set cannot make a statement vacuous (every `Meets…M` carries `∃ C, CapAdmM …`, false then). A
reader of a capacitance model must check: (1) at every acting bias its set contains the device's
true terminal matrix, physical (no PMOS sign flip); (2) its region logic matches the current
model's (the same overdrive, regions and `vdsat`); (3) what it does with each data position it
reads (below).

**Data of a fixed shape (structural).** `g.wl`, `g.l` are the device's `W/L` and `L` (µm;
multiplicity in `W`); `g.cvals : Fin Mc.ncv → ℝ` the polarity's capacitance constants from the
netlist (`capVals`; today exactly `[cox]`, the gate-oxide capacitance per area in F/µm²);
`g.dvals : Fin Mc.ndv → ℝ` per-device capacitance data (today exactly `[]`). The types bound
what a model can read: it has no position at or beyond `ncv`/`ndv`, so no silent `0`. The
semantics converts the lists (`capGeoOf`) and has NO admissible matrix when their lengths are
not `ncv`/`ndv` (`ElemAdmM` false at every MOS, so for a netlist with at least one MOS
`CapAdmM` is empty and every statement over the model false; `ContractC.shape` pins `ncv = 1`,
`ndv = 0`, which the proofs use to discharge non-emptiness and in the box step).
The lists are fixed by this file (`capVals N pol` and `[]`), not by any certificate or netlist
field the checker reads; the day `cvals` or `dvals` come from the netlist (junction data,
per-device values), a checker-side shape conjunct on that data (as `DioCheck.valsOk`) is needed
for the soundness proof (the box step and non-emptiness read the shape), and the contract's
`shape` changes with it.

* `level1tCap`: Level1T's Meyer boxes by region (`MeyerAdm` of `regionOf`, the region of
  `mosRegion`), as the matrix `meyerTerm (cgs, cgd, cgb)` of three two-terminal capacitors
  gate–source, gate–drain, gate–bulk; `X = cvals 0·wl·l·l` (= `meyerX`). `ncv = 1`, `ndv = 0`.
* `ElemAdmM`, `CapAdmM`: `ElemAdm`, `CapAdm` with the model's set; `capAdmM_level1t`: equal to
  `CapAdm` at `level1tModel`, `level1tCap` (a proof, not `Iff.rfl`).
* `LoopGainAtCM`: `LoopGainAtC` with `residualBrkM Md` (`Iff.rfl` at `level1tModel`).
* `MeetsUGF2M`, `MeetsPM2M`, `MeetsXover2M`, `MeetsPMDeg2M`: the four specs over `(Md, Mc)`;
  at `(level1tModel, level1tCap)` each is equivalent to the original (`…_level1t`).

Junction capacitances are an extension of the same set (more matrices, data in `cvals`/`dvals`
once the netlist carries it), not a new structure. Diode elements have no capacitance here.
The original definitions and every theorem stated with them are unchanged.
-/

namespace Net

open NetCheck Matrix Complex

variable {n r nx : ℕ}

/-- Geometry and capacitance data of a device, `ncv` capacitance constants and `ndv` per-device
values (see the module docstring for units and shape). -/
structure CapGeo (ncv ndv : ℕ) where
  wl : ℚ
  l : ℚ
  cvals : Fin ncv → ℝ
  dvals : Fin ndv → ℝ

/-- **Intrinsic capacitances of a device model** (trusted definition). `adm P T b g M`: the 4 × 4
terminal matrix `M` (F; `M t u = ∂Q_t/∂V_u`, `Q_t` the charge into terminal `t`; terminals
`d, g, s, b` in the acting orientation; physical, no PMOS sign flip) is admissible for a device
with record `P` at temperature `T`, sign-normalised acting bias `b` and data `g` with exactly
`ncv` capacitance constants and `ndv` per-device values. The set is the claim: a smaller set is
a weaker theorem (`{0}` gives S1); the reader's checklist is in the module docstring. -/
structure CapModel (Md : DevModel) where
  ncv : ℕ
  ndv : ℕ
  adm : Md.P → ℝ → Env.Bias → CapGeo ncv ndv → Matrix (Fin 4) (Fin 4) ℝ → Prop

/-- The device data in the model's shape; `none` when the lists do not have `ncv` and `ndv`
entries. -/
def capGeoOf (ncv ndv : ℕ) (wl l : ℚ) (cv dv : List ℝ) : Option (CapGeo ncv ndv) :=
  if h : cv.length = ncv ∧ dv.length = ndv then
    some ⟨wl, l, fun i => cv.get (i.cast h.1.symm), fun i => dv.get (i.cast h.2.symm)⟩
  else none

/-- The pattern of a two-terminal capacitor of 1 F between terminals `a` and `b`. -/
def capPat (a b : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ := fun t u =>
  ((if t = a then 1 else 0) - (if t = b then 1 else 0)) *
    ((if u = a then 1 else 0) - (if u = b then 1 else 0))

/-- Meyer's three capacitors `(cgs, cgd, cgb)` as a terminal matrix. -/
noncomputable def meyerTerm (c : ℝ × ℝ × ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  c.1 • capPat 1 2 + c.2.1 • capPat 1 0 + c.2.2 • capPat 1 3

/-- Level1T's Meyer boxes: the region of the acting bias (`regionOf` of the overdrive
`vgs − vt(P, T, vsb)` and `vds`) selects `MeyerAdm`'s box, scale `X = cox·wl·l·l` with
`cox = cvals 0` (F/µm²). -/
noncomputable def level1tCap : CapModel level1tModel where
  ncv := 1
  ndv := 0
  adm P T b g M := ∃ c : ℝ × ℝ × ℝ,
    MeyerAdm (regionOf (b.vgs - Level1T.vt P T b.vsb) b.vds)
      (g.cvals 0 * (g.wl : ℝ) * (g.l : ℝ) * (g.l : ℝ)) c.1 c.2.1 c.2.2 ∧
    M = meyerTerm c

/-- The capacitance constants of a polarity read from the netlist: `[cox]` (F/µm²). -/
noncomputable def capVals (N : Netlist n r nx) (pol : Pol) : List ℝ := [(N.cox pol : ℝ)]

/-- The device's terminals `d, g, s, b` in the acting orientation. -/
noncomputable def actNodes (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (pol : Pol)
    (d g s b : Node n r) : Fin 4 → Node n r :=
  if sgn pol * volt N p v s ≤ sgn pol * volt N p v d then ![d, g, s, b] else ![s, g, d, b]

/-- The acting bias (sign-normalised `(vgs, vds, vsb)` in the acting orientation). -/
noncomputable def actBias (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (pol : Pol)
    (d g s b : Node n r) : Env.Bias :=
  if sgn pol * volt N p v s ≤ sgn pol * volt N p v d then
    orientedBias pol (volt N p v d) (volt N p v g) (volt N p v s) (volt N p v b)
  else orientedBias pol (volt N p v s) (volt N p v g) (volt N p v d) (volt N p v b)

/-- The node-matrix stamp (µF) of a terminal matrix `M` (F) on terminals `ns`. -/
noncomputable def termStampM (ns : Fin 4 → Node n r) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i k =>
  10 ^ 6 * ∑ t, ∑ u, nodeW (ns t) i * M t u * nodeW (ns u) k

/-- The stamp of element `e` for the choice `M` (0 for other elements). -/
noncomputable def elemStampM (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) :
    Elem n r nx → Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin n) (Fin n) ℝ
  | .mos _ _ pol d g s b _ _, M => termStampM (actNodes N p v pol d g s b) M
  | _, _ => 0

/-- Choice `M` admissible for element `e` at `(p, v)` under `(Md, Mc)`: a MOS's `M` lies in the
model's set at its acting bias, on its data in the model's shape (none if the data has another
shape); other elements take `0`. -/
def ElemAdmM (Md : DevModel) (Mc : CapModel Md) (N : Netlist n r nx) (p : Params nx)
    (v : Fin n → ℝ) : Elem n r nx → Matrix (Fin 4) (Fin 4) ℝ → Prop
  | .mos _ _ pol d g s b wl l, M =>
      ∃ cg, capGeoOf Mc.ncv Mc.ndv wl l (capVals N pol) [] = some cg ∧
        Mc.adm (devP Md N p pol wl l) p.T (actBias N p v pol d g s b) cg M
  | _, M => M = 0

/-- **Admissible capacitance matrices** under `(Md, Mc)`: `capM N` (capacitor elements and
overlaps) plus the stamps of an admissible choice for every element. -/
def CapAdmM (Md : DevModel) (Mc : CapModel Md) (N : Netlist n r nx) (p : Params nx)
    (v : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ Ms : List (Matrix (Fin 4) (Fin 4) ℝ), List.Forall₂ (ElemAdmM Md Mc N p v) N.elems Ms ∧
    C = capM N + ((N.elems.zip Ms).map fun eM => elemStampM N p v eM.1 eM.2).sum

/-- `LoopGainAtC` under the model `Md`. -/
def LoopGainAtCM (Md : DevModel) (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ)
    (dev : String) (C : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) (T : ℂ) : Prop :=
  ∃ g, N.brkGate dev = some g ∧
    ∃ (J' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (b : Fin n → ℝ) (x : Fin n → ℂ),
      HasFDerivAt (residualBrkM Md N p dev (v g)) J' v ∧
      HasDerivAt (fun vt => residualBrkM Md N p dev vt v) b (v g) ∧
      IsUnit (acM (clmMat J') C ω) ∧
      acM (clmMat J') C ω *ᵥ x = (fun i => -(b i : ℂ)) ∧ T = -x g

/-- `MeetsUGF2` under `(Md, Mc)`. -/
def MeetsUGF2M (Md : DevModel) (Mc : CapModel Md) (N : Netlist n r nx) (p : Params nx)
    (v : Fin n → ℝ) (dev : String) (f : ℝ) : Prop :=
  0 < f ∧ (∃ C, CapAdmM Md Mc N p v C) ∧
    ∀ C, CapAdmM Md Mc N p v C → ∀ ω : ℝ, 0 ≤ ω → ω ≤ 2 * Real.pi * f →
      ∃ T, LoopGainAtCM Md N p v dev C ω T ∧ 1 ≤ ‖T‖

/-- `MeetsPM2` under `(Md, Mc)`. -/
def MeetsPM2M (Md : DevModel) (Mc : CapModel Md) (N : Netlist n r nx) (p : Params nx)
    (v : Fin n → ℝ) (dev : String) (t : ℚ) : Prop :=
  0 < t ∧ (∃ C, CapAdmM Md Mc N p v C) ∧
    ∀ C, CapAdmM Md Mc N p v C → ∀ ω : ℝ, 0 ≤ ω → ∃ T, LoopGainAtCM Md N p v dev C ω T ∧
      (1 ≤ ‖T‖ → Real.arctan (t : ℝ) ≤ |Complex.arg (-T)|)

/-- `MeetsXover2` under `(Md, Mc)`. -/
def MeetsXover2M (Md : DevModel) (Mc : CapModel Md) (N : Netlist n r nx) (p : Params nx)
    (v : Fin n → ℝ) (dev : String) (flo fhi : ℝ) : Prop :=
  0 < flo ∧ flo ≤ fhi ∧ (∃ C, CapAdmM Md Mc N p v C) ∧
    ∀ C, CapAdmM Md Mc N p v C →
      (∀ ω : ℝ, 2 * Real.pi * fhi ≤ ω → ∃ T, LoopGainAtCM Md N p v dev C ω T ∧ ‖T‖ < 1) ∧
      ∃ ω : ℝ, 2 * Real.pi * flo ≤ ω ∧ ω ≤ 2 * Real.pi * fhi ∧
        ∃ T, LoopGainAtCM Md N p v dev C ω T ∧ ‖T‖ = 1

/-- `MeetsPMDeg2` under `(Md, Mc)`. -/
def MeetsPMDeg2M (Md : DevModel) (Mc : CapModel Md) (N : Netlist n r nx) (p : Params nx)
    (v : Fin n → ℝ) (dev : String) (θ : ℚ) : Prop :=
  0 < θ ∧ (∃ C, CapAdmM Md Mc N p v C) ∧
    ∀ C, CapAdmM Md Mc N p v C → ∀ ω : ℝ, 0 ≤ ω → ∃ T, LoopGainAtCM Md N p v dev C ω T ∧
      (1 ≤ ‖T‖ → (θ : ℝ) * Real.pi / 180 ≤ |Complex.arg (-T)|)

/-! ## At the reference model (proof side) -/

theorem loopGainAtCM_level1t (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (dev : String)
    (C : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) (T : ℂ) :
    LoopGainAtCM level1tModel N p v dev C ω T ↔ LoopGainAtC N p v dev C ω T := Iff.rfl

/-- The stamp of Meyer's terminal matrix is the three two-terminal stamps. -/
theorem termStampM_meyerTerm (dn gn sn bn : Node n r) (c : ℝ × ℝ × ℝ) :
    termStampM ![dn, gn, sn, bn] (meyerTerm c) =
      stampM gn sn c.1 + stampM gn dn c.2.1 + stampM gn bn c.2.2 := by
  funext i k
  simp only [termStampM, meyerTerm, capPat, Fin.sum_univ_four, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, stampM]
  simp
  ring

/-- A MOS's stamp of Meyer's matrix is `meyerM`'s (both in the acting orientation). -/
theorem elemStampM_meyer_mos (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ)
    (nm : String) (md : ModelId) (pol : Pol) (d g s b : Node n r) (wl l : ℚ) (c : ℝ × ℝ × ℝ) :
    elemStampM N p v (.mos nm md pol d g s b wl l) (meyerTerm c) =
      meyerM N p v (.mos nm md pol d g s b wl l) c := by
  simp only [elemStampM, actNodes, meyerM]
  split_ifs
  · exact termStampM_meyerTerm d g s b c
  · exact termStampM_meyerTerm s g d b c

/-- Level1T's data: `[cox]` in the shape `(1, 0)`. -/
theorem capGeoOf_cox (N : Netlist n r nx) (pol : Pol) (wl l : ℚ) :
    capGeoOf 1 0 wl l (capVals N pol) [] =
      some ⟨wl, l, fun _ => (N.cox pol : ℝ), Fin.elim0⟩ := by
  have h : [(N.cox pol : ℝ)].length = 1 ∧ ([] : List ℝ).length = 0 := ⟨rfl, rfl⟩
  rw [capGeoOf, capVals, dif_pos h, Option.some.injEq, CapGeo.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · funext i; fin_cases i; rfl
  · funext i; exact i.elim0

/-- Level1T's admissible set at the acting bias is `ElemAdm`'s Meyer box. -/
theorem meyerAdm_act_iff (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ)
    (nm : String) (md : ModelId) (pol : Pol) (d g s b : Node n r) (wl l : ℚ) (c : ℝ × ℝ × ℝ) :
    MeyerAdm (regionOf ((actBias N p v pol d g s b).vgs -
        Level1T.vt (devP level1tModel N p pol wl l) p.T (actBias N p v pol d g s b).vsb)
        (actBias N p v pol d g s b).vds)
      ((N.cox pol : ℝ) * (wl : ℝ) * (l : ℝ) * (l : ℝ)) c.1 c.2.1 c.2.2 ↔
    ElemAdm N p v (.mos nm md pol d g s b wl l) c := by
  simp only [ElemAdm, mosRegion, actBias, meyerX, orientedBias,
    Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb]
  split_ifs <;> exact Iff.rfl

theorem elemAdmM_level1t_fwd (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ)
    (e : Elem n r nx) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (h : ElemAdmM level1tModel level1tCap N p v e M) :
    ∃ c, ElemAdm N p v e c ∧ elemStampM N p v e M = meyerM N p v e c := by
  cases e with
  | mos nm md pol d g s b wl l =>
    obtain ⟨cg, hcg, c, hc, rfl⟩ := h
    have hcg' : capGeoOf 1 0 wl l (capVals N pol) [] = some cg := hcg
    rw [capGeoOf_cox] at hcg'
    cases Option.some.inj hcg'
    exact ⟨c, (meyerAdm_act_iff N p v nm md pol d g s b wl l c).mp hc,
      elemStampM_meyer_mos N p v nm md pol d g s b wl l c⟩
  | res => exact ⟨(0, 0, 0), rfl, by simp [elemStampM, meyerM]⟩
  | isrc => exact ⟨(0, 0, 0), rfl, by simp [elemStampM, meyerM]⟩
  | cap => exact ⟨(0, 0, 0), rfl, by simp [elemStampM, meyerM]⟩

theorem elemAdmM_level1t_bwd (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ)
    (e : Elem n r nx) (c : ℝ × ℝ × ℝ) (h : ElemAdm N p v e c) :
    ∃ M, ElemAdmM level1tModel level1tCap N p v e M ∧ elemStampM N p v e M = meyerM N p v e c := by
  cases e with
  | mos nm md pol d g s b wl l =>
    exact ⟨meyerTerm c, ⟨_, capGeoOf_cox N pol wl l,
      c, (meyerAdm_act_iff N p v nm md pol d g s b wl l c).mpr h, rfl⟩,
      elemStampM_meyer_mos N p v nm md pol d g s b wl l c⟩
  | res => exact ⟨0, rfl, by simp [elemStampM, meyerM]⟩
  | isrc => exact ⟨0, rfl, by simp [elemStampM, meyerM]⟩
  | cap => exact ⟨0, rfl, by simp [elemStampM, meyerM]⟩

/-- Transfer of an element-wise choice along aligned lists, keeping the sum of the stamps. -/
theorem forall₂_transfer {E α β : Type*} {R : E → α → Prop} {R' : E → β → Prop}
    (f : E → α → Matrix (Fin n) (Fin n) ℝ) (g : E → β → Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ e a, R e a → ∃ b, R' e b ∧ f e a = g e b) :
    ∀ {l : List E} {as : List α}, List.Forall₂ R l as →
      ∃ bs, List.Forall₂ R' l bs ∧
        ((l.zip as).map fun ea => f ea.1 ea.2).sum = ((l.zip bs).map fun eb => g eb.1 eb.2).sum
  | [], [], .nil => ⟨[], .nil, rfl⟩
  | e :: l, a :: as, .cons hr hrest => by
    obtain ⟨b, hb, hfg⟩ := h e a hr
    obtain ⟨bs, hbs, hsum⟩ := forall₂_transfer f g h hrest
    exact ⟨b :: bs, .cons hb hbs, by simp only [List.zip_cons_cons, List.map_cons,
      List.sum_cons, hfg, hsum]⟩

/-- **At the reference model the admissible set is `CapAdm`.** -/
theorem capAdmM_level1t (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) : CapAdmM level1tModel level1tCap N p v C ↔ CapAdm N p v C := by
  constructor
  · rintro ⟨Ms, hF, rfl⟩
    obtain ⟨cs, hcs, hsum⟩ := forall₂_transfer (R' := ElemAdm N p v) (elemStampM N p v)
      (meyerM N p v) (elemAdmM_level1t_fwd N p v) hF
    exact ⟨cs, hcs, by rw [hsum]; rfl⟩
  · rintro ⟨cs, hF, rfl⟩
    obtain ⟨Ms, hMs, hsum⟩ := forall₂_transfer (R' := ElemAdmM level1tModel level1tCap N p v)
      (meyerM N p v) (elemStampM N p v)
      (fun e c hc => (elemAdmM_level1t_bwd N p v e c hc).imp fun _ h => ⟨h.1, h.2.symm⟩) hF
    exact ⟨Ms, hMs, by rw [← hsum]; rfl⟩

theorem capAdmM_level1t_eq (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) :
    CapAdmM level1tModel level1tCap N p v = CapAdm N p v := by
  funext C
  exact propext (capAdmM_level1t N p v C)

theorem meetsUGF2M_level1t (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (dev : String)
    (f : ℝ) : MeetsUGF2M level1tModel level1tCap N p v dev f ↔ MeetsUGF2 N p v dev f := by
  simp only [MeetsUGF2M, MeetsUGF2, capAdmM_level1t_eq]
  exact Iff.rfl

theorem meetsPM2M_level1t (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (dev : String)
    (t : ℚ) : MeetsPM2M level1tModel level1tCap N p v dev t ↔ MeetsPM2 N p v dev t := by
  simp only [MeetsPM2M, MeetsPM2, capAdmM_level1t_eq]
  exact Iff.rfl

theorem meetsXover2M_level1t (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (dev : String)
    (flo fhi : ℝ) :
    MeetsXover2M level1tModel level1tCap N p v dev flo fhi ↔ MeetsXover2 N p v dev flo fhi := by
  simp only [MeetsXover2M, MeetsXover2, capAdmM_level1t_eq]
  exact Iff.rfl

theorem meetsPMDeg2M_level1t (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (dev : String)
    (θ : ℚ) : MeetsPMDeg2M level1tModel level1tCap N p v dev θ ↔ MeetsPMDeg2 N p v dev θ := by
  simp only [MeetsPMDeg2M, MeetsPMDeg2, capAdmM_level1t_eq]
  exact Iff.rfl

end Net
