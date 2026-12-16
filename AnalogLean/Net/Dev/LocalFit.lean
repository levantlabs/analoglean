import AnalogLean.Net.Dev.GainSem
import NetCheck.Dev.FitData
import NetCheck.Dev.FitPVTData

/-!
# Netlist semantics over fitted device functions (trusted definition)

A fitted circuit theorem never names a transistor model. It quantifies over a **device family**
`D : DevFam`: for every MOS card name `nm` and temperature `T` (K), a function
`D nm T : ℝ × ℝ × ℝ → ℝ` giving the card's current (µA) at its NMOS-normalised bias
`(vgs, vds, vbs)` (V), in the mirrored convention of `NetCheck.FitData` (for a PMOS card
`D nm T u = −Id(−u)` with `Id` the physical current into its drain). The hypothesis on `D` is
`FitsAllF`: at every parameter point of the ranges, each card's function at that point's
temperature satisfies `LocalFit` on each of its windows (differentiable on an open set around
the window, value within `epsI` of the fitted polynomial, each partial derivative within its
band). "Sky130 BSIM4 at corner c and temperature T satisfies the bands" is then an instance of
`FitsAllF`, evidenced in Python by finite sampling (recorded in the fit file), never proven.

* `IsDCSolutionF N D p v`: `IsDCSolutionM`'s KCL with each MOS's current into the drain
  `sgn pol · D nm p.T (fitBias pol …)` and the same current out of the source; every other
  element as in `IsDCSolution`. `isDCSolutionF_iff_M` (proof side): for a `DevModel` whose
  current depends on the voltages only through differences (`DiffOnly`; the reference model
  has it, `diffOnly_level1t`) and a family that agrees with it on the netlist's cards
  (`AgreesM`), `IsDCSolutionF` is `IsDCSolutionM`.
* `MeetsWindowsF N Sp fits p v`: every node in its window, and every MOS's bias in one of its
  card's fit windows. It replaces `MeetsSpecM`: no `vdsat`, no headroom spec. Of the spec it
  reads the node windows only (`Sp.lo`, `Sp.hi`); `Sp.margin`, `Sp.dMin` and
  `Sp.triodeByDesign` are read by nothing in a fitted theorem (the value audit prints them as
  unread), and `Sp.rad` only by the template's uniqueness clause. Outside its windows
  `LocalFit` says nothing about a device, so a solution counts only with every bias inside.
* Gain: `TransferGainF`, `residualBrkF`, `LoopGainF`, `MeetsGainF` are the gain
  definitions (`GainSem.lean`) with `residualF N D` in place of `residualM Md N`. The loop break
  `Netlist.breakAt` keeps every card's name, and `Params.snocExt` keeps `T`, so the broken
  netlist sees the same device functions.

What the family abstracts away and what it keeps:
* The current depends on the parameter point only through `p.T`, and on the card only through
  its name (`D` does not take the polarity; only the stamping `sgn pol · D …` and `fitBias` do):
  process slots, tech constants, `W/L`, `L` and model parameters are not
  read for a MOS. `∀ p, p.In ranges` still ranges over the process intervals, but they change
  nothing; process variation enters only through the hypothesis (which corner's devices satisfy
  `FitsAllF`). The audit requires every process interval of a fitted ranges file to be a point
  and prints the slots as unread.
* `FitsAllF` asks for the same windows and bands at every temperature of the ranges. A fit made
  at one temperature supports it only when the ranges' temperature is that point: the audit
  requires `R.T` to be a single point equal to the fit file's temperature (K), unless the fit
  file records holdout evidence across `R.T`.
* The fitted current is the drain terminal current; the semantics returns the same current
  through the source, and bulk and gate carry none. So the drain junction current is in `f`
  but returned through the source instead of the bulk; the source junction current, GIDL/GISL,
  gate tunnelling and the substrate current are omitted. The fitter records the size of each on
  every window in the fit file (provenance, not part of the theorem).
* The source/drain labelling is the card's (no swap rule): the window decides which orientation
  is meant. The audit requires `d0 − hd > 0` (no window reaches `vds = 0`, where BSIM switches
  mode).
* Two cards with the same name share one function (and the union of their windows); the
  generator refuses duplicate names.

Not claimed by a fitted theorem:
* anything about BSIM (or any simulator model) unless that model satisfies `FitsAllF`; the
  hypothesis is supported only by finite sampling, and the recorded band (holdout maximum × 1.25)
  is not a proven bound;
* uniqueness beyond the isolation ball of the uniqueness clause; other DC states, in particular
  any with a bias outside the fit windows, are not excluded;
* saturation or headroom of any device (only that each bias is inside a fit window);
* for the gain: anything beyond the small-signal derivative at the stated solution;
* temperatures, corners and process points other than those the hypothesis covers;
* the non-channel currents listed above;
* that the derivative bands bound the derivative of the fitted current: the evidence compares
  the simulator's channel gm, gds, gmbs with the polynomial's partials, and these differ from
  the partials of the drain terminal current by gbd, gbs and gate conductances (the fitter adds
  the largest recorded |gbd| and |gbs| to the bands; the remainder is unmeasured).

Statement template (DC; the gain module adds `∧ MeetsGainF netlist gainSpec D p v` after the
uniqueness clause, as `checkGCert_soundM_nonvacuous` does):

    theorem dc : (∃ p, p.In ranges) ∧ (∃ D, FitsAllF ranges fits D) ∧
      ∀ D : DevFam, FitsAllF ranges fits D → ∀ p, p.In ranges →
        ∃ v, IsDCSolutionF netlist D p v ∧ MeetsWindowsF netlist spec fits p v ∧
          ∀ v', IsDCSolutionF netlist D p v' → (∀ i, |v' i - v i| ≤ (spec.rad i : ℝ)) → v' = v

The second conjunct is non-vacuity of the hypothesis (`fitsAllF_poly`: with one window per card
and nonnegative bands, the family of the fitted polynomials themselves satisfies it). The last
conjunct is the DC theorem's local uniqueness (`checkCert_soundM_nonvacuous`); the
checker must guard every bias over the whole tube, which contains the isolation ball, inside a
fit window. `Spec.rad` reads 0 for a missing entry, which makes the clause trivial at that node:
the generator and audit must reject a `rads` list shorter than the node count and print the
radii.
-/

namespace Net

open NetCheck

variable {n r nx : ℕ}

/-! ## The relation -/

/-- A card's NMOS-normalised bias `(vgs, vds, vbs)` from its absolute terminal voltages:
every difference multiplied by `sgn pol` (+1 NMOS, −1 PMOS). -/
def fitBias (pol : Pol) (vd vg vs vb : ℝ) : ℝ × ℝ × ℝ :=
  (sgn pol * (vg - vs), sgn pol * (vd - vs), sgn pol * (vb - vs))

/-- The closed window of a fit: `|vgs − g0| ≤ hg`, `|vds − d0| ≤ hd`, `|vbs − b0| ≤ hb`. -/
def _root_.NetCheck.FitData.window (w : FitData) : Set (ℝ × ℝ × ℝ) :=
  {u | |u.1 - (w.g0 : ℝ)| ≤ (w.hg : ℝ) ∧ |u.2.1 - (w.d0 : ℝ)| ≤ (w.hd : ℝ) ∧
       |u.2.2 - (w.b0 : ℝ)| ≤ (w.hb : ℝ)}

/-- The fitted polynomial `P(u)` (µA), in the centred coordinates `x, y, z`. -/
noncomputable def _root_.NetCheck.FitData.poly (w : FitData) (u : ℝ × ℝ × ℝ) : ℝ :=
  let x := u.1 - (w.g0 : ℝ)
  let y := u.2.1 - (w.d0 : ℝ)
  let z := u.2.2 - (w.b0 : ℝ)
  (w.c0 : ℝ) + (w.cg : ℝ) * x + (w.cd : ℝ) * y + (w.cb : ℝ) * z +
    (w.cgg : ℝ) * x * x + (w.cgd : ℝ) * x * y + (w.cdd : ℝ) * y * y +
    (w.cgb : ℝ) * x * z + (w.cdb : ℝ) * y * z + (w.cbb : ℝ) * z * z

/-- `f` meets the fit `w`:
(a) `f` is differentiable on some open set containing the window (so `fderiv` below is its
    derivative, also on the window's boundary);
(b) on the window `|f − P| ≤ epsI`;
(c) on the window each partial derivative of `f` (in `vgs`, `vds`, `vbs`: `fderiv` applied to
    the unit vectors) is within its band of `P`'s. -/
def LocalFit (f : ℝ × ℝ × ℝ → ℝ) (w : FitData) : Prop :=
  (∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧ w.window ⊆ U ∧ DifferentiableOn ℝ f U) ∧
  ∀ u ∈ w.window,
    |f u - w.poly u| ≤ (w.epsI : ℝ) ∧
    |fderiv ℝ f u (1, 0, 0) - fderiv ℝ w.poly u (1, 0, 0)| ≤ (w.epsGm : ℝ) ∧
    |fderiv ℝ f u (0, 1, 0) - fderiv ℝ w.poly u (0, 1, 0)| ≤ (w.epsGds : ℝ) ∧
    |fderiv ℝ f u (0, 0, 1) - fderiv ℝ w.poly u (0, 0, 1)| ≤ (w.epsGmb : ℝ)

/-- A device family: card name ↦ temperature (K) ↦ the card's current (µA) at its
NMOS-normalised bias `(vgs, vds, vbs)` (V), mirrored convention (`NetCheck.FitData`). -/
abbrev DevFam := String → ℝ → ℝ × ℝ × ℝ → ℝ

/-- The hypothesis of a fitted theorem: at every parameter point of the ranges, every window of
every card name meets `LocalFit` for that card's function at that point's temperature. -/
def FitsAllF (R : Ranges nx) (fits : FitTable) (D : DevFam) : Prop :=
  ∀ p : Params nx, p.In R → ∀ nm : String, ∀ w ∈ fitsOf fits nm, LocalFit (D nm p.T) w

/-! ## DC semantics -/

/-- Current leaving free node `i` into element `e` under the family `D`. -/
noncomputable def elemOutF (D : DevFam) (p : Params nx) (V : Node n r → ℝ) (i : Fin n) :
    Elem n r nx → ℝ
  | .mos nm _ pol d g s b _ _ =>
      let I := sgn pol * D nm p.T (fitBias pol (V d) (V g) (V s) (V b))
      (if d = .free i then I else 0) - (if s = .free i then I else 0)
  | .res _ a b g =>
      (if a = .free i then (g : ℝ) * (V a - V b) else 0) +
      (if b = .free i then (g : ℝ) * (V b - V a) else 0)
  | .isrc _ a b val =>
      (if a = .free i then srcVal p val else 0) - (if b = .free i then srcVal p val else 0)
  | .cap .. => 0

/-- The KCL residual under the family `D`. -/
noncomputable def residualF (N : Netlist n r nx) (D : DevFam) (p : Params nx)
    (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (N.elems.map (fun e => elemOutF D p (volt N p v) i e)).sum

/-- `v` is a DC solution of `N` at `p` under the family `D` (`IsDCSolutionM` with each MOS's
current from `D`: into the drain, out of the source; no bulk or gate current, no junction,
GIDL, tunnelling or substrate current). -/
def IsDCSolutionF (N : Netlist n r nx) (D : DevFam) (p : Params nx) (v : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, (N.elems.map (fun e => elemOutF D p (volt N p v) i e)).sum = 0

/-- The spec of a fitted theorem: every node in its window, and every MOS card's bias in some
window of its fit table entry (closed windows; a card without an entry fails). Reads only the
spec's node windows: `Sp.margin`, `Sp.dMin`, `Sp.triodeByDesign`, `Sp.rads` are not read here. -/
def MeetsWindowsF (N : Netlist n r nx) (Sp : Spec n) (fits : FitTable) (p : Params nx)
    (v : Fin n → ℝ) : Prop :=
  (∀ i, ((Sp.lo i : ℚ) : ℝ) ≤ v i ∧ v i ≤ ((Sp.hi i : ℚ) : ℝ)) ∧
    ∀ e ∈ N.elems, match e with
      | .mos nm _ pol d g s b _ _ =>
          let V := volt N p v
          ∃ w ∈ fitsOf fits nm, fitBias pol (V d) (V g) (V s) (V b) ∈ w.window
      | _ => True

/-! ## Gain semantics (the `GainSem.lean` definitions with `residualF`) -/

/-- `TransferGain` under the family `D`. -/
def TransferGainF (N : Netlist n r nx) (D : DevFam) (p : Params nx) (v : Fin n → ℝ)
    (k : Fin nx) (o : Fin n) (a : ℝ) : Prop :=
  ∃ (J : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (b x : Fin n → ℝ),
    HasFDerivAt (residualF N D p) J v ∧
    HasDerivAt (fun u => residualF N D (p.setExt k u) v) b (p.ext k) ∧
    Function.Bijective J ∧ J x = -b ∧ a = x o

/-- `residualBrk` under the family `D`. -/
noncomputable def residualBrkF (N : Netlist n r nx) (D : DevFam) (p : Params nx)
    (dev : String) (vt : ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  residualF (N.breakAt dev) D (p.snocExt vt) v

/-- `LoopGain` under the family `D`. -/
def LoopGainF (N : Netlist n r nx) (D : DevFam) (p : Params nx) (v : Fin n → ℝ)
    (dev : String) (T : ℝ) : Prop :=
  ∃ g, N.brkGate dev = some g ∧
    ∃ (J' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (b x : Fin n → ℝ),
      HasFDerivAt (residualBrkF N D p dev (v g)) J' v ∧
      HasDerivAt (fun vt => residualBrkF N D p dev vt v) b (v g) ∧
      Function.Bijective J' ∧ J' x = -b ∧ T = -x g

/-- `MeetsGain` under the family `D`. -/
def MeetsGainF (N : Netlist n r nx) (G : GainSpec n) (D : DevFam) (p : Params nx)
    (v : Fin n → ℝ) : Prop :=
  match G.kind with
  | .transfer src o =>
      ∃ h : src < nx, ∃ a, TransferGainF N D p v ⟨src, h⟩ o a ∧
        ((G.min : ℚ) : ℝ) ≤ gainSign G * a
  | .loop dev => ∃ T, LoopGainF N D p v dev T ∧ ((G.min : ℚ) : ℝ) ≤ gainSign G * T

/-! ## Bridge to a device model (proof side; not trusted) -/

/-- The model's current depends on the four terminal voltages only through their differences. -/
def DiffOnly (Md : DevModel) : Prop :=
  ∀ (P : Md.P) (T vd vg vs vb c : ℝ),
    Md.cur P T (vd + c) (vg + c) (vs + c) (vb + c) = Md.cur P T vd vg vs vb

/-- The family `D` is the model `Md` on the cards of `N` at `p`: for every MOS card,
`D nm p.T (vgs, vds, vbs)` is `Md.cur` of the card's record at `vs = 0`. -/
def AgreesM (Md : DevModel) (N : Netlist n r nx) (p : Params nx) (D : DevFam) : Prop :=
  ∀ e ∈ N.elems, match e with
    | .mos nm _ pol _ _ _ _ wl l =>
        ∀ x y z : ℝ, D nm p.T (x, y, z) = Md.cur (devP Md N p pol wl l) p.T y x 0 z
    | _ => True

theorem elemOutF_eq_M (Md : DevModel) (hD : DiffOnly Md) (N : Netlist n r nx) (p : Params nx)
    (D : DevFam) (V : Node n r → ℝ) (i : Fin n) (e : Elem n r nx)
    (hA : match e with
      | .mos nm _ pol _ _ _ _ wl l =>
          ∀ x y z : ℝ, D nm p.T (x, y, z) = Md.cur (devP Md N p pol wl l) p.T y x 0 z
      | _ => True) :
    elemOutF D p V i e = elemOutM Md N p V i e := by
  cases e with
  | mos nm m pol d g s b wl l =>
      simp only [elemOutF, elemOutM, mosDrainCurM, fitBias]
      rw [hA]
      have h := hD (devP Md N p pol wl l) p.T (sgn pol * (V d - V s)) (sgn pol * (V g - V s)) 0
        (sgn pol * (V b - V s)) (sgn pol * V s)
      have e1 : sgn pol * (V d - V s) + sgn pol * V s = sgn pol * V d := by ring
      have e2 : sgn pol * (V g - V s) + sgn pol * V s = sgn pol * V g := by ring
      have e3 : (0 : ℝ) + sgn pol * V s = sgn pol * V s := by ring
      have e4 : sgn pol * (V b - V s) + sgn pol * V s = sgn pol * V b := by ring
      rw [e1, e2, e3, e4] at h
      rw [h]
  | res => rfl
  | isrc => rfl
  | cap => rfl

/-- The bridge: under `DiffOnly` and agreement on the cards, the family's DC solutions are the
model's. -/
theorem isDCSolutionF_iff_M (Md : DevModel) (hD : DiffOnly Md) (N : Netlist n r nx)
    (p : Params nx) (D : DevFam) (hA : AgreesM Md N p D) (v : Fin n → ℝ) :
    IsDCSolutionF N D p v ↔ IsDCSolutionM Md N p v := by
  have key : ∀ i, (N.elems.map (fun e => elemOutF D p (volt N p v) i e)) =
      (N.elems.map (fun e => elemOutM Md N p (volt N p v) i e)) := by
    intro i
    apply List.map_congr_left
    intro e he
    exact elemOutF_eq_M Md hD N p D _ i e (hA e he)
  simp only [IsDCSolutionF, IsDCSolutionM, key]

/-- The reference model's current depends only on differences. -/
theorem diffOnly_level1t : DiffOnly level1tModel := by
  intro P T vd vg vs vb c
  show chanCur P T (vd + c) (vg + c) (vs + c) (vb + c) = chanCur P T vd vg vs vb
  simp only [chanCur, add_le_add_iff_right, add_sub_add_right_eq_sub]

/-! ## Non-vacuity (proof side) -/

/-- The polynomial family: each name's single window's polynomial (`0` for a name with no or
several windows). -/
noncomputable def polyFam (fits : FitTable) : DevFam :=
  fun nm _ u => match fitsOf fits nm with
    | [w] => w.poly u
    | _ => 0

theorem poly_differentiable (w : FitData) : Differentiable ℝ w.poly := by
  unfold FitData.poly
  fun_prop

/-- With at most one window per name and nonnegative bands, the fitted polynomials satisfy
`FitsAllF` (with zero error): the hypothesis of a fitted theorem is satisfiable. -/
theorem fitsAllF_poly (R : Ranges nx) (fits : FitTable)
    (h1 : ∀ nm, (fitsOf fits nm).length ≤ 1)
    (h0 : ∀ nm, ∀ w ∈ fitsOf fits nm,
      0 ≤ w.epsI ∧ 0 ≤ w.epsGm ∧ 0 ≤ w.epsGds ∧ 0 ≤ w.epsGmb) :
    FitsAllF R fits (polyFam fits) := by
  intro p _ nm w hw
  have hone : fitsOf fits nm = [w] := by
    match hl : fitsOf fits nm, h1 nm, hw with
    | [], _, hw' => simp at hw'
    | [w'], _, hw' => simp at hw'; simp [hw']
    | _ :: _ :: _, hlen, _ => simp at hlen
  have hf : polyFam fits nm p.T = w.poly := by
    funext u; simp [polyFam, hone]
  obtain ⟨e0, e1, e2, e3⟩ := h0 nm w hw
  rw [hf]
  refine ⟨⟨Set.univ, isOpen_univ, Set.subset_univ _, (poly_differentiable w).differentiableOn⟩, ?_⟩
  intro u _
  simp only [sub_self, abs_zero]
  exact ⟨by exact_mod_cast e0, by exact_mod_cast e1, by exact_mod_cast e2, by exact_mod_cast e3⟩

/-! ## PVT box: fits with coordinate polynomials (spec §18.8)

A theorem of this kind covers a box in temperature, the sources and a list of abstract
coordinates (external parameters read by the netlist's model lists `N.modelN`/`N.modelP`). The
device family `DevFamP` takes, besides the card name and the temperature, the polarity's
model-parameter values at the point (`procVals`); the hypothesis `FitsAllFP` asks, at every
point of the ranges, each card's function to meet `LocalFitR` on each of its windows evaluated
at that point (`FitDataC.atPt`: centre and coefficients are polynomials in the normalised
coordinates). Everything above this section is unchanged; the single-corner fitted kind is the case
with no coordinates (proof side, `FitPVTEmbed.lean`).

Not claimed by a theorem of this kind:
* anything about what the coordinates are: they are abstract external parameters over the
  ranges; which foundry process variables they stand for, and how, lives in the evidence (fit
  file), not in the statement;
* anything about any simulator model (BSIM or other): that a model satisfies `FitsAllFP` is
  supported by finite sampling only, and the bands are not proven bounds;
* separate NMOS and PMOS process boxes: the polarities differ only through the model lists, and
  a coordinate in both lists is one shared value;
* a device multiplicity: a device of multiplicity `m` is written as `m` copies with distinct
  names (each its own element, each within its bands). The value audit
  (`scripts/check_cert_values.py`) requires the loop break at a device with no parallel copy;
  the statement itself does not;
* mismatch: copies may be given different functions within their bands, but no mismatch model
  is stated or bounded;
* everything listed as not claimed for the fitted kind above (non-channel currents, other DC
  states, saturation, uniqueness beyond the isolation ball). -/

/-- A fit instance with real data: window centre and half-widths, the polynomial as a function,
bands. -/
structure FitDataR where
  g0 : ℝ
  d0 : ℝ
  b0 : ℝ
  hg : ℝ
  hd : ℝ
  hb : ℝ
  poly : ℝ × ℝ × ℝ → ℝ
  epsI : ℝ
  epsGm : ℝ
  epsGds : ℝ
  epsGmb : ℝ

def FitDataR.window (w : FitDataR) : Set (ℝ × ℝ × ℝ) :=
  {u | |u.1 - w.g0| ≤ w.hg ∧ |u.2.1 - w.d0| ≤ w.hd ∧ |u.2.2 - w.b0| ≤ w.hb}

/-- `LocalFit` with real data: word for word the definition of `LocalFit`. -/
def LocalFitR (f : ℝ × ℝ × ℝ → ℝ) (w : FitDataR) : Prop :=
  (∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧ w.window ⊆ U ∧ DifferentiableOn ℝ f U) ∧
  ∀ u ∈ w.window,
    |f u - w.poly u| ≤ w.epsI ∧
    |fderiv ℝ f u (1, 0, 0) - fderiv ℝ w.poly u (1, 0, 0)| ≤ w.epsGm ∧
    |fderiv ℝ f u (0, 1, 0) - fderiv ℝ w.poly u (0, 1, 0)| ≤ w.epsGds ∧
    |fderiv ℝ f u (0, 0, 1) - fderiv ℝ w.poly u (0, 0, 1)| ≤ w.epsGmb

noncomputable def _root_.NetCheck.FitData.toR (w : FitData) : FitDataR :=
  ⟨w.g0, w.d0, w.b0, w.hg, w.hd, w.hb, w.poly, w.epsI, w.epsGm, w.epsGds, w.epsGmb⟩

/-- The value of a fit coordinate at `p`: the temperature (K) or an external parameter. -/
def coordVal (p : Params nx) : Coord nx → ℝ
  | .temp => p.T
  | .ext k => p.ext k

/-- Normalised coordinate `(x(p) − mid) / half`. With `half = 0` it is `0` (Lean's `x / 0 = 0`),
so the fit ignores that coordinate; the checker refuses such data (`NetCheck.Dev.FitPVT.winOkC`),
this definition does not. -/
noncomputable def normCoord (p : Params nx) (c : Coord nx × ℚ × ℚ) : ℝ :=
  (coordVal p c.1 - ((c.2.1 : ℚ) : ℝ)) / ((c.2.2 : ℚ) : ℝ)

/-- The value of a coordinate polynomial at the normalised coordinates `s`: the sum over its
monomials of the coefficient times the product of `s_i ^ e_i`. `List.zipWith` pairs exponents
with coordinates by position: exponents past the coordinate count are dropped and a missing
exponent reads as 0. The checker refuses an exponent list of another length (`winOkC`). -/
noncomputable def _root_.NetCheck.CPoly.eval (q : CPoly) (s : List ℝ) : ℝ :=
  (q.map fun m => ((m.2 : ℚ) : ℝ) * (List.zipWith (fun e x => x ^ e) m.1 s).prod).sum

/-- The fit `w` at the parameter point `p`: centre and coefficients evaluated at `p`'s
normalised coordinates; half-widths and bands as stored. -/
noncomputable def _root_.NetCheck.FitDataC.atPt (w : FitDataC nx) (p : Params nx) : FitDataR :=
  let s := w.coords.map (normCoord p)
  let g := CPoly.eval w.g0 s
  let d := CPoly.eval w.d0 s
  let b := CPoly.eval w.b0 s
  { g0 := g, d0 := d, b0 := b, hg := w.hg, hd := w.hd, hb := w.hb,
    poly := fun u => (w.terms.map fun t =>
      CPoly.eval t.2 s * (u.1 - g) ^ t.1.1 * (u.2.1 - d) ^ t.1.2.1 * (u.2.2 - b) ^ t.1.2.2).sum,
    epsI := w.epsI, epsGm := w.epsGm, epsGds := w.epsGds, epsGmb := w.epsGmb }

/-- The spec of a PVT-box theorem: every node in its window, and every MOS card's bias in some
window of its fit table entry evaluated at `p` (closed windows; a card without an entry fails).
Reads only the spec's node windows: `Sp.margin`, `Sp.dMin`, `Sp.triodeByDesign`, `Sp.rads` are
not read here. -/
def MeetsWindowsFC (N : Netlist n r nx) (Sp : Spec n) (fits : FitTableC nx) (p : Params nx)
    (v : Fin n → ℝ) : Prop :=
  (∀ i, ((Sp.lo i : ℚ) : ℝ) ≤ v i ∧ v i ≤ ((Sp.hi i : ℚ) : ℝ)) ∧
    ∀ e ∈ N.elems, match e with
      | .mos nm _ pol d g s b _ _ =>
          let V := volt N p v
          ∃ w ∈ fitsOfC fits nm, fitBias pol (V d) (V g) (V s) (V b) ∈ (w.atPt p).window
      | _ => True

/-- card name ↦ T (K) ↦ the card's polarity's model-parameter values ↦ NMOS-normalised bias ↦
current (µA), mirrored convention of `NetCheck.FitData`. -/
abbrev DevFamP := String → ℝ → List ℝ → ℝ × ℝ × ℝ → ℝ

/-- The polarity's model-parameter values at `p`: `N.modelN` / `N.modelP`, each a rational
constant or an external parameter. -/
def procVals (N : Netlist n r nx) (pol : Pol) (p : Params nx) : List ℝ :=
  (N.model pol).map (srcVal p)

/-- Current leaving free node `i` into element `e` under the family `D`. -/
noncomputable def elemOutFP (N : Netlist n r nx) (D : DevFamP) (p : Params nx)
    (V : Node n r → ℝ) (i : Fin n) : Elem n r nx → ℝ
  | .mos nm _ pol d g s b _ _ =>
      let I := sgn pol * D nm p.T (procVals N pol p) (fitBias pol (V d) (V g) (V s) (V b))
      (if d = .free i then I else 0) - (if s = .free i then I else 0)
  | .res _ a b g =>
      (if a = .free i then (g : ℝ) * (V a - V b) else 0) +
      (if b = .free i then (g : ℝ) * (V b - V a) else 0)
  | .isrc _ a b val =>
      (if a = .free i then srcVal p val else 0) - (if b = .free i then srcVal p val else 0)
  | .cap .. => 0

/-- The KCL residual under the family `D`. -/
noncomputable def residualFP (N : Netlist n r nx) (D : DevFamP) (p : Params nx)
    (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (N.elems.map (fun e => elemOutFP N D p (volt N p v) i e)).sum

/-- `v` is a DC solution of `N` at `p` under `D` (each MOS: its current into the drain, out of
the source; no bulk or gate current). -/
def IsDCSolutionFP (N : Netlist n r nx) (D : DevFamP) (p : Params nx) (v : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, residualFP N D p v i = 0

/-- Transfer gain from external parameter `k` to node `o` under the family `D`: `a = x o` where
`J x = −b`, `J` the Fréchet derivative of the residual in `v`, `b` its derivative in `p.ext k`. -/
def TransferGainFP (N : Netlist n r nx) (D : DevFamP) (p : Params nx) (v : Fin n → ℝ)
    (k : Fin nx) (o : Fin n) (a : ℝ) : Prop :=
  ∃ (J : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (b x : Fin n → ℝ),
    HasFDerivAt (residualFP N D p) J v ∧
    HasDerivAt (fun u => residualFP N D (p.setExt k u) v) b (p.ext k) ∧
    Function.Bijective J ∧ J x = -b ∧ a = x o

/-- The residual of the netlist broken at `dev`'s gate: the gate moved to a new rail driven by
a new external parameter whose value is `vt`. -/
noncomputable def residualBrkFP (N : Netlist n r nx) (D : DevFamP) (p : Params nx)
    (dev : String) (vt : ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  residualFP (N.breakAt dev) D (p.snocExt vt) v

/-- Loop gain broken at `dev`'s gate node `g`: `T = −x g` where `J' x = −b`, `J'` the derivative
of the broken residual in `v` at `vt = v g`, `b` its derivative in `vt`. As `LoopGain`: the
gate-break return ratio of `gm·v_g`, not Bode's return ratio of the parameter `gm` when the
device's source is a free node. -/
def LoopGainFP (N : Netlist n r nx) (D : DevFamP) (p : Params nx) (v : Fin n → ℝ)
    (dev : String) (T : ℝ) : Prop :=
  ∃ g, N.brkGate dev = some g ∧
    ∃ (J' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (b x : Fin n → ℝ),
      HasFDerivAt (residualBrkFP N D p dev (v g)) J' v ∧
      HasDerivAt (fun vt => residualBrkFP N D p dev vt v) b (v g) ∧
      Function.Bijective J' ∧ J' x = -b ∧ T = -x g

/-- The gain spec under the family `D`. -/
def MeetsGainFP (N : Netlist n r nx) (G : GainSpec n) (D : DevFamP) (p : Params nx)
    (v : Fin n → ℝ) : Prop :=
  match G.kind with
  | .transfer src o =>
      ∃ h : src < nx, ∃ a, TransferGainFP N D p v ⟨src, h⟩ o a ∧
        ((G.min : ℚ) : ℝ) ≤ gainSign G * a
  | .loop dev => ∃ T, LoopGainFP N D p v dev T ∧ ((G.min : ℚ) : ℝ) ≤ gainSign G * T

/-- The hypothesis of a PVT-box theorem: at every parameter point of the ranges, every MOS
element's card function, at that point's temperature and its polarity's model-parameter values,
meets `LocalFitR` on each window of its card name evaluated at that point. -/
def FitsAllFP (R : Ranges nx) (N : Netlist n r nx) (fits : FitTableC nx) (D : DevFamP) : Prop :=
  ∀ p : Params nx, p.In R → ∀ e ∈ N.elems, match e with
    | .mos nm _ pol _ _ _ _ _ _ =>
        ∀ w ∈ fitsOfC fits nm, LocalFitR (D nm p.T (procVals N pol p)) (w.atPt p)
    | _ => True

end Net
