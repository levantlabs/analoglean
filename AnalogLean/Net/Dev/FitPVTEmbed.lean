import AnalogLean.Net.Dev.LocalFit

/-!
# The single-corner fitted kind inside the PVT-box kind (proof side; not trusted)

A `FitData` is the coordinate fit with no coordinates (`FitData.toC`), a device
family without process inputs is one that ignores them (`liftF`), and under these maps every
definition of the PVT-box kind is the single-corner fitted kind's (`localFit_iff_R`, `toC_atPt`,
`fitsAllF_iff_P`, `meetsWindowsF_iff_C`, `isDCSolutionFP_lift`, `meetsGainFP_lift`).

`gain_embed`: for a netlist with empty model lists (as every shipped fitted theorem file), the
fitted gain template's statement implies the PVT-box template's statement over the converted
table, for every `D : DevFamP` (not only lifted ones: with no model parameters `procVals` is
`[]`, so any family is the lift of its restriction to `[]`).
-/

namespace Net

open NetCheck

variable {n r nx : ℕ}

/-- The fit as a coordinate fit with no coordinates: constant centres, the ten monomials with
constant coefficients. -/
def _root_.NetCheck.FitData.toC (w : FitData) : FitDataC nx where
  coords := []
  g0 := [([], w.g0)]
  d0 := [([], w.d0)]
  b0 := [([], w.b0)]
  hg := w.hg
  hd := w.hd
  hb := w.hb
  terms := [((0, 0, 0), [([], w.c0)]), ((1, 0, 0), [([], w.cg)]), ((0, 1, 0), [([], w.cd)]),
    ((0, 0, 1), [([], w.cb)]), ((2, 0, 0), [([], w.cgg)]), ((1, 1, 0), [([], w.cgd)]),
    ((0, 2, 0), [([], w.cdd)]), ((1, 0, 1), [([], w.cgb)]), ((0, 1, 1), [([], w.cdb)]),
    ((0, 0, 2), [([], w.cbb)])]
  epsI := w.epsI
  epsGm := w.epsGm
  epsGds := w.epsGds
  epsGmb := w.epsGmb

/-- The table with every fit converted. -/
def toCT (fits : FitTable) : FitTableC nx :=
  fits.map fun q => (q.1, q.2.map FitData.toC)

/-- A family without process inputs as a `DevFamP`. -/
def liftF (D : DevFam) : DevFamP := fun nm T _ u => D nm T u

theorem localFit_iff_R (f : ℝ × ℝ × ℝ → ℝ) (w : FitData) : LocalFit f w ↔ LocalFitR f w.toR :=
  Iff.rfl

@[simp] theorem cpoly_eval_const (c : ℚ) : CPoly.eval [([], c)] [] = (c : ℝ) := by
  simp [CPoly.eval]

theorem toC_atPt (w : FitData) (p : Params nx) : (w.toC (nx := nx)).atPt p = w.toR := by
  simp only [FitDataC.atPt, FitData.toC, FitData.toR, List.map_nil, cpoly_eval_const]
  congr 1
  funext u
  simp [FitData.poly]
  ring

theorem fitsOfC_toCT (fits : FitTable) (nm : String) :
    fitsOfC (toCT (nx := nx) fits) nm = (fitsOf fits nm).map FitData.toC := by
  induction fits with
  | nil => rfl
  | cons q t ih =>
      by_cases h : q.1 = nm
      · simp [fitsOfC, fitsOf, toCT, h] at ih ⊢
        rw [ih]
      · simp [fitsOfC, fitsOf, toCT, h] at ih ⊢
        exact ih

theorem procVals_nil (N : Netlist n r nx) (h0 : N.modelN = [] ∧ N.modelP = []) (pol : Pol)
    (p : Params nx) : procVals N pol p = [] := by
  cases pol <;> simp [procVals, Netlist.model, h0.1, h0.2]

theorem breakAt_model_nil (N : Netlist n r nx) (h0 : N.modelN = [] ∧ N.modelP = [])
    (dev : String) : (N.breakAt dev).modelN = [] ∧ (N.breakAt dev).modelP = [] := by
  simp [Netlist.breakAt, h0.1, h0.2]

/-- With empty model lists, a `DevFamP`'s residual is its restriction's. -/
theorem residualFP_nil (N : Netlist n r nx) (h0 : N.modelN = [] ∧ N.modelP = [])
    (D : DevFamP) : residualFP N D = residualF N (fun nm T u => D nm T [] u) := by
  funext p v i
  simp only [residualFP, residualF]
  congr 1
  apply List.map_congr_left
  intro e _
  cases e with
  | mos nm m pol d g s b wl l => simp [elemOutFP, elemOutF, procVals_nil N h0]
  | res => rfl
  | isrc => rfl
  | cap => rfl

theorem residualFP_lift (N : Netlist n r nx) (D : DevFam) :
    residualFP N (liftF D) = residualF N D := by
  funext p v i
  rfl

/-- If the `DevFamP` residuals of `N` and of every broken netlist are the `DevFam` residuals of
`D'`, the PVT gain definitions are the fitted kind's. -/
theorem meetsGainFP_iff (N : Netlist n r nx) (G : GainSpec n) (D : DevFamP) (D' : DevFam)
    (h : residualFP N D = residualF N D')
    (hb : ∀ dev, residualFP (N.breakAt dev) D = residualF (N.breakAt dev) D')
    (p : Params nx) (v : Fin n → ℝ) : MeetsGainFP N G D p v ↔ MeetsGainF N G D' p v := by
  unfold MeetsGainFP MeetsGainF TransferGainFP TransferGainF LoopGainFP LoopGainF residualBrkFP
    residualBrkF
  rw [h]
  simp only [hb]

theorem isDCSolutionFP_iff (N : Netlist n r nx) (D : DevFamP) (D' : DevFam)
    (h : residualFP N D = residualF N D') (p : Params nx) (v : Fin n → ℝ) :
    IsDCSolutionFP N D p v ↔ IsDCSolutionF N D' p v := by
  unfold IsDCSolutionFP IsDCSolutionF
  rw [h]
  rfl

theorem isDCSolutionFP_lift (N : Netlist n r nx) (D : DevFam) (p : Params nx) (v : Fin n → ℝ) :
    IsDCSolutionFP N (liftF D) p v ↔ IsDCSolutionF N D p v :=
  isDCSolutionFP_iff N _ D (residualFP_lift N D) p v

theorem meetsGainFP_lift (N : Netlist n r nx) (G : GainSpec n) (D : DevFam) (p : Params nx)
    (v : Fin n → ℝ) : MeetsGainFP N G (liftF D) p v ↔ MeetsGainF N G D p v :=
  meetsGainFP_iff N G _ D (residualFP_lift N D) (fun dev => residualFP_lift _ D) p v

theorem meetsWindowsF_iff_C (N : Netlist n r nx) (Sp : Spec n) (fits : FitTable)
    (p : Params nx) (v : Fin n → ℝ) :
    MeetsWindowsF N Sp fits p v ↔ MeetsWindowsFC N Sp (toCT fits) p v := by
  unfold MeetsWindowsF MeetsWindowsFC
  refine and_congr Iff.rfl (forall₂_congr fun e _ => ?_)
  cases e with
  | mos nm m pol d g s b wl l =>
      simp only [fitsOfC_toCT]
      constructor
      · rintro ⟨w, hw, hu⟩
        exact ⟨w.toC, List.mem_map_of_mem hw, by rw [toC_atPt]; exact hu⟩
      · rintro ⟨w', hw', hu⟩
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
        rw [toC_atPt] at hu
        exact ⟨w, hw, hu⟩
  | res => rfl
  | isrc => rfl
  | cap => rfl

/-- Every card name of the table is the name of some MOS element of `N`. -/
def NamesIn (N : Netlist n r nx) (fits : FitTable) : Prop :=
  ∀ q ∈ fits, N.elems.any (Elem.isMosNamed q.1) = true

instance (N : Netlist n r nx) (fits : FitTable) : Decidable (NamesIn N fits) := by
  unfold NamesIn; infer_instance

theorem exists_mos_of_fitsOf (N : Netlist n r nx) (fits : FitTable) (hN : NamesIn N fits)
    (nm : String) (w : FitData) (hw : w ∈ fitsOf fits nm) :
    ∃ m pol d g s b wl l, Elem.mos nm m pol d g s b wl l ∈ N.elems := by
  simp only [fitsOf, List.mem_flatMap, List.mem_filter, beq_iff_eq] at hw
  obtain ⟨q, ⟨hq, hqn⟩, _⟩ := hw
  have := hN q hq
  rw [List.any_eq_true] at this
  obtain ⟨e, he, hm⟩ := this
  cases e with
  | mos nm' m pol d g s b wl l =>
      simp only [Elem.isMosNamed, beq_iff_eq] at hm
      exact ⟨m, pol, d, g, s, b, wl, l, by rw [← hqn, ← hm]; exact he⟩
  | res => simp [Elem.isMosNamed] at hm
  | isrc => simp [Elem.isMosNamed] at hm
  | cap => simp [Elem.isMosNamed] at hm

/-- `FitsAllF` is `FitsAllFP` of the lifted family over the converted table, when every card name
of the table is a MOS element's (the forward direction needs nothing). -/
theorem fitsAllF_iff_P (R : Ranges nx) (N : Netlist n r nx) (fits : FitTable)
    (hN : NamesIn N fits) (D : DevFam) :
    FitsAllF R fits D ↔ FitsAllFP R N (toCT fits) (liftF D) := by
  constructor
  · intro h p hp e _
    cases e with
    | mos nm m pol d g s b wl l =>
        intro w hw
        rw [fitsOfC_toCT, List.mem_map] at hw
        obtain ⟨w0, hw0, rfl⟩ := hw
        rw [toC_atPt]
        exact h p hp nm w0 hw0
    | res => trivial
    | isrc => trivial
    | cap => trivial
  · intro h p hp nm w hw
    obtain ⟨m, pol, d, g, s, b, wl, l, he⟩ := exists_mos_of_fitsOf N fits hN nm w hw
    have := h p hp _ he
    simp only at this
    have h2 := this w.toC (by rw [fitsOfC_toCT]; exact List.mem_map_of_mem hw)
    rw [toC_atPt] at h2
    exact h2

/-- With empty model lists, `FitsAllFP` of any family over the converted table is `FitsAllF` of
its restriction to `[]`. -/
theorem fitsAllFP_nil (R : Ranges nx) (N : Netlist n r nx) (fits : FitTable)
    (h0 : N.modelN = [] ∧ N.modelP = []) (hN : NamesIn N fits) (D : DevFamP) :
    FitsAllFP R N (toCT fits) D → FitsAllF R fits (fun nm T u => D nm T [] u) := by
  intro h p hp nm w hw
  obtain ⟨m, pol, d, g, s, b, wl, l, he⟩ := exists_mos_of_fitsOf N fits hN nm w hw
  have := h p hp _ he
  simp only [procVals_nil N h0] at this
  have h2 := this w.toC (by rw [fitsOfC_toCT]; exact List.mem_map_of_mem hw)
  rw [toC_atPt] at h2
  exact h2

/-- The single-corner fitted gain template implies the PVT-box gain template over the converted
table, for a netlist with empty model lists whose MOS names cover the table. -/
theorem gain_embed (R : Ranges nx) (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n)
    (fits : FitTable) (h0 : N.modelN = [] ∧ N.modelP = []) (hN : NamesIn N fits)
    (old : (∃ p : Params nx, p.In R) ∧ (∃ D : DevFam, FitsAllF R fits D) ∧
      ∀ D : DevFam, FitsAllF R fits D → ∀ p : Params nx, p.In R →
        ∃ v : Fin n → ℝ, IsDCSolutionF N D p v ∧ MeetsWindowsF N Sp fits p v ∧
          (∀ v' : Fin n → ℝ, IsDCSolutionF N D p v' →
            (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
          MeetsGainF N G D p v) :
    (∃ p : Params nx, p.In R) ∧ (∃ D : DevFamP, FitsAllFP R N (toCT fits) D) ∧
      ∀ D : DevFamP, FitsAllFP R N (toCT fits) D → ∀ p : Params nx, p.In R →
        ∃ v : Fin n → ℝ, IsDCSolutionFP N D p v ∧ MeetsWindowsFC N Sp (toCT fits) p v ∧
          (∀ v' : Fin n → ℝ, IsDCSolutionFP N D p v' →
            (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
          MeetsGainFP N G D p v := by
  obtain ⟨hne, ⟨D0, hD0⟩, hall⟩ := old
  refine ⟨hne, ⟨liftF D0, (fitsAllF_iff_P R N fits hN D0).1 hD0⟩, ?_⟩
  intro D hD p hp
  have hr := residualFP_nil N h0 D
  have hrb : ∀ dev, residualFP (N.breakAt dev) D =
      residualF (N.breakAt dev) (fun nm T u => D nm T [] u) :=
    fun dev => residualFP_nil _ (breakAt_model_nil N h0 dev) D
  obtain ⟨v, hv, hw, hu, hg⟩ := hall _ (fitsAllFP_nil R N fits h0 hN D hD) p hp
  refine ⟨v, (isDCSolutionFP_iff N D _ hr p v).2 hv, (meetsWindowsF_iff_C N Sp fits p v).1 hw,
    fun v' hv' hd => hu v' ((isDCSolutionFP_iff N D _ hr p v').1 hv') hd,
    (meetsGainFP_iff N G D _ hr hrb p v).2 hg⟩

end Net
