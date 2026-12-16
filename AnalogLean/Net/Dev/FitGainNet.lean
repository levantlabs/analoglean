import AnalogLean.Net.Dev.FitNet
import AnalogLean.Net.Dev.LocalFit
import AnalogLean.Net.Sound.GainForms

/-!
# Gain over a device family: derivative in a source, the broken netlist, the solve

A device family depends on the parameter point only through `T`, which no external parameter
moves (`Params.setExt_T`, `Params.snocExt_T`): moving a source moves only the terminal
voltages, so the source derivative of `residualF` is the MOS columns of the family's partials
(`mosColF`) plus the linear elements' (`linCol`, the original) (`residualF_ext_hasDerivAt`).
The broken netlist keeps every card's name and, at `vt = v g`, every bias (`mosU_breakAt`).
`transferGainF_of_bounds` is `transferGainM_of_bounds` with `residualF`.
-/

namespace NetSound.Fit

open NetCheck Net Matrix

variable {n r nx : ℕ}

/-- Column contribution of a MOS at row `i` for terminal weights `e` under the family
(`gm`, `gds`, `gsb = −∂/∂vbs` at its bias). -/
noncomputable def mosColF (D : DevFam) (p : Params nx) (V : Node n r → ℝ) (M : Mos n r)
    (e : Node n r → ℝ) (i : ℕ) : ℝ :=
  (ind M.d i - ind M.s i) *
    (partF D p V M (1, 0, 0) * e M.g + partF D p V M (0, 1, 0) * e M.d +
      (-partF D p V M (0, 0, 1) - (partF D p V M (1, 0, 0) + partF D p V M (0, 1, 0))) * e M.s -
      -partF D p V M (0, 0, 1) * e M.b)

theorem mosOutF_line_hasDerivAt (D : DevFam) (p : Params nx) (V : Node n r → ℝ) (M : Mos n r)
    (hd : DifferentiableAt ℝ (D M.name p.T) (mosU V M)) (e : Node n r → ℝ) (u0 : ℝ) (i : Fin n) :
    HasDerivAt (fun u : ℝ => mosOutF D p (fun a => V a + (u - u0) * e a) M i)
      (mosColF D p V M e i.val) u0 := by
  set du := fitBias M.pol (e M.d) (e M.g) (e M.s) (e M.b)
  set u0' := mosU V M
  have hline : ∀ u : ℝ, mosU (fun a => V a + (u - u0) * e a) M = u0' + (u - u0) • du := by
    intro u
    simp only [mosU, u0', du, fitBias, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  have hl : HasDerivAt (fun u : ℝ => u0' + (u - u0) • du) du u0 := by
    simpa using (((hasDerivAt_id u0).sub_const u0).smul_const du).const_add u0'
  have hc := hd.hasFDerivAt.comp_hasDerivAt_of_eq u0 hl (by simp)
  have hm := (hc.const_mul (sgn M.pol)).const_mul (ind M.d i.val - ind M.s i.val)
  refine (hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)).congr_deriv ?_
  · simp only [mosOutF, mosCurF, Function.comp, hline]
  · rw [fderiv_split]
    simp only [mosColF, partF, du, u0', fitBias]
    cases M.pol <;> simp only [sgn] <;> ring

theorem mosOutF_setExt (D : DevFam) (p : Params nx) (k : Fin nx) (u : ℝ) (V : Node n r → ℝ)
    (M : Mos n r) (i : Fin n) : mosOutF D (p.setExt k u) V M i = mosOutF D p V M i := rfl

/-- The source derivative of `residualF` at `x` in closed form. -/
noncomputable def extDerF (N : Netlist n r nx) (D : DevFam) (p : Params nx) (x : Fin n → ℝ)
    (k : Fin nx) : Fin n → ℝ :=
  fun i => (N.mosList.map (fun M => mosColF D p (volt N p x) M (extW N k) i.val)).sum +
    (N.elems.map (linCol N k i.val)).sum

theorem residualF_ext_hasDerivAt (N : Netlist n r nx) (D : DevFam) (p : Params nx)
    (x : Fin n → ℝ) (k : Fin nx) (hd : DiffAtAll N D p x) :
    HasDerivAt (fun u => residualF N D (p.setExt k u) x) (extDerF N D p x k) (p.ext k) := by
  rw [hasDerivAt_pi]
  intro i
  have hV : ∀ u, volt N (p.setExt k u) x = fun a => volt N p x a + (u - p.ext k) * extW N k a :=
    fun u => funext (volt_setExt N p k u x)
  have hfun : (fun u => residualF N D (p.setExt k u) x i) = fun u =>
      (N.mosList.map (fun M => mosOutF D p
        (fun a => volt N p x a + (u - p.ext k) * extW N k a) M i)).sum +
      (N.elems.map (linOut N (p.setExt k u) (volt N (p.setExt k u) x) i)).sum := by
    funext u
    rw [residualF_split, hV u]
    rfl
  rw [hfun]
  refine HasDerivAt.add ?_ ?_
  · have : ∀ ms : List (Mos n r), (∀ M ∈ ms, M ∈ N.mosList) →
        HasDerivAt (fun u : ℝ => (ms.map (fun M => mosOutF D p
          (fun a => volt N p x a + (u - p.ext k) * extW N k a) M i)).sum)
          ((ms.map (fun M => mosColF D p (volt N p x) M (extW N k) i.val)).sum) (p.ext k) := by
      intro ms hms
      induction ms with
      | nil => simpa using hasDerivAt_const (p.ext k) (0 : ℝ)
      | cons M ms ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (mosOutF_line_hasDerivAt D p _ M (hd M (hms M (by simp))) _ _ i).add
          (ih (fun M' h' => hms M' (by simp [h'])))
    exact this _ (fun M h => h)
  · have : ∀ l : List (Elem n r nx),
        HasDerivAt (fun u : ℝ => (l.map (linOut N (p.setExt k u) (volt N (p.setExt k u) x) i)).sum)
          ((l.map (linCol N k i.val)).sum) (p.ext k) := by
      intro l
      induction l with
      | nil => simpa using hasDerivAt_const (p.ext k) (0 : ℝ)
      | cons e l ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (linOut_ext_hasDerivAt N p k x e i).add ih
    exact this _

/-- The Jacobian matrix of `residualF` at `x`. -/
noncomputable def jacF (N : Netlist n r nx) (D : DevFam) (p : Params nx) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i k => fderiv ℝ (residualF N D p) x (Pi.single k 1) i

theorem transferGainF_of_bounds (N : Netlist n r nx) (D : DevFam) (p : Params nx)
    (k : Fin nx) (x : Fin n → ℝ) (hd : DiffAtAll N D p x)
    (C Bm : Matrix (Fin n) (Fin n) ℝ) (xt w R : Fin n → ℝ) (q : ℝ) (hw : ∀ i, 0 < w i)
    (hq : q < 1) (hBq : ∀ i, (Bm *ᵥ w) i ≤ q * w i) (hself : ∀ i, R i + (Bm *ᵥ w) i ≤ w i)
    (hB : ∀ i k', |(1 - C * jacF N D p x) i k'| ≤ Bm i k')
    (hR : ∀ i, |(C *ᵥ (jacF N D p x *ᵥ xt + extDerF N D p x k)) i| ≤ R i)
    (o : Fin n) : ∃ a, TransferGainF N D p x k o a ∧ |a - xt o| ≤ w o := by
  set M := jacF N D p x
  set b := extDerF N D p x k
  obtain ⟨hU, hbd⟩ := linsolve_enclosure M C Bm (-b) xt w R q hw hq hB
    (by simpa [sub_neg_eq_add] using hR) hBq hself
  set J := fderiv ℝ (residualF N D p) x
  have hJM : ∀ z, J z = M *ᵥ z := fun z => clm_apply_eq_mulVec J z
  refine ⟨(M⁻¹ *ᵥ -b) o, ⟨J, b, M⁻¹ *ᵥ -b,
    (residualF_differentiableAt N D p x hd).hasFDerivAt,
    residualF_ext_hasDerivAt N D p x k hd, ⟨fun z z' hz => ?_, fun z => ?_⟩, ?_, rfl⟩, hbd o⟩
  · rw [hJM, hJM] at hz
    exact Matrix.mulVec_injective_iff_isUnit.mpr hU hz
  · obtain ⟨z', hz'⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hU z
    exact ⟨z', by rw [hJM, hz']⟩
  · rw [hJM, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hU), Matrix.one_mulVec]

/-- A loop gain is the transfer gain of the broken netlist's test voltage, negated. -/
theorem loopGainF_of_transfer (N : Netlist n r nx) (D : DevFam) (p : Params nx)
    (v : Fin n → ℝ) (dev : String) {g : Fin n} (hg : N.brkGate dev = some g) {a : ℝ}
    (h : TransferGainF (N.breakAt dev) D (p.snocExt (v g)) v (Fin.last nx) g a) :
    LoopGainF N D p v dev (-a) := by
  obtain ⟨J, b, x, hJ, hb, hbij, hx, ha⟩ := h
  refine ⟨g, hg, J, b, x, hJ, ?_, hbij, hx, by rw [ha]⟩
  have hfun : (fun u => residualF (N.breakAt dev) D ((p.snocExt (v g)).setExt (Fin.last nx) u)
      v) = fun vt => residualBrkF N D p dev vt v := by
    funext u; simp [residualBrkF, Params.snocExt_setExt_last]
  rw [hfun, Params.snocExt_last] at hb
  exact hb

/-! ## The broken netlist keeps names and biases -/

theorem mosU_breakAt {N : Netlist n r nx} {dev : String} {g : Fin n}
    (hb : N.brkGate dev = some g) (p : Params nx) (x : Fin n → ℝ) :
    ∀ M' ∈ (N.breakAt dev).mosList, ∃ M ∈ N.mosList, M'.name = M.name ∧
      mosU (volt (N.breakAt dev) (p.snocExt (x g)) x) M' = mosU (volt N p x) M := by
  intro M' hM'
  simp only [Netlist.mosList, Netlist.breakAt, List.filterMap_map, List.mem_filterMap,
    Function.comp, mosOf_breakGate, Option.map_eq_some_iff] at hM'
  obtain ⟨e, he, M, hM, rfl⟩ := hM'
  refine ⟨M, List.mem_filterMap.mpr ⟨e, he, hM⟩, rfl, ?_⟩
  cases e with
  | mos name m pol d g0 s b wl l =>
    simp only [mosOf, Option.some.injEq] at hM
    subst hM
    simp only [mosU]
    rw [volt_breakAt_lift, volt_breakAt_lift, volt_breakAt_lift, volt_breakAt_gate hb p x he]
  | res => simp [mosOf] at hM
  | isrc => simp [mosOf] at hM
  | cap => simp [mosOf] at hM

end NetSound.Fit
