import AnalogLean.Net.Dev.FitDevice
import AnalogLean.Net.Sound.Jacobian

/-!
# The residual over a device family: split, differentiability, Jacobian in closed form

`residualF N D p` row `i` is the MOS outputs (`mosOutF`, in `mosList` order) plus the linear
elements (`linOut`, the original). Where every MOS's device function is differentiable at its
bias, the residual is differentiable (`residualF_differentiableAt`) and its Jacobian is the MOS
stamps of the family's partials (`mosJacF`) plus the resistors' (`linJac`)
(`fderiv_residualF_eq`).
-/

namespace NetSound.Fit

open NetCheck Net

variable {n r nx : ℕ}

section Split

variable (D : DevFam) (p : Params nx) (V : Node n r → ℝ)

/-- A MOS card's NMOS-normalised bias `(vgs, vds, vbs)` at terminal voltages `V`. -/
def mosU (M : Mos n r) : ℝ × ℝ × ℝ := fitBias M.pol (V M.d) (V M.g) (V M.s) (V M.b)

/-- Drain current of a MOS under the family. -/
noncomputable def mosCurF (M : Mos n r) : ℝ := sgn M.pol * D M.name p.T (mosU V M)

/-- What a MOS takes out of node `i` under the family. -/
noncomputable def mosOutF (M : Mos n r) (i : Fin n) : ℝ :=
  (ind M.d i.val - ind M.s i.val) * mosCurF D p V M

theorem elemOutF_split (N : Netlist n r nx) (i : Fin n) (e : Elem n r nx) :
    elemOutF D p V i e =
      (match mosOf e with | some M => mosOutF D p V M i | none => 0) + linOut N p V i e := by
  cases e with
  | mos name model pol d g s b wl l =>
    simp only [elemOutF, mosOf, mosOutF, linOut, mosCurF, mosU, add_zero, ite_free]
    ring
  | res => simp [mosOf, linOut, elemOutF, elemOutTag]
  | isrc => simp [mosOf, linOut, elemOutF, elemOutTag]
  | cap => simp [mosOf, linOut, elemOutF, elemOutTag]

end Split

theorem sum_mosOf {β : Type} [AddCommMonoid β] (f : Mos n r → β) :
    ∀ l : List (Elem n r nx),
      (l.map (fun e => match mosOf e with | some M => f M | none => 0)).sum =
        ((l.filterMap mosOf).map f).sum
  | [] => by simp
  | e :: l => by
    cases h : mosOf e with
    | none => simp [h, sum_mosOf f l]
    | some M => simp [h, sum_mosOf f l]

theorem residualF_split (N : Netlist n r nx) (D : DevFam) (p : Params nx) (v : Fin n → ℝ)
    (i : Fin n) :
    residualF N D p v i =
      (N.mosList.map (fun M => mosOutF D p (volt N p v) M i)).sum +
        (N.elems.map (linOut N p (volt N p v) i)).sum := by
  simp only [residualF]
  rw [List.map_congr_left (fun e _ => elemOutF_split D p (volt N p v) N i e), List.sum_map_add,
    sum_mosOf]
  rfl

/-! ## Differentiability -/

theorem volt_differentiable (N : Netlist n r nx) (p : Params nx) (a : Node n r) :
    Differentiable ℝ (fun x : Fin n → ℝ => volt N p x a) := by
  cases a with
  | gnd => exact differentiable_const _
  | rail j => exact differentiable_const _
  | free i => exact differentiable_apply i

theorem fitBias_differentiable (N : Netlist n r nx) (p : Params nx) (pol : Pol)
    (d g s b : Node n r) :
    Differentiable ℝ (fun x : Fin n → ℝ =>
      fitBias pol (volt N p x d) (volt N p x g) (volt N p x s) (volt N p x b)) := by
  have := volt_differentiable N p d; have := volt_differentiable N p g
  have := volt_differentiable N p s; have := volt_differentiable N p b
  simp only [fitBias]; fun_prop

/-- Every MOS of `N` has a device function differentiable at its bias at `x`. -/
def DiffAtAll (N : Netlist n r nx) (D : DevFam) (p : Params nx) (x : Fin n → ℝ) : Prop :=
  ∀ M ∈ N.mosList, DifferentiableAt ℝ (D M.name p.T) (mosU (volt N p x) M)

theorem elemOutF_differentiableAt (N : Netlist n r nx) (D : DevFam) (p : Params nx)
    (x : Fin n → ℝ) (e : Elem n r nx)
    (he : ∀ M, mosOf e = some M → DifferentiableAt ℝ (D M.name p.T) (mosU (volt N p x) M))
    (i : Fin n) :
    DifferentiableAt ℝ (fun y : Fin n → ℝ => elemOutF D p (volt N p y) i e) x := by
  have hv := volt_differentiable N p
  cases e with
  | mos name model pol d g s b wl l =>
    have hD := he ⟨name, pol, d, g, s, b, wl, l⟩ rfl
    have hI : DifferentiableAt ℝ (fun y : Fin n → ℝ => sgn pol * D name p.T
        (fitBias pol (volt N p y d) (volt N p y g) (volt N p y s) (volt N p y b))) x :=
      ((hD.comp x ((fitBias_differentiable N p pol d g s b) x))).const_mul _
    simp only [elemOutF]
    by_cases h1 : d = .free i <;> by_cases h2 : s = .free i <;>
      simp only [h1, h2, ↓reduceIte] <;> (try simp only [h1, h2] at hI) <;> fun_prop
  | res name a b g =>
    have ha := hv a; have hb := hv b
    simp only [elemOutF]
    by_cases h1 : a = .free i <;> by_cases h2 : b = .free i <;>
      simp only [h1, h2, ↓reduceIte] <;> fun_prop
  | isrc => exact differentiableAt_const _
  | cap => exact differentiableAt_const _

theorem residualF_differentiableAt (N : Netlist n r nx) (D : DevFam) (p : Params nx)
    (x : Fin n → ℝ) (h : DiffAtAll N D p x) : DifferentiableAt ℝ (residualF N D p) x := by
  rw [differentiableAt_pi]
  intro i
  simp only [residualF]
  have : ∀ l : List (Elem n r nx), (∀ e ∈ l, e ∈ N.elems) →
      DifferentiableAt ℝ (fun y : Fin n → ℝ =>
        (l.map (fun e => elemOutF D p (volt N p y) i e)).sum) x := by
    intro l hl
    induction l with
    | nil => simp
    | cons e l ih =>
      simp only [List.map_cons, List.sum_cons]
      refine (elemOutF_differentiableAt N D p x e (fun M hM => h M ?_) i).add
        (ih (fun e' h' => hl e' (by simp [h'])))
      exact List.mem_filterMap.mpr ⟨e, hl e (by simp), hM⟩
  exact this N.elems (fun e h => h)

/-! ## The Jacobian in closed form -/

section Deriv

variable (D : DevFam) (p : Params nx) (V : Node n r → ℝ)

/-- The family's partials at a MOS's bias, in `vgs`, `vds`, `vbs`. -/
noncomputable def partF (M : Mos n r) (e : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ (D M.name p.T) (mosU V M) e

/-- Jacobian contribution of a MOS at `(i, k)` under the family: drain row `+`, source row `−`;
columns gate `gm`, drain `gds`, source `gsb − gm − gds` with `gsb = −∂/∂vbs`. -/
noncomputable def mosJacF (M : Mos n r) (i k : ℕ) : ℝ :=
  (ind M.d i - ind M.s i) *
    (partF D p V M (1, 0, 0) * ind M.g k + partF D p V M (0, 1, 0) * ind M.d k +
      (-partF D p V M (0, 0, 1) - (partF D p V M (1, 0, 0) + partF D p V M (0, 1, 0))) *
        ind M.s k)

end Deriv

theorem fderiv_split (f : ℝ × ℝ × ℝ → ℝ) (u e : ℝ × ℝ × ℝ) :
    fderiv ℝ f u e = fderiv ℝ f u (1, 0, 0) * e.1 + fderiv ℝ f u (0, 1, 0) * e.2.1 +
      fderiv ℝ f u (0, 0, 1) * e.2.2 := by
  have he : e = e.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + e.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      e.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [he]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

theorem mosOutF_hasDerivAt (N : Netlist n r nx) (D : DevFam) (p : Params nx) (x : Fin n → ℝ)
    (k : Fin n) (M : Mos n r) (hb : M.b.idx = none)
    (hd : DifferentiableAt ℝ (D M.name p.T) (mosU (volt N p x) M)) (i : Fin n) :
    HasDerivAt (fun t : ℝ => mosOutF D p (volt N p (x + t • Pi.single k 1)) M i)
      (mosJacF D p (volt N p x) M i.val k.val) 0 := by
  set du := fitBias M.pol (ind M.d k.val) (ind M.g k.val) (ind M.s k.val) (ind M.b k.val)
  set u0 := mosU (volt N p x) M
  have hline : ∀ t : ℝ, mosU (volt N p (x + t • Pi.single k 1)) M = u0 + t • du := by
    intro t
    simp only [mosU, volt_line, u0, du, fitBias, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  have hl : HasDerivAt (fun t : ℝ => u0 + t • du) du 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const du).const_add u0
  have hc := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hm := (hc.const_mul (sgn M.pol)).const_mul (ind M.d i.val - ind M.s i.val)
  have hbk : ind M.b k.val = 0 := by simp [ind, hb]
  refine (hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [mosOutF, mosCurF, Function.comp, hline]
  · rw [fderiv_split]
    simp only [mosJacF, partF, du, u0, fitBias, hbk]
    cases M.pol <;> simp only [sgn] <;> ring

theorem residualF_line_hasDerivAt (N : Netlist n r nx) (D : DevFam) (p : Params nx)
    (x : Fin n → ℝ) (k : Fin n) (hb : ∀ M ∈ N.mosList, M.b.idx = none)
    (hd : DiffAtAll N D p x) (i : Fin n) :
    HasDerivAt (fun t : ℝ => residualF N D p (x + t • Pi.single k 1) i)
      ((N.mosList.map (fun M => mosJacF D p (volt N p x) M i.val k.val)).sum +
        (N.elems.map (linJac i.val k.val)).sum) 0 := by
  have hfun : (fun t : ℝ => residualF N D p (x + t • Pi.single k 1) i) = fun t =>
      (N.mosList.map (fun M => mosOutF D p (volt N p (x + t • Pi.single k 1)) M i)).sum +
        (N.elems.map (linOut N p (volt N p (x + t • Pi.single k 1)) i)).sum := by
    funext t; exact residualF_split N D p _ i
  rw [hfun]
  refine HasDerivAt.add ?_ ?_
  · have : ∀ ms : List (Mos n r), (∀ M ∈ ms, M ∈ N.mosList) →
        HasDerivAt (fun t : ℝ =>
          (ms.map (fun M => mosOutF D p (volt N p (x + t • Pi.single k 1)) M i)).sum)
          ((ms.map (fun M => mosJacF D p (volt N p x) M i.val k.val)).sum) 0 := by
      intro ms hms
      induction ms with
      | nil => simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      | cons M ms ih =>
        simp only [List.map_cons, List.sum_cons]
        have hM := hms M (by simp)
        exact (mosOutF_hasDerivAt N D p x k M (hb M hM) (hd M hM) i).add
          (ih (fun M' h' => hms M' (by simp [h'])))
    exact this _ (fun M h => h)
  · have : ∀ l : List (Elem n r nx),
        HasDerivAt (fun t : ℝ => (l.map (linOut N p (volt N p (x + t • Pi.single k 1)) i)).sum)
          ((l.map (linJac i.val k.val)).sum) 0 := by
      intro l
      induction l with
      | nil => simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      | cons e l ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (linOut_hasDerivAt N p x k e i).add ih
    exact this _

/-- The Jacobian of `residualF` in closed form where every device function is differentiable. -/
theorem fderiv_residualF_eq (N : Netlist n r nx) (D : DevFam) (p : Params nx) (x : Fin n → ℝ)
    (hb : ∀ M ∈ N.mosList, M.b.idx = none) (hd : DiffAtAll N D p x) (i k : Fin n) :
    fderiv ℝ (residualF N D p) x (Pi.single k 1) i =
      (N.mosList.map (fun M => mosJacF D p (volt N p x) M i.val k.val)).sum +
        (N.elems.map (linJac i.val k.val)).sum := by
  have hF := (residualF_differentiableAt N D p x hd).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => x + t • (Pi.single k 1 : Fin n → ℝ)) (Pi.single k 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k 1 : Fin n → ℝ)).const_add x
  have hc := hF.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact ((hasDerivAt_pi.mp hc) i).unique (residualF_line_hasDerivAt N D p x k hb hd i)

end NetSound.Fit
