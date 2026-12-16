import AnalogLean.Net.Dev.BranchX
import AnalogLean.Net.Dev.Region
import AnalogLean.Net.Dev.Jacobian

/-!
# The residual with extra branches: derivative (spec §16.4, §17)

The X residual is its element part plus the branch sum `brSum` (the element part with offsets:
`OffsetX.lean`). The branch sum is differentiable wherever every diode's `φ` is
below the `exp` clamp (128), with the conductance stamps' values as its partials
(`fderiv_brSum_apply`). Proof side only.
-/

namespace NetSound

open NetCheck Net Filter Topology

variable {n r nx : ℕ}

/-- The branch sum of row `i` with the Shockley law (spec §16.4, §17.3). -/
noncomputable def brSum (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ((brList Net.Dev.Shockley.model N).map (brOut p (volt N p v) i)).sum

/-! ## The clamped exponential below its clamp -/

theorem expC_eq {x : ℝ} (hx : x ≤ 128) : UFun.eval .exp x = Real.exp x := by
  simp [UFun.eval, min_eq_left hx]

theorem expC_hasDerivAt {x : ℝ} (hx : x < 128) : HasDerivAt (UFun.eval .exp) (Real.exp x) x := by
  have hev : (fun y => Real.exp y) =ᶠ[𝓝 x] UFun.eval .exp := by
    filter_upwards [eventually_lt_nhds hx] with y hy
    exact (expC_eq hy.le).symm
  exact (Real.hasDerivAt_exp x).congr_of_eventuallyEq hev.symm

/-! ## Branch voltages along a coordinate line -/

/-- One branch's term of row `i` along the line `x + t·e_k`, for a law with slope `s` at the
branch voltage of `x`. -/
theorem brOut_line_hasDerivAt (N : Netlist n r nx) (p : Params nx) (x : Fin n → ℝ) (k i : Fin n)
    (a b : Node n r) (f : Params nx → ℝ → ℝ) {s : ℝ}
    (hf : HasDerivAt (f p) s (volt N p x a - volt N p x b)) :
    HasDerivAt (fun t : ℝ => brOut p (volt N p (x + t • Pi.single k 1)) i (a, b, f))
      ((ind a i.val - ind b i.val) * (ind a k.val - ind b k.val) * s) 0 := by
  have e : (fun t : ℝ => brOut p (volt N p (x + t • Pi.single k 1)) i (a, b, f)) =
      fun t => (ind a i.val - ind b i.val) *
        f p ((volt N p x a - volt N p x b) + t * (ind a k.val - ind b k.val)) := by
    funext t
    rw [brOut_eq_ind, volt_line, volt_line]
    congr 2; ring
  rw [e]
  have hu : HasDerivAt (fun t : ℝ => (volt N p x a - volt N p x b) + t * (ind a k.val - ind b k.val))
      (ind a k.val - ind b k.val) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ind a k.val - ind b k.val)).const_add
      (volt N p x a - volt N p x b)
  have hf' : HasDerivAt (f p) s ((volt N p x a - volt N p x b) + 0 * (ind a k.val - ind b k.val)) := by
    simpa using hf
  exact ((hf'.comp (0 : ℝ) hu).const_mul (ind a i.val - ind b i.val)).congr_deriv (by ring)

/-- `φ` of diode `d` at node voltages `x` is below the `exp` clamp. -/
def DioBelow (N : Netlist n r nx) (p : Params nx) (x : Fin n → ℝ) (d : Dio n r nx) : Prop :=
  Net.Dev.Shockley.psi (dioRec N p d) p.T +
    (dioRec N p d).c * (volt N p x d.a - volt N p x d.b) * UFun.eval (.recip 0) p.T < 128

theorem dio_hasDerivAt (N : Netlist n r nx) (p : Params nx) (x : Fin n → ℝ) (d : Dio n r nx)
    (h : DioBelow N p x d) :
    HasDerivAt (fun u => Net.Dev.Shockley.cur (dioRec N p d) p.T u) (dioSlope N p x d)
      (volt N p x d.a - volt N p x d.b) := by
  have hφ : HasDerivAt (fun u => Net.Dev.Shockley.psi (dioRec N p d) p.T +
      (dioRec N p d).c * u * UFun.eval (.recip 0) p.T)
      ((dioRec N p d).c * UFun.eval (.recip 0) p.T) (volt N p x d.a - volt N p x d.b) := by
    simpa using (((hasDerivAt_id (volt N p x d.a - volt N p x d.b)).const_mul
      (dioRec N p d).c).mul_const (UFun.eval (.recip 0) p.T)).const_add
      (Net.Dev.Shockley.psi (dioRec N p d) p.T)
  have h' : Net.Dev.Shockley.psi (dioRec N p d) p.T +
      (dioRec N p d).c * (volt N p x d.a - volt N p x d.b) * UFun.eval (.recip 0) p.T < 128 := h
  have hexp := hφ.exp
  have hev : (fun u => UFun.eval .exp (Net.Dev.Shockley.psi (dioRec N p d) p.T +
      (dioRec N p d).c * u * UFun.eval (.recip 0) p.T)) =ᶠ[𝓝 (volt N p x d.a - volt N p x d.b)]
      (fun u => Real.exp (Net.Dev.Shockley.psi (dioRec N p d) p.T +
      (dioRec N p d).c * u * UFun.eval (.recip 0) p.T)) := by
    filter_upwards [hφ.continuousAt.eventually (eventually_lt_nhds h')] with u hu
    exact expC_eq hu.le
  have he2 := (hexp.congr_of_eventuallyEq hev).sub_const
    (UFun.eval .exp (Net.Dev.Shockley.psi (dioRec N p d) p.T))
  have hd : Real.exp (Net.Dev.Shockley.psi (dioRec N p d) p.T +
      (dioRec N p d).c * (volt N p x d.a - volt N p x d.b) * UFun.eval (.recip 0) p.T) *
      ((dioRec N p d).c * UFun.eval (.recip 0) p.T) = dioSlope N p x d := by
    unfold dioSlope
    rw [expC_eq h.le]
    ring
  rw [← hd]
  exact he2

/-! ## The branch sum's derivative -/

/-- The branch Jacobian entry `(i, k)`: each branch's `(ind a i − ind b i)·(ind a k − ind b k)`
times its slope (the ranged resistor's conductance, the diode's `dioSlope`). -/
noncomputable def brJacX (N : Netlist n r nx) (p : Params nx) (x : Fin n → ℝ) (i k : Fin n) : ℝ :=
  (N.resx.map fun r =>
      (ind r.a i.val - ind r.b i.val) * (ind r.a k.val - ind r.b k.val) * r.g.eval p).sum +
    (N.diodes.map fun d =>
      (ind d.a i.val - ind d.b i.val) * (ind d.a k.val - ind d.b k.val) * dioSlope N p x d).sum

theorem brSum_append (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (i : Fin n) :
    brSum N p v i =
      ((N.resx.map fun x => ((x.a, x.b, fun p u => x.g.eval p * u) :
          Node n r × Node n r × (Params nx → ℝ → ℝ))).map (brOut p (volt N p v) i)).sum +
      ((N.diodes.map fun d => ((d.a, d.b, fun p u => Net.Dev.Shockley.cur (dioRec N p d) p.T u) :
          Node n r × Node n r × (Params nx → ℝ → ℝ))).map (brOut p (volt N p v) i)).sum := by
  simp only [brSum, brList, List.map_append, List.sum_append]
  rfl

theorem brSum_line_hasDerivAt (N : Netlist n r nx) (p : Params nx) (x : Fin n → ℝ) (k i : Fin n)
    (hd : ∀ d ∈ N.diodes, DioBelow N p x d) :
    HasDerivAt (fun t : ℝ => brSum N p (x + t • Pi.single k 1) i) (brJacX N p x i k) 0 := by
  simp only [brSum_append, brJacX]
  refine HasDerivAt.add ?_ ?_
  · induction N.resx with
    | nil => simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons]
      refine HasDerivAt.add ?_ ih
      exact brOut_line_hasDerivAt N p x k i r.a r.b _
        (by simpa using (hasDerivAt_id (volt N p x r.a - volt N p x r.b)).const_mul (r.g.eval p))
  · have : ∀ ds : List (Dio n r nx), (∀ d ∈ ds, DioBelow N p x d) →
        HasDerivAt (fun t : ℝ => ((ds.map fun d => ((d.a, d.b, fun p u =>
          Net.Dev.Shockley.cur (dioRec N p d) p.T u) :
            Node n r × Node n r × (Params nx → ℝ → ℝ))).map
            (brOut p (volt N p (x + t • Pi.single k 1)) i)).sum)
          ((ds.map fun d => (ind d.a i.val - ind d.b i.val) * (ind d.a k.val - ind d.b k.val) *
            dioSlope N p x d).sum) 0 := by
      intro ds hds
      induction ds with
      | nil => simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      | cons d ds ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (brOut_line_hasDerivAt N p x k i d.a d.b _
          (dio_hasDerivAt N p x d (hds d (by simp)))).add (ih fun d' h => hds d' (by simp [h]))
    exact this N.diodes hd

theorem volt_differentiable (N : Netlist n r nx) (p : Params nx) (a : Node n r) :
    Differentiable ℝ (fun x : Fin n → ℝ => volt N p x a) := by
  cases a with
  | gnd => exact differentiable_const _
  | rail j => exact differentiable_const _
  | free i => exact differentiable_apply i

theorem brOut_differentiableAt (N : Netlist n r nx) (p : Params nx) (x : Fin n → ℝ) (i : Fin n)
    (a b : Node n r) (f : Params nx → ℝ → ℝ)
    (hf : DifferentiableAt ℝ (f p) (volt N p x a - volt N p x b)) :
    DifferentiableAt ℝ (fun v : Fin n → ℝ => brOut p (volt N p v) i (a, b, f)) x := by
  have e : (fun v : Fin n → ℝ => brOut p (volt N p v) i (a, b, f)) =
      fun v => (ind a i.val - ind b i.val) * f p (volt N p v a - volt N p v b) := by
    funext v; exact brOut_eq_ind p _ i a b f
  rw [e]
  have hu : DifferentiableAt ℝ (fun v : Fin n → ℝ => volt N p v a - volt N p v b) x :=
    ((volt_differentiable N p a) x).sub ((volt_differentiable N p b) x)
  exact (hf.comp x hu).const_mul _

theorem brSum_differentiableAt (N : Netlist n r nx) (p : Params nx) (x : Fin n → ℝ)
    (hd : ∀ d ∈ N.diodes, DioBelow N p x d) : DifferentiableAt ℝ (brSum N p) x := by
  rw [differentiableAt_pi]
  intro i
  have e : (fun v => brSum N p v i) = fun v =>
      ((N.resx.map fun x => ((x.a, x.b, fun p u => x.g.eval p * u) :
          Node n r × Node n r × (Params nx → ℝ → ℝ))).map (brOut p (volt N p v) i)).sum +
      ((N.diodes.map fun d => ((d.a, d.b, fun p u => Net.Dev.Shockley.cur (dioRec N p d) p.T u) :
          Node n r × Node n r × (Params nx → ℝ → ℝ))).map (brOut p (volt N p v) i)).sum := by
    funext v; exact brSum_append N p v i
  show DifferentiableAt ℝ (fun v => brSum N p v i) x
  rw [e]
  refine DifferentiableAt.add ?_ ?_
  · induction N.resx with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons]
      exact (brOut_differentiableAt N p x i r.a r.b _
        ((differentiableAt_id).const_mul (r.g.eval p))).add ih
  · have : ∀ ds : List (Dio n r nx), (∀ d ∈ ds, DioBelow N p x d) →
        DifferentiableAt ℝ (fun v : Fin n → ℝ => ((ds.map fun d => ((d.a, d.b, fun p u =>
          Net.Dev.Shockley.cur (dioRec N p d) p.T u) :
            Node n r × Node n r × (Params nx → ℝ → ℝ))).map (brOut p (volt N p v) i)).sum) x := by
      intro ds hds
      induction ds with
      | nil => simp
      | cons d ds ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (brOut_differentiableAt N p x i d.a d.b _
          (dio_hasDerivAt N p x d (hds d (by simp))).differentiableAt).add
          (ih fun d' h => hds d' (by simp [h]))
    exact this N.diodes hd

/-- The branch sum's partials are the branch Jacobian. -/
theorem fderiv_brSum_apply (N : Netlist n r nx) (p : Params nx) (x : Fin n → ℝ) (k i : Fin n)
    (hd : ∀ d ∈ N.diodes, DioBelow N p x d) :
    fderiv ℝ (brSum N p) x (Pi.single k 1) i = brJacX N p x i k := by
  have hF := (brSum_differentiableAt N p x hd).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => x + t • (Pi.single k 1 : Fin n → ℝ)) (Pi.single k 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k 1 : Fin n → ℝ)).const_add x
  have hc := hF.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact ((hasDerivAt_pi.mp hc) i).unique (brSum_line_hasDerivAt N p x k i hd)

end NetSound
