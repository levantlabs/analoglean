import AnalogLean.Net.Dev.Semantics
import AnalogLean.Net.Dev.Contract

/-!
# Regions over a device contract: tagged residual, neighbourhood and derivative lemmas

`Region.lean` with the model's region currents (`Kt.br`) and strict guards (`Kt.guard`) in place
of `Level1T`'s: where every tagged guard holds strictly at `x`, the true residual (`residualM`)
equals the tagged residual near `x` and has its derivative (`residualM_hasFDerivAt`).
-/

namespace NetSound

open Filter Topology NetCheck Net

variable {n r nx : ℕ} {Md : DevModel} {Cd : NetCheck.Dev.DevCheck}

/-- Element current with each MOS replaced by its tagged region current. -/
noncomputable def elemOutTagM (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx)
    (V : Node n r → ℝ) (i : Fin n) (reg : Region) : Elem n r nx → ℝ
  | .mos _ _ pol d g s b wl l =>
      let I := sgn pol * Kt.br (devP Md N p pol wl l) p.T (orientedBias pol (V d) (V g) (V s) (V b)) reg
      (if d = .free i then I else 0) - (if s = .free i then I else 0)
  | .res _ a b g =>
      (if a = .free i then (g : ℝ) * (V a - V b) else 0) +
      (if b = .free i then (g : ℝ) * (V b - V a) else 0)
  | .isrc _ a b val =>
      (if a = .free i then srcVal p val else 0) - (if b = .free i then srcVal p val else 0)
  | .cap .. => 0

/-- Guard of one element (MOS: the tagged region's strict guard; otherwise `True`). -/
def elemGuardM (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx) (V : Node n r → ℝ)
    (reg : Region) : Elem n r nx → Prop
  | .mos _ _ pol d g s b wl l =>
      Kt.guard (devP Md N p pol wl l) p.T (orientedBias pol (V d) (V g) (V s) (V b)) reg
  | _ => True

/-- Residual with region currents; `regs` has one tag per MOS in netlist order. -/
noncomputable def residualTagM (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx)
    (regs : List Region) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ((N.elems.zip (expandTags N.elems regs)).map
    (fun et => elemOutTagM Kt N p (volt N p v) i et.2 et.1)).sum

/-- Every MOS satisfies the strict guard of its tag. -/
def GuardsM (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx) (regs : List Region)
    (v : Fin n → ℝ) : Prop :=
  ∀ et ∈ N.elems.zip (expandTags N.elems regs), elemGuardM Kt N p (volt N p v) et.2 et.1

theorem elem_out_eventuallyEqM (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx)
    (reg : Region) (e : Elem n r nx) (x0 : Fin n → ℝ)
    (hg : elemGuardM Kt N p (volt N p x0) reg e) :
    (fun x : Fin n → ℝ => fun i => elemOutM Md N p (volt N p x) i e) =ᶠ[𝓝 x0]
      fun x => fun i => elemOutTagM Kt N p (volt N p x) i reg e := by
  cases e with
  | mos name model pol d g s b wl l =>
    have hI := Kt.cur_eventuallyEq (devP Md N p pol wl l) pol reg p.T
      (fun x => volt N p x d) (fun x => volt N p x g) (fun x => volt N p x s)
      (fun x => volt N p x b) (volt_continuous N p d) (volt_continuous N p g)
      (volt_continuous N p s) (volt_continuous N p b) x0 hg
    filter_upwards [hI] with x hx
    funext i
    simp only [elemOutM, elemOutTagM]
    rw [hx]
  | res => exact Eventually.of_forall fun _ => rfl
  | isrc => exact Eventually.of_forall fun _ => rfl
  | cap => exact Eventually.of_forall fun _ => rfl

theorem list_out_eventuallyEqM (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx)
    (x0 : Fin n → ℝ) :
    ∀ (l : List (Elem n r nx)) (tags : List Region), tags.length = l.length →
      (∀ et ∈ l.zip tags, elemGuardM Kt N p (volt N p x0) et.2 et.1) →
      (fun x : Fin n → ℝ => fun i => (l.map (fun e => elemOutM Md N p (volt N p x) i e)).sum)
        =ᶠ[𝓝 x0] fun x => fun i =>
          ((l.zip tags).map (fun et => elemOutTagM Kt N p (volt N p x) i et.2 et.1)).sum
  | [], _, _, _ => Eventually.of_forall fun _ => by funext i; simp
  | _ :: _, [], hlen, _ => by simp at hlen
  | e :: l, t :: ts, hlen, hg => by
    have h1 := elem_out_eventuallyEqM Kt N p t e x0 (hg (e, t) (by simp))
    have h2 := list_out_eventuallyEqM Kt N p x0 l ts (by simpa using hlen)
      (fun et het => hg et (by simp [het]))
    filter_upwards [h1, h2] with x hx1 hx2
    funext i
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [congrFun hx1 i, congrFun hx2 i]

/-- Strict guards at `x` ⇒ the true residual equals the tagged residual near `x`. -/
theorem residualM_eventuallyEq (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx)
    (regs : List Region) (x : Fin n → ℝ) (hg : GuardsM Kt N p regs x) :
    residualM Md N p =ᶠ[𝓝 x] residualTagM Kt N p regs :=
  list_out_eventuallyEqM Kt N p x N.elems (expandTags N.elems regs)
    (length_expandTags N.elems regs) hg

/-- The tagged residual is differentiable everywhere. -/
theorem residualTagM_differentiable (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx)
    (regs : List Region) : Differentiable ℝ (residualTagM Kt N p regs) := by
  have hv : ∀ a : Node n r, Differentiable ℝ (fun x : Fin n → ℝ => volt N p x a) := fun a => by
    cases a with
    | gnd => exact differentiable_const _
    | rail j => exact differentiable_const _
    | free i => exact differentiable_apply i
  have hbr : ∀ (P : Md.P) (T : ℝ) (reg : Region),
      Differentiable ℝ (fun b : Env.Bias => Kt.br P T b reg) :=
    fun P T reg b => (Kt.br_deriv P T b reg).differentiableAt
  have he : ∀ (e : Elem n r nx) (reg : Region),
      Differentiable ℝ (fun x : Fin n → ℝ => fun i => elemOutTagM Kt N p (volt N p x) i reg e) := by
    intro e reg
    rw [differentiable_pi]
    intro i
    cases e with
    | mos name model pol d g s b wl l =>
      have hb : Differentiable ℝ (fun x : Fin n → ℝ =>
          orientedBias pol (volt N p x d) (volt N p x g) (volt N p x s) (volt N p x b)) := by
        have := hv d; have := hv g; have := hv s; have := hv b
        simp only [orientedBias]; fun_prop
      have hI : Differentiable ℝ (fun x : Fin n → ℝ => sgn pol * Kt.br (devP Md N p pol wl l) p.T
          (orientedBias pol (volt N p x d) (volt N p x g) (volt N p x s) (volt N p x b)) reg) :=
        ((hbr _ _ reg).comp hb).const_mul _
      simp only [elemOutTagM]
      by_cases h1 : d = .free i <;> by_cases h2 : s = .free i <;>
        (try simp only [h1, h2] at hI) <;> simp only [h1, h2, ↓reduceIte] <;> fun_prop
    | res name a b g =>
      have ha := hv a; have hb := hv b
      simp only [elemOutTagM]
      by_cases h1 : a = .free i <;> by_cases h2 : b = .free i <;>
        (try simp only [h1, h2] at ha hb) <;> simp only [h1, h2, ↓reduceIte] <;> fun_prop
    | isrc => exact differentiable_const _
    | cap => exact differentiable_const _
  have hl : ∀ lp : List (Elem n r nx × Region), Differentiable ℝ
      (fun x : Fin n → ℝ => fun i =>
        (lp.map (fun et => elemOutTagM Kt N p (volt N p x) i et.2 et.1)).sum) := by
    intro lp
    induction lp with
    | nil => simp
    | cons et lp ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (he et.1 et.2).add ih
  exact hl (N.elems.zip (expandTags N.elems regs))

/-- Where the guards hold strictly the true residual has the tagged residual's derivative. -/
theorem residualM_hasFDerivAt (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx)
    (regs : List Region) (x : Fin n → ℝ) (hg : GuardsM Kt N p regs x) :
    HasFDerivAt (residualM Md N p) (fderiv ℝ (residualTagM Kt N p regs) x) x :=
  ((residualTagM_differentiable Kt N p regs x).hasFDerivAt).congr_of_eventuallyEq
    (residualM_eventuallyEq Kt N p regs x hg)

end NetSound
