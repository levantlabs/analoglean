import AnalogLean.Net.Dev.GainSem
import AnalogLean.Net.Dev.Theorems
import AnalogLean.Net.Dev.Jacobian
import AnalogLean.Net.Sound.GainForms

/-!
# Gain over a device contract: derivatives in a source, the broken netlist, the leaf contract

`Gain.lean` and the first half of `Sound/GainForms.lean` with the contract's region current
and partials. An external parameter that is not a ranged `λ0` or a model parameter (`ExtFree`; the gain
checker requires it of a transfer source, and the test voltage of a broken netlist is one) does
not change any device's model record (`devP_setExt`), so only the terminal voltages move.
-/

namespace NetSound

open NetCheck Net Filter Topology Matrix NetCheck.Dev

variable {n r nx : ℕ} {Md : DevModel} {Cd : DevCheck}

/-! ## A source that is not a ranged `λ0` or a model parameter does not change the model records -/

/-- External parameter `k` is neither a ranged `λ0` (`lamExt`) nor one of the model parameters
that `Md` reads (the first `Md.nq` of each polarity's list). -/
def ExtFree (Md : DevModel) (N : Netlist n r nx) (k : ℕ) : Prop :=
  lamExt N k = false ∧ ∀ pol : Pol, ∀ s ∈ (N.model pol).take Md.nq, s.isExt k = false

/-- The checker's conditions (`lamExt`, `Dev.modelFree` of the record) give `ExtFree`. -/
theorem extFree_of (Kt : Contract Md Cd) {N : Netlist n r nx} {k : ℕ} (hl : lamExt N k = false)
    (hm : Dev.modelFree Cd N k = true) : ExtFree Md N k := by
  refine ⟨hl, fun pol s hs => ?_⟩
  simp only [Dev.modelFree, List.all_eq_true, List.mem_append, Bool.not_eq_eq_eq_not,
    Bool.not_true, Kt.nq_eq] at hm
  cases pol
  · exact hm s (Or.inl hs)
  · exact hm s (Or.inr hs)

theorem devP_setExt {N : Netlist n r nx} {k : Fin nx} (hk : ExtFree Md N k.val)
    (p : Params nx) (u : ℝ) (pol : Pol) (wl l : ℚ) :
    devP Md N (p.setExt k u) pol wl l = devP Md N p pol wl l := by
  have h : (N.tech pol).lambda0.isExt k.val = false := by
    have hk1 := hk.1
    simp only [lamExt, Bool.or_eq_false_iff] at hk1
    cases pol
    · exact hk1.1
    · exact hk1.2
  have hm : ((N.model pol).take Md.nq).map (srcVal (p.setExt k u)) =
      ((N.model pol).take Md.nq).map (srcVal p) :=
    List.map_congr_left fun s hs => srcVal_setExt_of_isExt p k u s (hk.2 pol s hs)
  simp only [devP, techVals, srcVal_setExt_of_isExt p k u _ h, hm]
  rfl

theorem devP_breakAt (N : Netlist n r nx) (dev : String) (p : Params nx) (vt : ℝ) (pol : Pol)
    (wl l : ℚ) : devP Md (N.breakAt dev) (p.snocExt vt) pol wl l = devP Md N p pol wl l := by
  cases pol <;>
    simp only [devP, techVals, Netlist.tech, Netlist.model, Netlist.breakAt, Tech.liftExt,
      srcVal_liftExt, List.map_take, List.map_map, Function.comp_def] <;> rfl

/-- The test voltage of a broken netlist (its last external parameter) is free. -/
theorem extFree_breakAt_last (N : Netlist n r nx) (dev : String) :
    ExtFree Md (N.breakAt dev) (Fin.last nx).val := by
  refine ⟨lamExt_breakAt_last N dev, fun pol s hs => ?_⟩
  have h : ∀ s : SrcVal nx, s.liftExt.isExt nx = false := by
    intro s
    cases s with
    | const c => rfl
    | ext k => simp [SrcVal.liftExt, SrcVal.isExt, Nat.ne_of_lt k.isLt]
  have hs' : s ∈ ((N.model pol).map SrcVal.liftExt).take Md.nq := by
    cases pol <;> simpa [Netlist.model, Netlist.breakAt] using hs
  rw [← List.map_take] at hs'
  obtain ⟨s0, -, rfl⟩ := List.mem_map.1 hs'
  exact h s0

section Ext

variable (Kt : Contract Md Cd)

theorem mosOutM_setExt {N : Netlist n r nx} {k : Fin nx} (hk : ExtFree Md N k.val)
    (p : Params nx) (u : ℝ) (V : Node n r → ℝ) (M : Mos n r) (tag : Region) (i : Fin n) :
    mosOutM Kt N (p.setExt k u) V M tag i = mosOutM Kt N p V M tag i := by
  simp only [mosOutM, mosCurM, devP_setExt hk, Params.setExt_T]

/-- Column contribution of a MOS at row `i` for terminal weights `e` under the contract. -/
noncomputable def mosColM (N : Netlist n r nx) (p : Params nx) (V : Node n r → ℝ) (M : Mos n r)
    (tag : Region) (e : Node n r → ℝ) (i : ℕ) : ℝ :=
  (ind M.d i - ind M.s i) *
    (Kt.gm (devP Md N p M.pol M.wl M.l) p.T (mosBias M V) tag * e M.g +
      Kt.gds (devP Md N p M.pol M.wl M.l) p.T (mosBias M V) tag * e M.d +
      (Kt.gsb (devP Md N p M.pol M.wl M.l) p.T (mosBias M V) tag -
        (Kt.gm (devP Md N p M.pol M.wl M.l) p.T (mosBias M V) tag +
          Kt.gds (devP Md N p M.pol M.wl M.l) p.T (mosBias M V) tag)) * e M.s -
      Kt.gsb (devP Md N p M.pol M.wl M.l) p.T (mosBias M V) tag * e M.b)

theorem mosColM_cutoff (N : Netlist n r nx) (p : Params nx) (V : Node n r → ℝ) (M : Mos n r)
    (e : Node n r → ℝ) (i : ℕ) : mosColM Kt N p V M .cutoff e i = 0 := by
  simp [mosColM, Kt.gm_cutoff, Kt.gds_cutoff, Kt.gsb_cutoff]

theorem mosOutM_line_hasDerivAt (N : Netlist n r nx) (p : Params nx) (V : Node n r → ℝ)
    (M : Mos n r) (tag : Region) (e : Node n r → ℝ) (u0 : ℝ) (i : Fin n) :
    HasDerivAt (fun u : ℝ => mosOutM Kt N p (fun a => V a + (u - u0) * e a) M tag i)
      (mosColM Kt N p V M tag e i.val) u0 := by
  set ub := orientedBias M.pol (e M.d) (e M.g) (e M.s) (e M.b)
  set β0 := mosBias M V
  have hline : ∀ u : ℝ, mosBias M (fun a => V a + (u - u0) * e a) = β0 + (u - u0) • ub := by
    intro u
    exact orientedBias_line _ _ _ _ _ _ _ _ _ (u - u0)
  have hl : HasDerivAt (fun u : ℝ => β0 + (u - u0) • ub) ub u0 := by
    simpa using (((hasDerivAt_id u0).sub_const u0).smul_const ub).const_add β0
  have hc := (Kt.br_deriv (devP Md N p M.pol M.wl M.l) p.T β0 tag).comp_hasDerivAt_of_eq u0 hl
    (by simp)
  have hm := (hc.const_mul (sgn M.pol)).const_mul (ind M.d i.val - ind M.s i.val)
  refine (hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)).congr_deriv ?_
  · simp only [mosOutM, mosCurM, Function.comp, hline]
  · simp only [biasDeriv_apply, ub, β0, orientedBias, mosColM]
    cases M.pol <;> simp only [sgn] <;> ring

theorem elemOutTagM_ext_hasDerivAt (N : Netlist n r nx) (p : Params nx) (k : Fin nx)
    (hk : ExtFree Md N k.val) (x : Fin n → ℝ) (e : Elem n r nx) (tag : Region) (i : Fin n) :
    HasDerivAt (fun u : ℝ => elemOutTagM Kt N (p.setExt k u) (volt N (p.setExt k u) x) i tag e)
      ((match mosOf e with
        | some M => mosColM Kt N p (volt N p x) M tag (extW N k) i.val
        | none => 0) + linCol N k i.val e) (p.ext k) := by
  have hl := linOut_ext_hasDerivAt N p k x e i
  have hV : ∀ u, volt N (p.setExt k u) x = fun a => volt N p x a + (u - p.ext k) * extW N k a :=
    fun u => funext (volt_setExt N p k u x)
  simp only [elemOutTagM_split]
  cases hm : mosOf e with
  | none => simpa using hl
  | some M =>
    refine HasDerivAt.add ?_ hl
    have h := mosOutM_line_hasDerivAt Kt N p (volt N p x) M tag (extW N k) (p.ext k) i
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
    show mosOutM Kt N (p.setExt k u) (volt N (p.setExt k u) x) M tag i = _
    rw [mosOutM_setExt Kt hk, hV]

/-- The derivative of the tagged residual at `x` in external parameter `k`. -/
noncomputable def extDerM {r' nx' : ℕ} (N : Netlist n r' nx') (p : Params nx') (regs : List Region)
    (x : Fin n → ℝ) (k : Fin nx') : Fin n → ℝ :=
  deriv (fun u => residualTagM Kt N (p.setExt k u) regs x) (p.ext k)

theorem residualTagM_ext_hasDerivAt (N : Netlist n r nx) (p : Params nx) (regs : List Region)
    (x : Fin n → ℝ) (k : Fin nx) (hk : ExtFree Md N k.val) :
    HasDerivAt (fun u : ℝ => residualTagM Kt N (p.setExt k u) regs x)
      (fun i' : Fin n => ((N.elems.zip (expandTags N.elems regs)).map (fun et =>
        (match mosOf et.1 with
          | some M => mosColM Kt N p (volt N p x) M et.2 (extW N k) i'.val
          | none => 0) + linCol N k i'.val et.1)).sum) (p.ext k) := by
  rw [hasDerivAt_pi]
  intro i'
  simp only [residualTagM]
  induction (N.elems.zip (expandTags N.elems regs)) with
  | nil => simpa using hasDerivAt_const (p.ext k) (0 : ℝ)
  | cons et l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (elemOutTagM_ext_hasDerivAt Kt N p k hk x et.1 et.2 i').add ih

/-- The source column in closed form under the contract. -/
theorem extDerM_eq (N : Netlist n r nx) (p : Params nx) (regs : List Region) (x : Fin n → ℝ)
    (k : Fin nx) (hk : ExtFree Md N k.val) (i : Fin n) :
    extDerM Kt N p regs x k i =
      ((N.mosList.zip regs).map (fun Mt =>
        mosColM Kt N p (volt N p x) Mt.1 Mt.2 (extW N k) i.val)).sum +
        (N.elems.map (linCol N k i.val)).sum := by
  have hd : extDerM Kt N p regs x k = _ := (residualTagM_ext_hasDerivAt Kt N p regs x k hk).deriv
  rw [hd]
  simp only [List.sum_map_add]
  congr 1
  · exact sum_zip_expandTags _ (fun M t => mosColM Kt N p (volt N p x) M t (extW N k) i.val)
      (fun _ _ => rfl) (fun M => mosColM_cutoff Kt N p _ M _ _) N.elems regs
  · have h := List.map_fst_zip (l₁ := N.elems) (l₂ := expandTags N.elems regs)
      (by rw [length_expandTags])
    conv_rhs => rw [← h]
    rw [List.map_map]; rfl

theorem elem_out_ext_eventuallyEqM (N : Netlist n r nx) (p : Params nx) (k : Fin nx)
    (hk : ExtFree Md N k.val) (x : Fin n → ℝ) (reg : Region) (e : Elem n r nx)
    (hg : elemGuardM Kt N p (volt N p x) reg e) :
    (fun u => fun i => elemOutM Md N (p.setExt k u) (volt N (p.setExt k u) x) i e) =ᶠ[𝓝 (p.ext k)]
      fun u => fun i => elemOutTagM Kt N (p.setExt k u) (volt N (p.setExt k u) x) i reg e := by
  have hc : ∀ a : Node n r, Continuous fun u => volt N (p.setExt k u) x a :=
    fun a => (differentiable_of_affine (volt_setExt_affine N p k x a)).continuous
  cases e with
  | mos name model pol d g s b wl l =>
    have hI := Kt.cur_eventuallyEq (devP Md N p pol wl l) pol reg p.T
      (fun u => volt N (p.setExt k u) x d) (fun u => volt N (p.setExt k u) x g)
      (fun u => volt N (p.setExt k u) x s) (fun u => volt N (p.setExt k u) x b)
      (hc d) (hc g) (hc s) (hc b) (p.ext k) (by simpa [elemGuardM] using hg)
    filter_upwards [hI] with u hu
    funext i
    simp only [elemOutM, elemOutTagM, Params.setExt_T, devP_setExt hk]
    rw [hu]
  | res => exact Eventually.of_forall fun _ => rfl
  | isrc => exact Eventually.of_forall fun _ => rfl
  | cap => exact Eventually.of_forall fun _ => rfl

theorem list_out_ext_eventuallyEqM (N : Netlist n r nx) (p : Params nx) (k : Fin nx)
    (hk : ExtFree Md N k.val) (x : Fin n → ℝ) :
    ∀ (l : List (Elem n r nx)) (tags : List Region), tags.length = l.length →
      (∀ et ∈ l.zip tags, elemGuardM Kt N p (volt N p x) et.2 et.1) →
      (fun u => fun i => (l.map (fun e => elemOutM Md N (p.setExt k u) (volt N (p.setExt k u) x)
        i e)).sum) =ᶠ[𝓝 (p.ext k)] fun u => fun i =>
          ((l.zip tags).map (fun et => elemOutTagM Kt N (p.setExt k u)
            (volt N (p.setExt k u) x) i et.2 et.1)).sum
  | [], _, _, _ => Eventually.of_forall fun _ => by funext i; simp
  | _ :: _, [], hlen, _ => by simp at hlen
  | e :: l, t :: ts, hlen, hg => by
    have h1 := elem_out_ext_eventuallyEqM Kt N p k hk x t e (hg (e, t) (by simp))
    have h2 := list_out_ext_eventuallyEqM N p k hk x l ts (by simpa using hlen)
      (fun et het => hg et (by simp [het]))
    filter_upwards [h1, h2] with u hu1 hu2
    funext i
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [congrFun hu1 i, congrFun hu2 i]

/-- Where the strict guards hold, the true residual has the tagged residual's derivative in a
source that is not a ranged `λ0`. -/
theorem residualM_ext_hasDerivAt (N : Netlist n r nx) (p : Params nx) (regs : List Region)
    (k : Fin nx) (hk : ExtFree Md N k.val) (x : Fin n → ℝ) (hg : GuardsM Kt N p regs x) :
    HasDerivAt (fun u => residualM Md N (p.setExt k u) x) (extDerM Kt N p regs x k) (p.ext k) := by
  have h := residualTagM_ext_hasDerivAt Kt N p regs x k hk
  rw [extDerM, h.deriv]
  exact h.congr_of_eventuallyEq (list_out_ext_eventuallyEqM Kt N p k hk x N.elems
    (expandTags N.elems regs) (length_expandTags N.elems regs) hg)

end Ext

/-! ## The broken netlist -/

section Broken

variable (Kt : Contract Md Cd)

theorem guardsM_breakAt {N : Netlist n r nx} {dev : String} {g : Fin n}
    (hb : N.brkGate dev = some g) (p : Params nx) (regs : List Region) (v : Fin n → ℝ)
    (hG : GuardsM Kt N p regs v) : GuardsM Kt (N.breakAt dev) (p.snocExt (v g)) regs v := by
  intro et het
  simp only [Netlist.breakAt, expandTags_breakAt, List.zip_map_left, List.mem_map] at het
  obtain ⟨⟨e, t⟩, het', rfl⟩ := het
  have hg := hG (e, t) het'
  have hmem : e ∈ N.elems := List.of_mem_zip het' |>.1
  cases e with
  | mos name m pol d g0 s b wl l =>
    simp only [Prod.map, id, Elem.breakGate, elemGuardM] at hg ⊢
    rw [devP_breakAt, Params.snocExt_T, volt_breakAt_lift, volt_breakAt_lift,
      volt_breakAt_lift]
    rw [volt_breakAt_gate hb p v hmem]; exact hg
  | res => trivial
  | isrc => trivial
  | cap => trivial

theorem residualTagM_breakAt {N : Netlist n r nx} {dev : String} {g : Fin n}
    (hb : N.brkGate dev = some g) (p : Params nx) (regs : List Region) (v : Fin n → ℝ) :
    residualTagM Kt (N.breakAt dev) (p.snocExt (v g)) regs v = residualTagM Kt N p regs v := by
  funext i
  have hel : (N.breakAt dev).elems = N.elems.map (Elem.breakGate dev) := rfl
  simp only [residualTagM]
  rw [hel, expandTags_breakAt, List.zip_map_left, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨e, t⟩ het
  have hmem : e ∈ N.elems := (List.of_mem_zip het).1
  cases e with
  | mos name m pol d g0 s b wl l =>
    simp only [Function.comp, Prod.map, id, Elem.breakGate, elemOutTagM, liftRail_eq_free,
      devP_breakAt, Params.snocExt_T, volt_breakAt_lift]
    rw [volt_breakAt_gate hb p v hmem]
  | res name a b c =>
    simp only [Function.comp, Prod.map, id, Elem.breakGate, elemOutTagM, liftRail_eq_free,
      volt_breakAt_lift]
  | isrc name a b val =>
    simp only [Function.comp, Prod.map, id, Elem.breakGate, elemOutTagM, liftRail_eq_free,
      srcVal_liftExt]
  | cap => rfl

/-- The tagged residual is jointly differentiable along a family of parameter points that keeps
every model record and the temperature fixed. -/
theorem residualTagM_family_differentiable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r' nx' : ℕ} (N₀ : Netlist n r' nx') (π : E → Params nx')
    (regs : List Region) (X : E → Fin n → ℝ) (P0 : Pol → ℚ → ℚ → Md.P) (T0 : ℝ)
    (hP : ∀ z pol wl l, devP Md N₀ (π z) pol wl l = P0 pol wl l) (hT : ∀ z, (π z).T = T0)
    (hε : Differentiable ℝ fun z => (π z).ext) (hX : Differentiable ℝ X) :
    Differentiable ℝ (fun z => residualTagM Kt N₀ (π z) regs (X z)) := by
  have hsv : ∀ sv : SrcVal nx', Differentiable ℝ (fun z => srcVal (π z) sv) := by
    intro sv
    cases sv with
    | const c => exact differentiable_const _
    | ext k => exact (differentiable_apply k).comp hε
  have hv : ∀ a : Node n r', Differentiable ℝ (fun z => volt N₀ (π z) (X z) a) := by
    intro a
    cases a with
    | gnd => exact differentiable_const _
    | rail j => exact hsv _
    | free i => exact (differentiable_apply i).comp hX
  have hbr : ∀ (P : Md.P) (T : ℝ) (reg : Region),
      Differentiable ℝ (fun b : Env.Bias => Kt.br P T b reg) :=
    fun P T reg b => (Kt.br_deriv P T b reg).differentiableAt
  have he : ∀ (e : Elem n r' nx') (reg : Region),
      Differentiable ℝ (fun z => fun i => elemOutTagM Kt N₀ (π z) (volt N₀ (π z) (X z)) i reg e) := by
    intro e reg
    rw [differentiable_pi]
    intro i
    cases e with
    | mos name model pol d g s b wl l =>
      have hb : Differentiable ℝ (fun z =>
          orientedBias pol (volt N₀ (π z) (X z) d) (volt N₀ (π z) (X z) g)
            (volt N₀ (π z) (X z) s) (volt N₀ (π z) (X z) b)) := by
        have := hv d; have := hv g; have := hv s; have := hv b
        simp only [orientedBias]; fun_prop
      have hI : Differentiable ℝ (fun z => sgn pol * Kt.br (devP Md N₀ (π z) pol wl l) (π z).T
          (orientedBias pol (volt N₀ (π z) (X z) d) (volt N₀ (π z) (X z) g)
            (volt N₀ (π z) (X z) s) (volt N₀ (π z) (X z) b)) reg) := by
        simp only [hP, hT]
        exact ((hbr _ _ reg).comp hb).const_mul _
      simp only [elemOutTagM]
      by_cases h1 : d = .free i <;> by_cases h2 : s = .free i <;>
        (try simp only [h1, h2] at hI) <;> simp only [h1, h2, ↓reduceIte] <;> fun_prop
    | res name a b g =>
      have ha := hv a; have hb := hv b
      simp only [elemOutTagM]
      by_cases h1 : a = .free i <;> by_cases h2 : b = .free i <;>
        (try simp only [h1, h2] at ha hb) <;> simp only [h1, h2, ↓reduceIte] <;> fun_prop
    | isrc name a b val =>
      have hs := hsv val
      simp only [elemOutTagM]
      by_cases h1 : a = .free i <;> by_cases h2 : b = .free i <;>
        simp only [h1, h2, ↓reduceIte] <;> fun_prop
    | cap => exact differentiable_const _
  have hl : ∀ lp : List (Elem n r' nx' × Region), Differentiable ℝ
      (fun z => fun i =>
        (lp.map (fun et => elemOutTagM Kt N₀ (π z) (volt N₀ (π z) (X z)) i et.2 et.1)).sum) := by
    intro lp
    induction lp with
    | nil => simp
    | cons et lp ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (he et.1 et.2).add ih
  exact hl (N₀.elems.zip (expandTags N₀.elems regs))

/-- The Jacobian matrix of the tagged residual at `x` under the contract. -/
noncomputable def jacMM {r' nx' : ℕ} (N : Netlist n r' nx') (p : Params nx') (regs : List Region)
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k => fderiv ℝ (residualTagM Kt N p regs) x (Pi.single k 1) i

/-- **Jacobian split at the break** under the contract (`J = J' + b·e_gᵀ`). -/
theorem jacMM_breakAt {N : Netlist n r nx} {dev : String} {g : Fin n}
    (hb : N.brkGate dev = some g) (p : Params nx) (regs : List Region) (x : Fin n → ℝ) :
    jacMM Kt N p regs x = fun i k => jacMM Kt (N.breakAt dev) (p.snocExt (x g)) regs x i k +
      if k = g then extDerM Kt (N.breakAt dev) (p.snocExt (x g)) regs x (Fin.last nx) i
      else 0 := by
  set N' := N.breakAt dev
  set Φ : ℝ × (Fin n → ℝ) → Fin n → ℝ := fun z => residualTagM Kt N' (p.snocExt z.1) regs z.2
    with hΦdef
  have hε : Differentiable ℝ
      (fun z : ℝ × (Fin n → ℝ) => (Fin.snoc (α := fun _ => ℝ) p.ext z.1 : Fin (nx + 1) → ℝ)) := by
    rw [differentiable_pi]
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]; exact differentiable_fst
    · simp only [Fin.snoc_castSucc]; exact differentiable_const _
  have hπT : ∀ z : ℝ × (Fin n → ℝ), (p.snocExt z.1).T = p.T := fun z => Params.snocExt_T p z.1
  have hπP : ∀ (z : ℝ × (Fin n → ℝ)) (pol : Pol) (wl l : ℚ),
      devP Md (N.breakAt dev) (p.snocExt z.1) pol wl l = devP Md N p pol wl l :=
    fun z pol wl l => devP_breakAt N dev p z.1 pol wl l
  have hπe : Differentiable ℝ (fun z : ℝ × (Fin n → ℝ) => (p.snocExt z.1).ext) := hε
  have hΦd' := residualTagM_family_differentiable Kt (N.breakAt dev)
    (fun z : ℝ × (Fin n → ℝ) => p.snocExt z.1) regs Prod.snd
    (fun pol wl l => devP Md N p pol wl l) p.T hπP hπT hπe differentiable_snd
  have hΦd : Differentiable ℝ Φ := hΦd'
  set D := fderiv ℝ Φ (x g, x)
  have hΦ : HasFDerivAt Φ D (x g, x) := (hΦd _).hasFDerivAt
  have hF : HasFDerivAt (residualTagM Kt N p regs)
      (D.comp ((ContinuousLinearMap.proj g).prod (ContinuousLinearMap.id ℝ _))) x := by
    have hpair : HasFDerivAt (fun y : Fin n → ℝ => (y g, y))
        ((ContinuousLinearMap.proj g).prod (ContinuousLinearMap.id ℝ _)) x :=
      (hasFDerivAt_apply g x).prodMk (hasFDerivAt_id x)
    have h := HasFDerivAt.comp (g := Φ) (f := fun y : Fin n → ℝ => (y g, y)) x hΦ hpair
    have he : (Φ ∘ fun y : Fin n → ℝ => (y g, y)) = residualTagM Kt N p regs :=
      funext fun y => residualTagM_breakAt Kt hb p regs y
    rw [he] at h
    exact h
  have hJ' : HasFDerivAt (residualTagM Kt N' (p.snocExt (x g)) regs)
      (D.comp ((0 : (Fin n → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _))) x :=
    hΦ.comp x ((hasFDerivAt_const (x g) x).prodMk (hasFDerivAt_id x))
  have hpair2 : HasDerivAt (fun u : ℝ => (u, x)) ((1 : ℝ), (0 : Fin n → ℝ)) (x g) :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have hbd : HasDerivAt (fun u => residualTagM Kt N' (p.snocExt u) regs x) (D (1, 0)) (x g) :=
    HasFDerivAt.comp_hasDerivAt (l := Φ) (f := fun u : ℝ => (u, x)) (x g) hΦ hpair2
  have hext : extDerM Kt N' (p.snocExt (x g)) regs x (Fin.last nx) = D (1, 0) := by
    simp only [extDerM, Params.snocExt_last, Params.snocExt_setExt_last]
    exact hbd.deriv
  funext i k
  rw [hext]
  simp only [jacMM, hF.fderiv, hJ'.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.id_apply,
    zero_apply]
  have hsplit : ((Pi.single k (1 : ℝ) : Fin n → ℝ) g, (Pi.single k (1 : ℝ) : Fin n → ℝ)) =
      ((Pi.single k (1 : ℝ) : Fin n → ℝ) g) • ((1 : ℝ), (0 : Fin n → ℝ)) +
        ((0 : ℝ), (Pi.single k (1 : ℝ) : Fin n → ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul]
  by_cases hk : k = g
  · subst hk; simp [add_comm]
  · simp [hk, Ne.symm hk]

end Broken

/-! ## The per-leaf gain contract under the contract -/

section Leaf

variable (Kt : Contract Md Cd)

theorem transferGainM_of_bounds {r' nx' : ℕ} (N : Netlist n r' nx') (p : Params nx')
    (regs : List Region) (k : Fin nx') (hk : ExtFree Md N k.val) (x : Fin n → ℝ)
    (hG : GuardsM Kt N p regs x)
    (C Bm : Matrix (Fin n) (Fin n) ℝ) (xt w R : Fin n → ℝ) (q : ℝ) (hw : ∀ i, 0 < w i)
    (hq : q < 1) (hBq : ∀ i, (Bm *ᵥ w) i ≤ q * w i) (hself : ∀ i, R i + (Bm *ᵥ w) i ≤ w i)
    (hB : ∀ i k', |(1 - C * jacMM Kt N p regs x) i k'| ≤ Bm i k')
    (hR : ∀ i, |(C *ᵥ (jacMM Kt N p regs x *ᵥ xt + extDerM Kt N p regs x k)) i| ≤ R i)
    (o : Fin n) : ∃ a, TransferGainM Md N p x k o a ∧ |a - xt o| ≤ w o := by
  set M := jacMM Kt N p regs x
  set b := extDerM Kt N p regs x k
  obtain ⟨hU, hbd⟩ := linsolve_enclosure M C Bm (-b) xt w R q hw hq hB
    (by simpa [sub_neg_eq_add] using hR) hBq hself
  set J := fderiv ℝ (residualTagM Kt N p regs) x
  have hJM : ∀ z, J z = M *ᵥ z := fun z => clm_apply_eq_mulVec J z
  refine ⟨(M⁻¹ *ᵥ -b) o, ⟨J, b, M⁻¹ *ᵥ -b, residualM_hasFDerivAt Kt N p regs x hG,
    residualM_ext_hasDerivAt Kt N p regs k hk x hG, ⟨fun z z' hz => ?_, fun z => ?_⟩, ?_, rfl⟩,
    hbd o⟩
  · rw [hJM, hJM] at hz
    exact Matrix.mulVec_injective_iff_isUnit.mpr hU hz
  · obtain ⟨z', hz'⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hU z
    exact ⟨z', by rw [hJM, hz']⟩
  · rw [hJM, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hU), Matrix.one_mulVec]

/-- The two enclosure bounds at one point under the contract. -/
def GainBoundsM {r' nx' : ℕ} (N : Netlist n r' nx') (p : Params nx') (regs : List Region)
    (k : Fin nx') (x : Fin n → ℝ) (Gc : GainCert n) (Bm : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin n → ℝ) : Prop :=
  (∀ i k', |(1 - Gc.C * jacMM Kt N p regs x) i k'| ≤ Bm i k') ∧
    ∀ i, |(Gc.C *ᵥ (jacMM Kt N p regs x *ᵥ Gc.xt + extDerM Kt N p regs x k)) i| ≤ R i

/-- What a passing gain leaf means under the contract (`GainLeafSem`; a transfer source is no
ranged `λ0`). -/
def GainLeafSemM (N : Netlist n r nx) (G : GainSpec n) (B : Box (7 + nx)) (L : LeafCert n nx)
    (Gc : GainCert n) : Prop :=
  (∀ i, 0 < Gc.w i) ∧ Gc.q < 1 ∧
  ∃ (Bm : Matrix (Fin n) (Fin n) ℝ) (R : Fin n → ℝ),
    (∀ i, (Bm *ᵥ Gc.w) i ≤ Gc.q * Gc.w i) ∧ (∀ i, R i + (Bm *ᵥ Gc.w) i ≤ Gc.w i) ∧
    match G.kind with
    | .transfer src o =>
        ∃ h : src < nx, ExtFree Md N src ∧
          ((G.min : ℚ) : ℝ) ≤ Net.gainSign G * Gc.xt o - Gc.w o ∧
          ∀ p : Params nx, B.Mem p.toVec → ∀ y ∈ tube L.w,
            GainBoundsM Kt N p L.regs ⟨src, h⟩ (L.centre N.T0 p + y) Gc Bm R
    | .loop dev =>
        ∃ g, N.brkGate dev = some g ∧ ((G.min : ℚ) : ℝ) ≤ Net.gainSign G * (-Gc.xt g) - Gc.w g ∧
          ∀ p : Params nx, B.Mem p.toVec → ∀ y ∈ tube L.w,
            GainBoundsM Kt (N.breakAt dev) (p.snocExt ((L.centre N.T0 p + y) g)) L.regs
              (Fin.last nx) (L.centre N.T0 p + y) Gc Bm R

theorem meetsGainM_of_leaf (N : Netlist n r nx) (G : GainSpec n) (B : Box (7 + nx))
    (L : LeafCert n nx) (Gc : GainCert n) (h : GainLeafSemM Kt N G B L Gc) (p : Params nx)
    (hp : B.Mem p.toVec) (y : Fin n → ℝ) (hy : y ∈ tube L.w)
    (hG : GuardsM Kt N p L.regs (L.centre N.T0 p + y)) :
    MeetsGainM Md N G p (L.centre N.T0 p + y) := by
  obtain ⟨hw, hq, Bm, R, hBq, hself, hk⟩ := h
  unfold MeetsGainM
  revert hk
  cases hkind : G.kind with
  | transfer src o =>
    rintro ⟨hsrc, hlam, hmin, hall⟩
    obtain ⟨hB, hR⟩ := hall p hp y hy
    obtain ⟨a, ha, hab⟩ := transferGainM_of_bounds Kt N p L.regs ⟨src, hsrc⟩ hlam _ hG Gc.C Bm
      Gc.xt Gc.w R Gc.q hw hq hBq hself hB hR o
    exact ⟨hsrc, a, ha, hmin.trans (Net.gainSign_le G hab)⟩
  | loop dev =>
    rintro ⟨g, hg, hmin, hall⟩
    obtain ⟨hB, hR⟩ := hall p hp y hy
    obtain ⟨a, ha, hab⟩ := transferGainM_of_bounds Kt (N.breakAt dev)
      (p.snocExt ((L.centre N.T0 p + y) g)) L.regs (Fin.last nx) (extFree_breakAt_last N dev) _
      (guardsM_breakAt Kt hg p L.regs _ hG) Gc.C Bm Gc.xt Gc.w R Gc.q hw hq hBq hself hB hR g
    refine ⟨-a, (loopGainM_iff Md N p _ dev (-a)).mpr ⟨g, hg, by rwa [neg_neg]⟩, ?_⟩
    refine hmin.trans (Net.gainSign_le G ?_)
    rw [show -a - -Gc.xt g = -(a - Gc.xt g) by ring, abs_neg]
    exact hab

theorem gain_of_leafM (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n) (B : Box (7 + nx))
    (L : LeafCert n nx) (Gc : GainCert n) (h : LeafSemM Kt N Sp B L)
    (hg : GainLeafSemM Kt N G B L Gc) (p : Params nx) (hp : B.Mem p.toVec) :
    ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v ∧
      (∀ v', IsDCSolutionM Md N p v' → (∀ i, |v' i - v i| ≤ ((Sp.rad i : ℚ) : ℝ)) → v' = v) ∧
      MeetsGainM Md N G p v := by
  obtain ⟨y, hy, hsol, hin, huniq⟩ := leaf_unique_in_tubeM Kt N Sp B L h p hp
  obtain ⟨-, -, -, -, hrad, Bm, ρ, -, -, hall⟩ := h
  have hty := (hall p hp).2 y hy
  refine ⟨L.centre N.T0 p + y, hsol, hty.2.1, fun v' hv' hnear => ?_,
    meetsGainM_of_leaf Kt N G B L Gc hg p hp y hy hty.1⟩
  have hy' : v' - L.centre N.T0 p ∈ tube L.w := by
    refine mem_tube_of_near L.w y (v' - L.centre N.T0 p) L.η hin fun i => ?_
    have := hnear i
    simp only [Pi.add_apply] at this
    simp only [Pi.sub_apply]
    calc |v' i - L.centre N.T0 p i - y i| = |v' i - (L.centre N.T0 p i + y i)| := by ring_nf
      _ ≤ ((Sp.rad i : ℚ) : ℝ) := this
      _ ≤ L.η * L.w i := hrad i
  have := huniq _ hy' (by simpa using hv')
  rw [← this]; simp

theorem dc_gain_of_checkM (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (G : GainSpec n)
    (check : IBox (7 + nx) → LeafData → GainData → Bool)
    (check_sound : ∀ B d g, check B d g = true → ∃ (L : LeafCert n nx) (Gc : GainCert n),
      LeafSemM Kt N Sp B.toBox L ∧ GainLeafSemM Kt N G B.toBox L Gc)
    (B0 : IBox (7 + nx)) (hroot : ∀ p : Params nx, p.In R → B0.toBox.Mem p.toVec) (cov : GTree)
    (hcov : GTree.AllLeaves (fun B d g => check B d g = true) cov B0) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v ∧
      (∀ v', IsDCSolutionM Md N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGainM Md N G p v := by
  intro p hp
  obtain ⟨B, d, g, hc, hmem⟩ := GTree.cover _ cov B0 hcov p.toVec (hroot p hp)
  obtain ⟨L, Gc, hL, hG⟩ := check_sound B d g hc
  exact gain_of_leafM Kt N Sp G B.toBox L Gc hL hG p hmem

end Leaf

end NetSound
