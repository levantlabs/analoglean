import AnalogLean.Net.Sound.Jacobian
import AnalogLean.Net.Sound.Matrix
import AnalogLean.Net.Gain
import NetCheck.Gain

/-!
# Soundness of the gain stage, groundwork (spec §9.3–§9.5)

Checker-independent pieces of the gain soundness proof:

* **The source column in closed form** (`extDer_eq`): the derivative of the tagged residual in
  an external parameter `k` (`Net.extDer`, the right-hand side of the gain system up to sign)
  is a sum over the MOS list with its tags (`mosCol`: each terminal on a rail driven by
  parameter `k` contributes its partial, gate `gm`, drain `gds`, source `gsb − gm − gds`, bulk
  `−gsb`, drain row `+`, source row `−`) and the linear elements (`linCol`: a resistor with a
  terminal on such a rail, a current source whose value is the parameter). This is the
  semantic side of the "V-source rule" of spec §9.3, form 2, and of the test-voltage column of
  form 1 (the new rail of `Netlist.breakAt`).
-/

namespace NetSound

open NetCheck Net Matrix

variable {n r nx : ℕ}

/-! ## Terminal weights of an external parameter -/

/-- `∂ volt / ∂ u_k` of a terminal: `1` for a rail whose value is external parameter `k`,
else `0`. -/
def extW (N : Netlist n r nx) (k : Fin nx) : Node n r → ℝ
  | .rail j => if N.railVal j = .ext k then 1 else 0
  | _ => 0

/-- `∂ srcVal / ∂ u_k` of a source value. -/
def srcW (k : Fin nx) (s : SrcVal nx) : ℝ := if s = .ext k then 1 else 0

theorem srcVal_setExt (p : Params nx) (k : Fin nx) (u : ℝ) (s : SrcVal nx) :
    srcVal (p.setExt k u) s = srcVal p s + (u - p.ext k) * srcW k s := by
  cases s with
  | const c => simp [srcVal, srcW]
  | ext k' =>
    by_cases h : k' = k
    · subst h; simp [srcVal, srcW]
    · simp [srcVal, srcW, Params.setExt, Function.update, h]

theorem volt_setExt (N : Netlist n r nx) (p : Params nx) (k : Fin nx) (u : ℝ)
    (x : Fin n → ℝ) (a : Node n r) :
    volt N (p.setExt k u) x a = volt N p x a + (u - p.ext k) * extW N k a := by
  cases a with
  | gnd => simp [volt, extW]
  | free i => simp [volt, extW]
  | rail j =>
    simp only [volt, extW]
    rw [srcVal_setExt]
    simp [srcW]

theorem srcVal_setExt_of_isExt (p : Params nx) (k : Fin nx) (u : ℝ) (s : SrcVal nx)
    (h : s.isExt k.val = false) : srcVal (p.setExt k u) s = srcVal p s := by
  cases s with
  | const c => rfl
  | ext k' =>
    have hne : k' ≠ k := fun e => by simp [SrcVal.isExt, e] at h
    simp [srcVal, Params.setExt, Function.update_of_ne hne]

/-- The test voltage of a broken netlist (its last external parameter) is no ranged `λ0`: the
`λ0` parameters of `N` keep their indices (`< nx`). -/
theorem lamExt_breakAt_last (N : Netlist n r nx) (dev : String) :
    lamExt (N.breakAt dev) (Fin.last nx).val = false := by
  have h : ∀ s : SrcVal nx, s.liftExt.isExt nx = false := by
    intro s
    cases s with
    | const c => rfl
    | ext k => simp [SrcVal.liftExt, SrcVal.isExt, Nat.ne_of_lt k.isLt]
  simp [lamExt, Netlist.breakAt, Tech.liftExt, h]

/-- A MOS's parameters do not depend on an external parameter that is not a ranged `λ0`. -/
theorem mosP_setExt {N : Netlist n r nx} {k : Fin nx} (hk : lamExt N k.val = false)
    (p : Params nx) (u : ℝ) (M : Mos n r) : mosP N (p.setExt k u) M = mosP N p M := by
  have h : (N.tech M.pol).lambda0.isExt k.val = false := by
    simp only [lamExt, Bool.or_eq_false_iff] at hk
    cases M.pol
    · exact hk.1
    · exact hk.2
  rw [mosP, mosP, devParams_setExt, srcVal_setExt_of_isExt p k u _ h]
  rfl

/-! ## Column contributions -/

section Col

variable (N : Netlist n r nx) (p : Params nx) (V : Node n r → ℝ)

/-- Column contribution of a MOS at row `i` for terminal weights `e`: drain row `+`, source
row `−`; gate `gm·e_g`, drain `gds·e_d`, source `(gsb − gm − gds)·e_s`, bulk `−gsb·e_b`. -/
noncomputable def mosCol (M : Mos n r) (tag : Region) (e : Node n r → ℝ) (i : ℕ) : ℝ :=
  (ind M.d i - ind M.s i) *
    (regionGm (mosP N p M) p.T (mosBias M V) tag * e M.g +
      regionGds (mosP N p M) p.T (mosBias M V) tag * e M.d +
      (regionGsb (mosP N p M) p.T (mosBias M V) tag -
        (regionGm (mosP N p M) p.T (mosBias M V) tag +
          regionGds (mosP N p M) p.T (mosBias M V) tag)) * e M.s -
      regionGsb (mosP N p M) p.T (mosBias M V) tag * e M.b)

theorem mosCol_cutoff (M : Mos n r) (e : Node n r → ℝ) (i : ℕ) :
    mosCol N p V M .cutoff e i = 0 := by
  simp [mosCol, regionGm, regionGds, regionGsb]

/-- Column contribution of a resistor or current source at row `i` for external parameter
`k` (MOS, capacitor: `0`). -/
noncomputable def linCol (k : Fin nx) (i : ℕ) : Elem n r nx → ℝ
  | .res _ a b g => (ind a i - ind b i) * ((g : ℝ) * (extW N k a - extW N k b))
  | .isrc _ a b val => (ind a i - ind b i) * srcW k val
  | _ => 0

end Col

/-- A MOS's output along a line of terminal voltages `V + (u − u0)·e` has derivative
`mosCol` at `u0` (any terminal may move, the bulk included). -/
theorem mosOut_line_hasDerivAt (N : Netlist n r nx) (p : Params nx) (V : Node n r → ℝ)
    (M : Mos n r) (tag : Region) (e : Node n r → ℝ) (u0 : ℝ) (i : Fin n) :
    HasDerivAt (fun u : ℝ => mosOut N p (fun a => V a + (u - u0) * e a) M tag i)
      (mosCol N p V M tag e i.val) u0 := by
  set ub := orientedBias M.pol (e M.d) (e M.g) (e M.s) (e M.b)
  set β0 := mosBias M V
  have hline : ∀ u : ℝ, mosBias M (fun a => V a + (u - u0) * e a) = β0 + (u - u0) • ub := by
    intro u
    exact orientedBias_line _ _ _ _ _ _ _ _ _ (u - u0)
  have hl : HasDerivAt (fun u : ℝ => β0 + (u - u0) • ub) ub u0 := by
    simpa using (((hasDerivAt_id u0).sub_const u0).smul_const ub).const_add β0
  have hc := (regionId_hasFDerivAt (mosP N p M) p.T β0 tag).comp_hasDerivAt_of_eq u0 hl
    (by simp)
  have hm := (hc.const_mul (sgn M.pol)).const_mul (ind M.d i.val - ind M.s i.val)
  refine (hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)).congr_deriv ?_
  · simp only [mosOut, mosCur, Function.comp, hline]
  · simp only [regionDeriv_apply, ub, β0, orientedBias, mosCol]
    cases M.pol <;> simp only [sgn] <;> ring

/-- The MOS part of an element's tagged output is independent of an external parameter that is
not a ranged `λ0` (it enters only through the terminal voltages). -/
theorem mosOut_setExt {N : Netlist n r nx} {k : Fin nx} (hk : lamExt N k.val = false)
    (p : Params nx) (u : ℝ) (V : Node n r → ℝ) (M : Mos n r) (tag : Region) (i : Fin n) :
    mosOut N (p.setExt k u) V M tag i = mosOut N p V M tag i := by
  simp only [mosOut, mosCur, mosP_setExt hk, Params.setExt_T]

/-- A linear element's output along the parameter `u_k`. -/
theorem linOut_ext_hasDerivAt (N : Netlist n r nx) (p : Params nx) (k : Fin nx)
    (x : Fin n → ℝ) (e : Elem n r nx) (i : Fin n) :
    HasDerivAt (fun u : ℝ => linOut N (p.setExt k u) (volt N (p.setExt k u) x) i e)
      (linCol N k i.val e) (p.ext k) := by
  cases e with
  | mos => exact hasDerivAt_const _ _
  | cap => exact hasDerivAt_const _ _
  | res name a b g =>
    have hl : HasDerivAt (fun u : ℝ => (ind a i.val - ind b i.val) * ((g : ℝ) *
        ((volt N p x a + (u - p.ext k) * extW N k a) -
          (volt N p x b + (u - p.ext k) * extW N k b))))
        ((ind a i.val - ind b i.val) * ((g : ℝ) * (1 * extW N k a - 1 * extW N k b)))
        (p.ext k) :=
      (((((hasDerivAt_id _).sub_const _).mul_const _).const_add _).sub
        ((((hasDerivAt_id _).sub_const _).mul_const _).const_add _) |>.const_mul _).const_mul _
    refine (hl.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)).congr_deriv ?_
    · simp only [linOut, elemOutTag, volt_setExt, ite_free, ind]
      split_ifs <;> ring
    · simp [linCol]
  | isrc name a b val =>
    have hl : HasDerivAt (fun u : ℝ => (ind a i.val - ind b i.val) *
        (srcVal p val + (u - p.ext k) * srcW k val))
        ((ind a i.val - ind b i.val) * (1 * srcW k val)) (p.ext k) :=
      ((((hasDerivAt_id _).sub_const _).mul_const _).const_add _).const_mul _
    refine (hl.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)).congr_deriv ?_
    · simp only [linOut, elemOutTag, srcVal_setExt, ite_free, ind]
      split_ifs <;> ring
    · simp [linCol]

/-- One element's tagged output along the parameter `u_k` (not a ranged `λ0`). -/
theorem elemOutTag_ext_hasDerivAt (N : Netlist n r nx) (p : Params nx) (k : Fin nx)
    (hk : lamExt N k.val = false) (x : Fin n → ℝ) (e : Elem n r nx) (tag : Region) (i : Fin n) :
    HasDerivAt (fun u : ℝ => elemOutTag N (p.setExt k u) (volt N (p.setExt k u) x) i tag e)
      ((match mosOf e with
        | some M => mosCol N p (volt N p x) M tag (extW N k) i.val
        | none => 0) + linCol N k i.val e) (p.ext k) := by
  have hl := linOut_ext_hasDerivAt N p k x e i
  have hV : ∀ u, volt N (p.setExt k u) x = fun a => volt N p x a + (u - p.ext k) * extW N k a :=
    fun u => funext (volt_setExt N p k u x)
  simp only [elemOutTag_split]
  cases hm : mosOf e with
  | none => simpa using hl
  | some M =>
    refine HasDerivAt.add ?_ hl
    have h := mosOut_line_hasDerivAt N p (volt N p x) M tag (extW N k) (p.ext k) i
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
    show mosOut N (p.setExt k u) (volt N (p.setExt k u) x) M tag i = _
    rw [mosOut_setExt hk, hV]

/-- **The source column in closed form.** Row `i` of `Net.extDer N p regs x k` (the derivative
of the tagged residual at `x` in external parameter `k`) is the sum of the MOS column
contributions (MOS list zipped with the tags) and the linear elements' contributions; `k` is
not a ranged `λ0` (`lamExt`). -/
theorem extDer_eq (N : Netlist n r nx) (p : Params nx) (regs : List Region) (x : Fin n → ℝ)
    (k : Fin nx) (hk : lamExt N k.val = false) (i : Fin n) :
    extDer N p regs x k i =
      ((N.mosList.zip regs).map (fun Mt =>
        mosCol N p (volt N p x) Mt.1 Mt.2 (extW N k) i.val)).sum +
        (N.elems.map (linCol N k i.val)).sum := by
  have hvec : HasDerivAt (fun u : ℝ => residualTag N (p.setExt k u) regs x)
      (fun i' : Fin n => ((N.elems.zip (expandTags N.elems regs)).map (fun et =>
        (match mosOf et.1 with
          | some M => mosCol N p (volt N p x) M et.2 (extW N k) i'.val
          | none => 0) + linCol N k i'.val et.1)).sum) (p.ext k) := by
    rw [hasDerivAt_pi]
    intro i'
    simp only [residualTag]
    induction (N.elems.zip (expandTags N.elems regs)) with
    | nil => simpa using hasDerivAt_const (p.ext k) (0 : ℝ)
    | cons et l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (elemOutTag_ext_hasDerivAt N p k hk x et.1 et.2 i').add ih
  have hd : extDer N p regs x k = _ := hvec.deriv
  rw [hd]
  simp only [List.sum_map_add]
  congr 1
  · exact sum_zip_expandTags _ (fun M t => mosCol N p (volt N p x) M t (extW N k) i.val)
      (fun _ _ => rfl) (fun M => mosCol_cutoff N p _ M _ _) N.elems regs
  · have h := List.map_fst_zip (l₁ := N.elems) (l₂ := expandTags N.elems regs)
      (by rw [length_expandTags])
    conv_rhs => rw [← h]
    rw [List.map_map]; rfl

/-! ## The checker's `mosParts` -/

section Parts

/-- The checker's `mosParts` (spec §9.3) is `liftParts` for a conducting MOS. -/
theorem mosParts_eq (N₀ : Netlist n r nx) (I : Inputs NetCheck.Form) (L0 Lt j : ℕ) (M : Mos n r)
    (dv : NetCheck.Form × NetCheck.Form) {tag : Region} (htag : tag ≠ .cutoff) :
    mosParts N₀ I L0 Lt j M dv tag = some (liftParts N₀ I L0 Lt j M dv tag) := by
  cases tag with
  | cutoff => exact absurd rfl htag
  | triode => rfl
  | sat => rfl

theorem mosParts_cutoff (N₀ : Netlist n r nx) (I : Inputs NetCheck.Form) (L0 Lt j : ℕ)
    (M : Mos n r) (dv : NetCheck.Form × NetCheck.Form) :
    mosParts N₀ I L0 Lt j M dv .cutoff = none := rfl

end Parts

/-! ## The broken netlist's tube pass (form 1) -/

section Broken

theorem pvec_snocExt (p : Params nx) (vt : ℝ) (j : ℕ) :
    pvec (p.snocExt vt) j = if j < 7 + nx then pvec p j else if j = 7 + nx then vt else 0 := by
  by_cases h1 : j < 7 + nx
  · have h1' : j < 7 + (nx + 1) := by omega
    simp only [pvec, h1, h1', ↓reduceDIte, ↓reduceIte]
    by_cases h7 : j < 7
    · have e1 : (⟨j, h1'⟩ : Fin (7 + (nx + 1))) = Fin.castAdd (nx + 1) ⟨j, h7⟩ := rfl
      have e2 : (⟨j, h1⟩ : Fin (7 + nx)) = Fin.castAdd nx ⟨j, h7⟩ := rfl
      simp only [Params.toVec, Params.snocExt]
      rw [e1, e2, Fin.append_left, Fin.append_left]
    · have e1 : (⟨j, h1'⟩ : Fin (7 + (nx + 1))) = Fin.natAdd 7 ⟨j - 7, by omega⟩ :=
        Fin.ext (by simp; omega)
      have e2 : (⟨j, h1⟩ : Fin (7 + nx)) = Fin.natAdd 7 ⟨j - 7, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [e1, e2]
      simp only [Params.toVec, Fin.append_right, Params.snocExt]
      have e3 : (⟨j - 7, by omega⟩ : Fin (nx + 1)) = Fin.castSucc ⟨j - 7, by omega⟩ := rfl
      rw [e3, Fin.snoc_castSucc]
  · by_cases h2 : j = 7 + nx
    · subst h2
      have h1' : 7 + nx < 7 + (nx + 1) := by omega
      simp only [pvec, h1', ↓reduceDIte, lt_irrefl, ↓reduceIte]
      have e1 : (⟨7 + nx, h1'⟩ : Fin (7 + (nx + 1))) = Fin.natAdd 7 (Fin.last nx) := rfl
      simp only [Params.toVec, Params.snocExt]
      rw [e1, Fin.append_right, Fin.snoc_last]
    · have h3 : ¬ j < 7 + (nx + 1) := by omega
      simp [pvec, h1, h2, h3]

theorem thetaOf_breakAt (N : Netlist n r nx) (dev : String) (p : Params nx) (vt : ℝ) :
    thetaOf (N.breakAt dev) (p.snocExt vt) = thetaOf N p := rfl

/-- The inputs of the broken netlist (spec §9.3, form 1; `NetCheck.brkInputs` shape): the
parameter forms of `N` (exactly `7 + nx` of them) extended by one form `x0` that encloses the
gate node's voltage `v g`. They enclose the broken netlist's parameters with the test voltage
at `v g`, and the same node voltages. -/
theorem inputsOK_breakAt {α : Type} {ar : Ar α} {G : α → ℝ → Prop} {I : Inputs α}
    {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ} (hI : InputsOK ar G I N p v)
    (hlen : I.P.length = 7 + nx) (hz : G ar.zero 0) (dev : String) (g : Fin n) (x0 : α)
    (hx0 : G x0 (v g)) :
    InputsOK ar G { I with P := I.P ++ [x0] } (N.breakAt dev) (p.snocExt (v g)) v := by
  refine ⟨fun j => ?_, hI.TH, hI.X, hI.Tm⟩
  rw [pvec_snocExt]
  by_cases h1 : j < 7 + nx
  · simp only [h1, ↓reduceIte]
    rw [List.getD_append _ _ _ _ (by omega)]
    exact hI.P j
  · simp only [h1, ↓reduceIte]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    by_cases h2 : j = 7 + nx
    · simp [h2, hlen, hx0]
    · simp only [h2, ↓reduceIte]
      rw [show j - I.P.length = (j - I.P.length - 1) + 1 by omega]
      simpa using hz

theorem idx_liftRail (a : Node n r) : a.liftRail.idx = a.idx := by
  cases a <;> rfl

/-- The MOS view of a broken element. -/
theorem mosOf_breakGate (dev : String) (e : Elem n r nx) :
    mosOf (e.breakGate dev) = (mosOf e).map (fun M =>
      { M with d := M.d.liftRail,
               g := if M.name == dev then .rail (Fin.last r) else M.g.liftRail,
               s := M.s.liftRail, b := M.b.liftRail }) := by
  cases e <;> rfl

/-- Every MOS of the broken netlist passes `mosOk` if every MOS of `N` does (the gate moved;
`l`, `W/L` and the bulk node are unchanged). -/
theorem mosOk_breakAt {N : Netlist n r nx} (dev : String)
    (hmos : ∀ M ∈ N.mosList, mosOk M = true) : ∀ M ∈ (N.breakAt dev).mosList, mosOk M = true := by
  intro M' hM'
  simp only [Netlist.mosList, Netlist.breakAt, List.filterMap_map, List.mem_filterMap,
    Function.comp, mosOf_breakGate, Option.map_eq_some_iff] at hM'
  obtain ⟨e, he, M, hM, rfl⟩ := hM'
  have := hmos M (List.mem_filterMap.mpr ⟨e, he, hM⟩)
  simpa [mosOk, idx_liftRail] using this

end Broken

/-! ## Form 1 on a leaf: `J'` of the broken netlist -/

section LeafBroken

variable {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {p : Params nx}

theorem paramForms_length {α : Type} (ar : Ar α) (L : ℕ) :
    ∀ (k : ℕ) (ps : List (ℤ × ℤ)), (paramForms ar L k ps).length = ps.length
  | _, [] => rfl
  | k, _ :: ps => by simp [paramForms, paramForms_length ar L (k + 1) ps]

theorem tubeInputs_P_length (hL : LeafOK N B L) (Lt : ℕ) :
    (tubeInputs N B L Lt).P.length = 7 + nx := by
  simp only [tubeInputs, mkInputs, paramForms_length, leafSyms, List.length_map]
  exact hL.box_length

theorem gainInputs_eq (N : Netlist n r nx) (B : NetCheck.Box) (L : LeafData) :
    gainInputs N B L = tubeInputs N B L (tubeLt N) := rfl

/-- **Form 1, the matrix `M = J'`** (spec §9.3): for every `p` in the leaf box and `y` in the
tube there is a valuation `σ'` agreeing with the tube valuation below `L0`, under which the `J`
entries of the tube pass of `N.breakAt dev` with inputs `brkInputs` (gate node `g`; `brkJac`) enclose
`jacM (N.breakAt dev) (p.snocExt (x g)) regs x` at `x = c(p) + y` entry by entry, and every
conducting MOS's lifted partials enclose its partials. The only input fact used beyond
`tubeInputs_ok` is that the appended form `X_g` encloses `x g` (the test voltage takes the gate
node's value), which `tubeInputs_ok` gives. Holds for any `dev` and `g`. -/
theorem brkJac_encl (hL : LeafOK N B L) (hp : InBox B p) {y : Fin n → ℝ}
    (hy : y ∈ tube (leafCert N B L).w) (dev : String) (g : Fin n) :
    let L0 := tubeL0 n nx
    let Lt := tubeLt N
    let N' := N.breakAt dev
    let I' := brkInputs L0 (gainInputs N B L) g.val
    let x := (leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p + y
    ∃ σ' : ℕ → ℝ, Val σ' ∧ (∀ s < L0, σ' s = tubeVal N B L p y s) ∧
      JOK Lt σ' (brkJac N dev g.val B L)
        (fun i k => jacM N' (p.snocExt (x g)) L.regions x i k) ∧
      PartsAll σ' Lt N' (p.snocExt (x g)) x I' L0 0 N'.mosList L.regions := by
  intro L0 Lt N' I' x
  have hσ := tubeVal_val hL hp hy
  have hI : InputsOK (tubeAr L0 Lt) (TubeG (tubeVal N B L p y) L0) (gainInputs N B L) N p x :=
    tubeInputs_ok hL hp hy Lt
  have hI' : InputsOK (tubeAr L0 Lt) (TubeG (tubeVal N B L p y) L0) I' N' (p.snocExt (x g)) x :=
    inputsOK_breakAt hI (tubeInputs_P_length hL Lt) (tubeAr_ok hσ L0 Lt).zero dev g _ (hI.X g)
  have hLt : L0 ≤ Lt := by simp [L0, Lt, tubeLt]
  exact jacOf_encl_gen hσ hI' hLt (mosOk_breakAt dev (fun M hM => hL.mosOk hM)) L.regions

/-- **Form 2, the matrix `M = J`** with the lifted partials (the same pass as `jacForms_encl`,
now also exporting the partials). -/
theorem jacParts_encl (hL : LeafOK N B L) (hp : InBox B p) {y : Fin n → ℝ}
    (hy : y ∈ tube (leafCert N B L).w) :
    let L0 := tubeL0 n nx
    let Lt := tubeLt N
    let I := gainInputs N B L
    let x := (leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p + y
    ∃ σ' : ℕ → ℝ, Val σ' ∧ (∀ s < L0, σ' s = tubeVal N B L p y s) ∧
      JOK Lt σ' (circuitForms N B L).jac (fun i k => jacM N p L.regions x i k) ∧
      PartsAll σ' Lt N p x I L0 0 N.mosList L.regions := by
  intro L0 Lt I x
  have hLt : L0 ≤ Lt := by simp [L0, Lt, tubeLt]
  exact jacOf_encl_gen (tubeVal_val hL hp hy) (tubeInputs_ok hL hp hy Lt) hLt
    (fun M hM => hL.mosOk hM) L.regions

end LeafBroken

/-! ## Packaging the §9.5 comparisons into `GainLeafSem`

The gain stage's `Bg2` is the §6.4 function `boundBOf` with `C := Cg` and `J := M`, and its
contraction comparison is the §6.6 one (`contractionAt`), so `boundBOf_sound` and
`contractionAt_sound` apply unchanged. The enclosure comparison `bwg3_i + Rg3_i ≤ wg_i·D²` is
`gainEnclosure_sound`. The bound `|C·(M·x̃ + b)|_i ≤ Rg3_i / D³` at every point is the
hypothesis `hR` here; it is discharged in `Sound/Gain.lean` by `gainRg_sound` and `extR_ok`
(`Sound/GainRHS.lean`). -/

section Package

variable {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData}

/-- `Bg = Bg2 / D²` from the `M` entries and the gain preconditioner (spec §9.4). -/
noncomputable def bmOf (n Lt : ℕ) (C : List (List ℤ)) (M : List (ℕ × ℕ × NetCheck.Form)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i k => ((((boundBOf n Lt C M).getD i.val []).getD k.val 0 : ℤ) : ℝ) / 10 ^ 24

/-- `R = Rg3 / D³`. -/
noncomputable def rOf (Rg : List ℤ) (i : Fin n) : ℝ := ((Rg.getD i.val 0 : ℤ) : ℝ) / 10 ^ 36

/-- §9.4 `Bg` bounds `|I − C·M|` when the `M` entries enclose the matrix `Mv` at a valuation. -/
theorem bm_bound {Lt : ℕ} {σ' : ℕ → ℝ} (hσ : Val σ') (gd : GainData)
    {M : List (ℕ × ℕ × NetCheck.Form)} {Mv : Matrix (Fin n) (Fin n) ℝ} (hJ : JOK Lt σ' M Mv)
    (i k : Fin n) :
    |(1 - (GainCert.ofData (n := n) gd).C * Mv) i k| ≤ bmOf n Lt gd.C M i k := by
  obtain ⟨ent, hmap, hent, hsum⟩ := hJ
  have h := boundBOf_sound hσ gd.C Lt ent
    (fun e he => ⟨(hent e he).1, (hent e he).2.2.1, (hent e he).2.2.2⟩) i k
  rw [hmap] at h
  simp only [bmOf]
  convert h using 2
  rw [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hsum l k]
  rfl

/-- §9.5 enclosure at row `i`: `bwg3_i + Rg3_i ≤ wg_i·D²` gives `R_i + (Bg·w)_i ≤ w_i`. -/
theorem gainEnclosure_sound {B2 : List (List ℤ)} {Rg w : List ℤ} {i : ℕ}
    (hr : (B2.getD i []).length = n) (hw : w.length = n)
    (h : bw3 (B2.getD i []) w + Rg.getD i 0 ≤ w.getD i 0 * (NetCheck.D * NetCheck.D)) :
    ((Rg.getD i 0 : ℤ) : ℝ) / 10 ^ 36 +
        ∑ k : Fin n, (((B2.getD i []).getD k.val 0 : ℤ) : ℝ) / 10 ^ 24 * ofFx (w.getD k.val 0) ≤
      ofFx (w.getD i 0) := by
  rw [Bw_eq hr hw]
  have h' : ((bw3 (B2.getD i []) w + Rg.getD i 0 : ℤ) : ℝ) ≤
      ((w.getD i 0 * (NetCheck.D * NetCheck.D) : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  rw [D_cast] at h'
  simp only [ofFx]
  rw [← add_div, div_le_iff₀ (by norm_num)]
  nlinarith

/-- §9.5 gain bound: `gb·md ≥ mn·D` is `min ≤ gb / D`. -/
theorem gainMin_sound {m : ℚ} {gb : ℤ} (h : m.num * NetCheck.D ≤ gb * m.den) :
    (m : ℝ) ≤ ofFx gb := by
  have hd : (0 : ℝ) < m.den := by exact_mod_cast m.den_pos
  have h' : ((m.num * NetCheck.D : ℤ) : ℝ) ≤ ((gb * m.den : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  rw [D_cast] at h'
  rw [Rat.cast_def, ofFx, div_le_div_iff₀ hd (by norm_num)]
  linarith

/-- The real weights of the gain data are positive. -/
theorem gainW_pos (gd : GainData) (hwp : ∀ i < n, 0 < gd.w.getD i 0) (i : Fin n) :
    0 < (GainCert.ofData (n := n) gd).w i := by
  simp only [GainCert.ofData, ofFx]
  exact div_pos (by exact_mod_cast hwp i i.isLt) (by norm_num)

/-- The three row comparisons, as `GainLeafSem` states them. -/
theorem gainRows_sound (Lt : ℕ) (gd : GainData) (M : List (ℕ × ℕ × NetCheck.Form))
    (Rg : List ℤ) (hwl : gd.w.length = n)
    (hrow : ∀ i < n, contractionAt (boundBOf n Lt gd.C M) gd.w i = true ∧
      bw3 ((boundBOf n Lt gd.C M).getD i []) gd.w + Rg.getD i 0 ≤
        gd.w.getD i 0 * (NetCheck.D * NetCheck.D)) :
    (∀ i, (bmOf n Lt gd.C M *ᵥ (GainCert.ofData (n := n) gd).w) i ≤
        (GainCert.ofData (n := n) gd).q * (GainCert.ofData (n := n) gd).w i) ∧
      ∀ i, rOf Rg i + (bmOf n Lt gd.C M *ᵥ (GainCert.ofData (n := n) gd).w) i ≤
        (GainCert.ofData (n := n) gd).w i := by
  have hr : ∀ i : Fin n, ((boundBOf n Lt gd.C M).getD i.val []).length = n :=
    fun i => boundBOf_row_length _ _ _ i.isLt
  constructor
  · intro i
    simp only [Matrix.mulVec, dotProduct, bmOf, GainCert.ofData]
    exact contractionAt_sound (hr i) hwl (hrow i i.isLt).1
  · intro i
    simp only [Matrix.mulVec, dotProduct, bmOf, rOf, GainCert.ofData]
    exact gainEnclosure_sound (hr i) hwl (hrow i i.isLt).2

theorem gainSign_cast (G : GainSpec n) :
    ((NetCheck.gainSign G : ℤ) : ℝ) = Net.gainSign G := by
  unfold NetCheck.gainSign Net.gainSign; split <;> simp

/-- **Form 2 (transfer) leaf contract from the checks.** The `M` entries are the tube pass's
`J` (`(circuitForms N B L).jac`, enclosed by `jacParts_encl`). Hypotheses: the leaf's
structure facts, the gain data's shape and positive weights, the two row comparisons, the
integer gain bound (`s·xg_o − wg_o` against `min`, `s = NetCheck.gainSign G`), and `hR`: the bound on
`|C·(M·x̃ + b)|` by `Rg3 / D³` (`b` = the source column, `Net.extDer`), which the right-hand
side and `Rg3` soundness must supply. -/
theorem gainLeafSem_transfer (hL : LeafOK N B L) (G : GainSpec n) {src : ℕ} {o : Fin n}
    (hk : G.kind = .transfer src o) (hsrc : src < nx) (gd : GainData) (Rg : List ℤ)
    (hwl : gd.w.length = n) (hwp : ∀ i < n, 0 < gd.w.getD i 0)
    (hrow : ∀ i < n, contractionAt (boundBOf n (tubeLt N) gd.C (circuitForms N B L).jac)
        gd.w i = true ∧
      bw3 ((boundBOf n (tubeLt N) gd.C (circuitForms N B L).jac).getD i []) gd.w +
        Rg.getD i 0 ≤ gd.w.getD i 0 * (NetCheck.D * NetCheck.D))
    (hmin : G.min.num * NetCheck.D ≤
      (NetCheck.gainSign G * gd.x.getD o.val 0 - gd.w.getD o.val 0) * G.min.den)
    (hR : ∀ p : Params nx, InBox B p → ∀ y ∈ tube (leafCert N B L).w, ∀ i : Fin n,
      |((GainCert.ofData (n := n) gd).C *ᵥ
        (jacM N p L.regions ((leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p + y) *ᵥ
            (GainCert.ofData (n := n) gd).xt +
          extDer N p L.regions ((leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p + y)
            ⟨src, hsrc⟩)) i| ≤ rOf Rg i) :
    GainLeafSem N G (ibox (7 + nx) B).toBox (leafCert N B L) (GainCert.ofData gd) := by
  obtain ⟨hBq, hself⟩ := gainRows_sound (tubeLt N) gd _ Rg hwl hrow
  refine ⟨gainW_pos gd hwp, by show (9 / 10 : ℝ) < 1; norm_num, _, rOf Rg, hBq, hself, ?_⟩
  simp only [hk]
  refine ⟨hsrc, ?_, fun p hp y hy => ⟨fun i k => ?_, hR p hp y hy⟩⟩
  · have h := gainMin_sound hmin
    simp only [ofFx] at h
    push_cast at h
    rw [gainSign_cast] at h
    simp only [GainCert.ofData, ofFx]
    linarith
  · obtain ⟨σ', hσ', -, hJ, -⟩ := jacParts_encl hL hp hy
    exact bm_bound hσ' gd hJ i k

/-- **Form 1 (loop) leaf contract from the checks.** The `M` entries are the tube pass of the
broken netlist `N.breakAt dev` with inputs `brkInputs` (gate node `g`; `brkJac`), enclosed by
`brkJac_encl`. Hypotheses as for `gainLeafSem_transfer`, with `brkGate = some g`, the integer
gain bound `s·(−xg_g) − wg_g`, and `hR` with `b` = the test-voltage column
(`Net.extDer` of the broken netlist at the last external parameter). -/
theorem gainLeafSem_loop (hL : LeafOK N B L) (G : GainSpec n) {dev : String} {g : Fin n}
    (hk : G.kind = .loop dev) (hb : N.brkGate dev = some g) (gd : GainData) (Rg : List ℤ)
    (hwl : gd.w.length = n) (hwp : ∀ i < n, 0 < gd.w.getD i 0)
    (hrow : ∀ i < n,
      let M := brkJac N dev g.val B L
      contractionAt (boundBOf n (tubeLt N) gd.C M) gd.w i = true ∧
        bw3 ((boundBOf n (tubeLt N) gd.C M).getD i []) gd.w + Rg.getD i 0 ≤
          gd.w.getD i 0 * (NetCheck.D * NetCheck.D))
    (hmin : G.min.num * NetCheck.D ≤
      (-NetCheck.gainSign G * gd.x.getD g.val 0 - gd.w.getD g.val 0) * G.min.den)
    (hR : ∀ p : Params nx, InBox B p → ∀ y ∈ tube (leafCert N B L).w, ∀ i : Fin n,
      let x := (leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p + y
      |((GainCert.ofData (n := n) gd).C *ᵥ
        (jacM (N.breakAt dev) (p.snocExt (x g)) L.regions x *ᵥ (GainCert.ofData (n := n) gd).xt +
          extDer (N.breakAt dev) (p.snocExt (x g)) L.regions x (Fin.last nx))) i| ≤ rOf Rg i) :
    GainLeafSem N G (ibox (7 + nx) B).toBox (leafCert N B L) (GainCert.ofData gd) := by
  obtain ⟨hBq, hself⟩ := gainRows_sound (tubeLt N) gd _ Rg hwl hrow
  refine ⟨gainW_pos gd hwp, by show (9 / 10 : ℝ) < 1; norm_num, _, rOf Rg, hBq, hself, ?_⟩
  simp only [hk]
  refine ⟨g, hb, ?_, fun p hp y hy => ⟨fun i k => ?_, hR p hp y hy⟩⟩
  · have h := gainMin_sound hmin
    simp only [ofFx] at h
    push_cast at h
    rw [gainSign_cast] at h
    simp only [GainCert.ofData, ofFx]
    linarith
  · obtain ⟨σ', hσ', -, hJ, -⟩ := brkJac_encl hL hp hy dev g
    exact bm_bound hσ' gd hJ i k

end Package

end NetSound
