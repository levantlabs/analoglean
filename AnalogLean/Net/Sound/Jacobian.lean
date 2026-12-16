import AnalogLean.Net.Sound.Assembly

/-!
# Soundness of the circuit forms, layer 3b: the Jacobian (spec §5.4 step 7, §5.5)

The entry `(i, k)` of the Jacobian that `Net.LeafSem` bounds is
`fderiv ℝ (residualTag N p regs) x (Pi.single k 1) i`. Here it is computed in closed form:
the derivative of `t ↦ residualTag N p regs (x + t • Pi.single k 1) i` at `0` is the sum over
the elements of `elemJac` (each MOS through `regionId_hasFDerivAt`; a MOS's bulk is a fixed
node, `mosOk`), and the tube pass's `J` entries (`mosJs`, `elemJ`) enclose it entrywise
(`jacForms_encl`). Also: positive guard bounds give `Net.Guards` on the tube (`guards_encl`),
and on the centre the true residual equals the tagged one.
-/

namespace NetSound

open NetCheck Net

variable {n r nx : ℕ}

/-! ## The derivative of the tagged residual along a coordinate -/

section Deriv

variable (N : Netlist n r nx) (p : Params nx) (V : Node n r → ℝ)

/-- Jacobian contribution of a MOS at `(i, k)`: drain row `+`, source row `−`; columns gate
`gm`, drain `gds`, source `gsb − gm − gds` (spec §5.4 step 7, §5.5). -/
noncomputable def mosJac (M : Mos n r) (tag : Region) (i k : ℕ) : ℝ :=
  (ind M.d i - ind M.s i) *
    (regionGm (mosP N p M) p.T (mosBias M V) tag * ind M.g k +
      regionGds (mosP N p M) p.T (mosBias M V) tag * ind M.d k +
      (regionGsb (mosP N p M) p.T (mosBias M V) tag -
        (regionGm (mosP N p M) p.T (mosBias M V) tag +
          regionGds (mosP N p M) p.T (mosBias M V) tag)) * ind M.s k)

/-- Jacobian contribution of a resistor at `(i, k)` (other linear elements: `0`). -/
noncomputable def linJac (i k : ℕ) : Elem n r nx → ℝ
  | .res _ a b g => (ind a i - ind b i) * ((g : ℝ) * (ind a k - ind b k))
  | _ => 0

/-- Jacobian contribution of an element with its tag. -/
noncomputable def elemJac (i k : ℕ) (tag : Region) (e : Elem n r nx) : ℝ :=
  (match mosOf e with | some M => mosJac N p V M tag i k | none => 0) + linJac i k e

theorem mosJac_cutoff (M : Mos n r) (i k : ℕ) : mosJac N p V M .cutoff i k = 0 := by
  simp [mosJac, regionGm, regionGds, regionGsb]

end Deriv

theorem volt_line (N : Netlist n r nx) (p : Params nx) (x : Fin n → ℝ) (k : Fin n) (t : ℝ)
    (a : Node n r) :
    volt N p (x + t • Pi.single k 1) a = volt N p x a + t * ind a k.val := by
  cases a with
  | gnd => simp [volt, ind, Node.idx]
  | rail j => simp [volt, ind, Node.idx]
  | free j =>
    simp only [volt, ind, Node.idx, Option.some.injEq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h : j = k
    · subst h; simp
    · have h' : ¬ (j.val = k.val) := fun e => h (Fin.ext e)
      simp [Pi.single_eq_of_ne h, h']

theorem orientedBias_line (pol : Pol) (vd vg vs vb ed eg es eb t : ℝ) :
    orientedBias pol (vd + t * ed) (vg + t * eg) (vs + t * es) (vb + t * eb) =
      orientedBias pol vd vg vs vb + t • orientedBias pol ed eg es eb := by
  simp only [orientedBias, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- A MOS's output along the coordinate `k` has derivative `mosJac` (bulk not at node `k`). -/
theorem mosOut_hasDerivAt (N : Netlist n r nx) (p : Params nx) (x : Fin n → ℝ) (k : Fin n)
    (M : Mos n r) (hb : M.b.idx = none) (tag : Region) (i : Fin n) :
    HasDerivAt (fun t : ℝ => mosOut N p (volt N p (x + t • Pi.single k 1)) M tag i)
      (mosJac N p (volt N p x) M tag i.val k.val) 0 := by
  set u := orientedBias M.pol (ind M.d k.val) (ind M.g k.val) (ind M.s k.val) (ind M.b k.val)
  set β0 := mosBias M (volt N p x)
  have hline : ∀ t : ℝ, mosBias M (volt N p (x + t • Pi.single k 1)) = β0 + t • u := by
    intro t
    simp only [mosBias, volt_line]
    exact orientedBias_line _ _ _ _ _ _ _ _ _ t
  have hl : HasDerivAt (fun t : ℝ => β0 + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add β0
  have hc := (regionId_hasFDerivAt (mosP N p M) p.T β0 tag).comp_hasDerivAt_of_eq 0 hl
    (by simp)
  have hm := (hc.const_mul (sgn M.pol)).const_mul (ind M.d i.val - ind M.s i.val)
  have hbk : ind M.b k.val = 0 := by simp [ind, hb]
  refine (hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [mosOut, mosCur, Function.comp, hline]
  · simp only [regionDeriv_apply, u, β0, orientedBias, mosJac, hbk]
    cases M.pol <;> simp only [sgn] <;> ring

/-- A resistor's or current source's output along the coordinate `k`. -/
theorem linOut_hasDerivAt (N : Netlist n r nx) (p : Params nx) (x : Fin n → ℝ) (k : Fin n)
    (e : Elem n r nx) (i : Fin n) :
    HasDerivAt (fun t : ℝ => linOut N p (volt N p (x + t • Pi.single k 1)) i e)
      (linJac i.val k.val e) 0 := by
  cases e with
  | mos => exact hasDerivAt_const _ _
  | isrc => exact hasDerivAt_const _ _
  | cap => exact hasDerivAt_const _ _
  | res name a b g =>
    have hl : HasDerivAt (fun t : ℝ => (ind a i.val - ind b i.val) * ((g : ℝ) *
        ((volt N p x a + t * ind a k.val) - (volt N p x b + t * ind b k.val))))
        ((ind a i.val - ind b i.val) * ((g : ℝ) * (1 * ind a k.val - 1 * ind b k.val))) 0 :=
      ((((hasDerivAt_id 0).mul_const _).const_add _).sub
        (((hasDerivAt_id 0).mul_const _).const_add _) |>.const_mul _).const_mul _
    refine (hl.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp only [linOut, elemOutTag, volt_line, ite_free, ind]
      split_ifs <;> ring
    · simp [linJac]

theorem elemOutTag_hasDerivAt (N : Netlist n r nx) (p : Params nx) (x : Fin n → ℝ) (k : Fin n)
    (e : Elem n r nx) (he : ∀ M, mosOf e = some M → M.b.idx = none) (tag : Region)
    (i : Fin n) :
    HasDerivAt (fun t : ℝ => elemOutTag N p (volt N p (x + t • Pi.single k 1)) i tag e)
      (elemJac N p (volt N p x) i.val k.val tag e) 0 := by
  have hl := linOut_hasDerivAt N p x k e i
  simp only [elemOutTag_split, elemJac]
  cases hm : mosOf e with
  | none => simp only [zero_add]; exact hl
  | some M => exact (mosOut_hasDerivAt N p x k M (he M hm) tag i).add hl

/-- The derivative of row `i` of the tagged residual along coordinate `k`. -/
theorem residualTag_line_hasDerivAt (N : Netlist n r nx) (p : Params nx) (regs : List Region)
    (x : Fin n → ℝ) (k : Fin n) (hb : ∀ M ∈ N.mosList, M.b.idx = none) (i : Fin n) :
    HasDerivAt (fun t : ℝ => residualTag N p regs (x + t • Pi.single k 1) i)
      (((N.elems.zip (expandTags N.elems regs)).map
        (fun et => elemJac N p (volt N p x) i.val k.val et.2 et.1)).sum) 0 := by
  simp only [residualTag]
  have : ∀ l : List (Elem n r nx × Region), (∀ et ∈ l, et.1 ∈ N.elems) →
      HasDerivAt (fun t : ℝ => (l.map (fun et =>
        elemOutTag N p (volt N p (x + t • Pi.single k 1)) i et.2 et.1)).sum)
        ((l.map (fun et => elemJac N p (volt N p x) i.val k.val et.2 et.1)).sum) 0 := by
    intro l hl
    induction l with
    | nil => simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    | cons et l ih =>
      simp only [List.map_cons, List.sum_cons]
      refine (elemOutTag_hasDerivAt N p x k et.1 (fun M hM => hb M ?_) et.2 i).add
        (ih (fun et' h => hl et' (by simp [h])))
      exact List.mem_filterMap.mpr ⟨et.1, hl et (by simp), hM⟩
  exact this _ (fun et h => (List.of_mem_zip h).1)

/-- The Jacobian entry `(i, k)` of the tagged residual, as the derivative along `k`. -/
theorem fderiv_residualTag_apply (N : Netlist n r nx) (p : Params nx) (regs : List Region)
    (x : Fin n → ℝ) (k i : Fin n) {D : ℝ}
    (hD : HasDerivAt (fun t : ℝ => residualTag N p regs (x + t • Pi.single k 1) i) D 0) :
    fderiv ℝ (residualTag N p regs) x (Pi.single k 1) i = D := by
  have hF := (residualTag_differentiable N p regs x).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => x + t • (Pi.single k 1 : Fin n → ℝ)) (Pi.single k 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k 1 : Fin n → ℝ)).const_add x
  have hc := hF.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact ((hasDerivAt_pi.mp hc) i).unique hD

/-- The Jacobian of the tagged residual in closed form, split as the checker assembles it:
the MOS list with its tags, then the resistors. -/
theorem fderiv_residualTag_eq (N : Netlist n r nx) (p : Params nx) (regs : List Region)
    (x : Fin n → ℝ) (hb : ∀ M ∈ N.mosList, M.b.idx = none) (i k : Fin n) :
    fderiv ℝ (residualTag N p regs) x (Pi.single k 1) i =
      ((N.mosList.zip regs).map (fun Mt => mosJac N p (volt N p x) Mt.1 Mt.2 i.val k.val)).sum +
        (N.elems.map (linJac i.val k.val)).sum := by
  rw [fderiv_residualTag_apply N p regs x k i (residualTag_line_hasDerivAt N p regs x k hb i)]
  simp only [elemJac]
  rw [List.sum_map_add]
  congr 1
  · exact sum_zip_expandTags _ (fun M t => mosJac N p (volt N p x) M t i.val k.val)
      (fun _ _ => rfl) (fun M => mosJac_cutoff N p _ M _ _) N.elems regs
  · have h := List.map_fst_zip (l₁ := N.elems) (l₂ := expandTags N.elems regs)
      (by rw [length_expandTags])
    conv_rhs => rw [← h]
    rw [List.map_map]; rfl

/-! ## Tube pass: `J` entries -/

section TubeJ

variable {Lt : ℕ} {σ : ℕ → ℝ}

theorem JOK.single {i k : ℕ} (hi : i < n) (hk : k < n) {A : NetCheck.Form} {x : ℝ}
    (hA : Form.Encl A σ x) (hw : Form.WF Lt A) :
    JOK (n := n) Lt σ [(i, k, A)] (fun i' k' => if i'.val = i ∧ k'.val = k then x else 0) :=
  ⟨[(i, k, A, x)], rfl, fun e he => by
    simp only [List.mem_singleton] at he; subst he; exact ⟨hi, hk, hA, hw⟩, fun i' k' => by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      eq_comm (a := i), eq_comm (a := k)]⟩

/-- One row of `J` entries (`jRow`), the columns given with their values. -/
theorem jRow_ok (L0 : ℕ) {i : ℕ} (hi : i < n) (neg : Bool) :
    ∀ cols : List (Option ℕ × NetCheck.Form × ℝ),
      (∀ c ∈ cols, (∀ k, c.1 = some k → k < n) ∧ Form.Encl c.2.1 σ c.2.2 ∧ Form.WF Lt c.2.1) →
      JOK (n := n) Lt σ (jRow (tubeAr L0 Lt) i neg (cols.map (fun c => (c.1, c.2.1))))
        (fun i' k => (if i'.val = i then 1 else 0) * ((if neg then -1 else 1) *
          (cols.map (fun c => (if c.1 = some k.val then 1 else 0) * c.2.2)).sum))
  | [], _ => JOK.nil.congr (funext fun _ => funext fun _ => by simp)
  | (none, f, v) :: cs, h => by
    have ih := jRow_ok L0 hi neg cs (fun c hc => h c (by simp [hc]))
    simpa [jRow] using ih
  | (some k0, f, v) :: cs, h => by
    have ih := jRow_ok L0 hi neg cs (fun c hc => h c (by simp [hc]))
    obtain ⟨hk, hf, hw⟩ := h (some k0, f, v) (by simp)
    have h1 : JOK (n := n) Lt σ [(i, k0, if neg then (tubeAr L0 Lt).neg f else f)]
        (fun i' k => if i'.val = i ∧ k.val = k0 then (if neg then -1 else 1) * v else 0) := by
      cases neg
      · simpa using JOK.single (Lt := Lt) hi (hk k0 rfl) hf hw
      · simpa [tubeAr] using JOK.single (Lt := Lt) hi (hk k0 rfl) (Form.neg_encl hf)
          (Form.neg_wf hw)
    refine (JOK.append h1 ih).congr (funext fun i' => funext fun k => ?_)
    simp only [Pi.add_apply, List.map_cons, List.sum_cons, Option.some.injEq]
    rcases eq_or_ne k.val k0 with h2 | h2
    · subst h2; cases neg <;> by_cases h1 : i'.val = i <;> simp [h1]; ring
    · cases neg <;> by_cases h1 : i'.val = i <;> simp [h1, h2, h2.symm]

/-- `jRow` of an optional row. -/
def optRow {α : Type} (ar : Ar α) (o : Option ℕ) (neg : Bool) (cols : List (Option ℕ × α)) :
    List (ℕ × ℕ × α) :=
  match o with
  | some i => jRow ar i neg cols
  | none => []

theorem optRow_ok (L0 : ℕ) {o : Option ℕ} (ho : ∀ i, o = some i → i < n) (neg : Bool)
    (cols : List (Option ℕ × NetCheck.Form × ℝ))
    (h : ∀ c ∈ cols, (∀ k, c.1 = some k → k < n) ∧ Form.Encl c.2.1 σ c.2.2 ∧ Form.WF Lt c.2.1) :
    JOK (n := n) Lt σ (optRow (tubeAr L0 Lt) o neg (cols.map (fun c => (c.1, c.2.1))))
      (fun i' k => (if o = some i'.val then 1 else 0) * ((if neg then -1 else 1) *
        (cols.map (fun c => (if c.1 = some k.val then 1 else 0) * c.2.2)).sum)) := by
  cases o with
  | none => exact JOK.nil.congr (funext fun _ => funext fun _ => by simp)
  | some i =>
    refine (jRow_ok L0 (ho i rfl) neg cols h).congr (funext fun i' => funext fun k => ?_)
    simp only [Option.some.injEq, eq_comm]

theorem mosJ_eq {α : Type} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) (L0 j : ℕ)
    (M : Mos n r) (dv : α × α) {tag : Region} (htag : tag ≠ .cutoff) :
    mosJ ar N I L0 j M dv tag =
      let k := kForm ar (I.P.getD (polBase M.pol) ar.zero) I.TH M.wl
      let s := sForm ar dv.2 (lamOf ar N I M)
      let g := devG ar tag k dv.1 dv.2 s (lamOf ar N I M)
      let gsb := ar.neg (ar.mul (I.P.getD (polBase M.pol + 2) ar.zero) g.1)
      let gm := ar.lift g.1 (some (L0 + 3 * j))
      let gds := ar.lift g.2 (some (L0 + 3 * j + 1))
      let gsb' := ar.lift gsb (some (L0 + 3 * j + 2))
      let js := ar.sub gsb' (ar.add gm gds)
      let cols := [(M.g.idx, gm), (M.d.idx, gds), (M.s.idx, js)]
      optRow ar M.d.idx false cols ++ optRow ar M.s.idx true cols := by
  cases tag with
  | cutoff => exact absurd rfl htag
  | triode => rfl
  | sat => rfl

theorem mosJ_cutoff {α : Type} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) (L0 j : ℕ)
    (M : Mos n r) (dv : α × α) : mosJ ar N I L0 j M dv .cutoff = [] := rfl

/-- The six entries of a conducting MOS, given its three column forms and their values. -/
theorem mosJ_cols_ok {L0 : ℕ} (M : Mos n r) {gm gds gsb : ℝ} (A0 A1 A2 : NetCheck.Form)
    (a0 : Form.Encl A0 σ gm) (w0 : Form.WF Lt A0) (a1 : Form.Encl A1 σ gds) (w1 : Form.WF Lt A1)
    (a2 : Form.Encl A2 σ (gsb - (gm + gds))) (w2 : Form.WF Lt A2) :
    JOK (n := n) Lt σ (optRow (tubeAr L0 Lt) M.d.idx false [(M.g.idx, A0), (M.d.idx, A1), (M.s.idx, A2)] ++
        optRow (tubeAr L0 Lt) M.s.idx true [(M.g.idx, A0), (M.d.idx, A1), (M.s.idx, A2)])
      (fun i k => (ind M.d i.val - ind M.s i.val) *
        (gm * ind M.g k.val + gds * ind M.d k.val + (gsb - (gm + gds)) * ind M.s k.val)) := by
  set cols : List (Option ℕ × NetCheck.Form × ℝ) :=
    [(M.g.idx, A0, gm), (M.d.idx, A1, gds), (M.s.idx, A2, gsb - (gm + gds))]
  have hcols : ∀ c ∈ cols, (∀ k, c.1 = some k → k < n) ∧ Form.Encl c.2.1 σ c.2.2 ∧
      Form.WF Lt c.2.1 := by
    intro c hc
    simp only [cols, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨fun k h => idx_lt h, a0, w0⟩
    · exact ⟨fun k h => idx_lt h, a1, w1⟩
    · exact ⟨fun k h => idx_lt h, a2, w2⟩
  have e : [(M.g.idx, A0), (M.d.idx, A1), (M.s.idx, A2)] = cols.map (fun c => (c.1, c.2.1)) :=
    rfl
  rw [e]
  refine (JOK.append (optRow_ok L0 (fun i h => idx_lt h) false cols hcols)
    (optRow_ok L0 (fun i h => idx_lt h) true cols hcols)).congr
    (funext fun i => funext fun k => ?_)
  simp only [cols, Pi.add_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ind,
    Bool.false_eq_true, ↓reduceIte]
  ring

/-- Two optional single entries of a resistor's stamp. -/
def ent2 {α : Type} (x y : Option ℕ) (A : α) : List (ℕ × ℕ × α) :=
  match x, y with
  | some i, some k => [(i, k, A)]
  | _, _ => []

theorem ent2_ok {x y : Option ℕ} (hx : ∀ i, x = some i → i < n) (hy : ∀ k, y = some k → k < n)
    {A : NetCheck.Form} {v : ℝ} (hA : Form.Encl A σ v) (hw : Form.WF Lt A) :
    JOK (n := n) Lt σ (ent2 x y A) (fun i k =>
      (if x = some i.val then 1 else 0) * (if y = some k.val then 1 else 0) * v) := by
  cases x with
  | none => exact JOK.nil.congr (funext fun _ => funext fun _ => by simp)
  | some i0 =>
    cases y with
    | none => exact JOK.nil.congr (funext fun _ => funext fun _ => by simp)
    | some k0 =>
      refine (JOK.single (hx i0 rfl) (hy k0 rfl) hA hw).congr
        (funext fun i => funext fun k => ?_)
      simp only [Option.some.injEq]
      by_cases h1 : i.val = i0 <;> by_cases h2 : k.val = k0 <;>
        simp [h1, h2, Ne.symm]

theorem elemJ_res {α : Type} (ar : Ar α) (name : String) (a b : Node n r) (g : ℚ) :
    elemJ ar (.res name a b g : Elem n r nx) =
      ent2 a.idx a.idx (ar.constQT g) ++ ent2 a.idx b.idx (ar.neg (ar.constQT g)) ++
        ent2 b.idx b.idx (ar.constQT g) ++ ent2 b.idx a.idx (ar.neg (ar.constQT g)) := rfl

/-- The resistors' `J` entries (`elemJ`, spec §5.5): `g` on the diagonal, `−g` off it. -/
theorem elemJs_ok (L0 : ℕ) : ∀ es : List (Elem n r nx),
    JOK (n := n) Lt σ (es.flatMap (elemJ (tubeAr L0 Lt)))
      (fun i k => (es.map (linJac i.val k.val)).sum)
  | [] => JOK.nil.congr (funext fun _ => funext fun _ => by simp)
  | e :: es => by
    have h1 : JOK (n := n) Lt σ (elemJ (tubeAr L0 Lt) e) (fun i k => linJac i.val k.val e) := by
      cases e with
      | mos => exact JOK.nil.congr (funext fun _ => funext fun _ => by simp [linJac])
      | isrc => exact JOK.nil.congr (funext fun _ => funext fun _ => by simp [linJac])
      | cap => exact JOK.nil.congr (funext fun _ => funext fun _ => by simp [linJac])
      | res name a b g =>
        rw [elemJ_res]
        have hg := Form.constQ_encl g Lt σ
        have wg := Form.constQ_wf g Lt
        have ha : ∀ i, a.idx = some i → i < n := fun i h => idx_lt h
        have hb : ∀ i, b.idx = some i → i < n := fun i h => idx_lt h
        refine (((JOK.append (JOK.append (ent2_ok ha ha hg wg)
          (ent2_ok ha hb (Form.neg_encl hg) (Form.neg_wf wg)))
          (ent2_ok hb hb hg wg)) |>.append
          (ent2_ok hb ha (Form.neg_encl hg) (Form.neg_wf wg)))).congr
          (funext fun i => funext fun k => ?_)
        simp only [Pi.add_apply, linJac, ind]
        ring
    exact (JOK.append h1 (elemJs_ok L0 es)).congr
      (funext fun i => funext fun k => by simp [List.map_cons])

end TubeJ

/-! ## The tube pass on any netlist and inputs (`jacForms_encl` is its instance)

`jacForms_encl` is stated for the leaf's own netlist and inputs. The gain stage runs the same
tube pass on the broken netlist `N.breakAt dev` with one more parameter form (spec §9.3,
form 1), and needs, besides `J`, the lifted device partials under the same valuation. So here
the pass is taken for any netlist `N₀`, any inputs `I` whose forms enclose (`InputsOK`) the
parameters `p₀` and node voltages `v` at a valuation `σ`, and every MOS with `mosOk`. -/

section Generic

variable {N₀ : Netlist n r nx} {p₀ : Params nx} {v : Fin n → ℝ} {I : Inputs NetCheck.Form}
  {σ : ℕ → ℝ} {L0 Lt : ℕ}

/-- The four lifted partials `(gmL, gdsL, gsbL, jsL)` of MOS number `j`, exactly as `mosJ`
builds them (spec §9.3: "its lifted partials are exactly the forms §5.5 adds to `J`"). -/
def liftParts (N₀ : Netlist n r nx) (I : Inputs NetCheck.Form) (L0 Lt j : ℕ) (M : Mos n r)
    (dv : NetCheck.Form × NetCheck.Form) (tag : Region) :
    NetCheck.Form × NetCheck.Form × NetCheck.Form × NetCheck.Form :=
  let ar := tubeAr L0 Lt
  let k := kForm ar (I.P.getD (polBase M.pol) ar.zero) I.TH M.wl
  let s := sForm ar dv.2 (lamOf ar N₀ I M)
  let g := devG ar tag k dv.1 dv.2 s (lamOf ar N₀ I M)
  let gsb := ar.neg (ar.mul (I.P.getD (polBase M.pol + 2) ar.zero) g.1)
  let gm := ar.lift g.1 (some (L0 + 3 * j))
  let gds := ar.lift g.2 (some (L0 + 3 * j + 1))
  let gsb' := ar.lift gsb (some (L0 + 3 * j + 2))
  (gm, gds, gsb', ar.sub gsb' (ar.add gm gds))

/-- The four lifted partials enclose `gm`, `gds`, `gsb`, `gsb − gm − gds` at `σ'`, with full
length `Lt`. -/
def PartsEncl (σ' : ℕ → ℝ) (Lt : ℕ)
    (P : NetCheck.Form × NetCheck.Form × NetCheck.Form × NetCheck.Form) (gm gds gsb : ℝ) :
    Prop :=
  (Form.Encl P.1 σ' gm ∧ Form.WF Lt P.1) ∧ (Form.Encl P.2.1 σ' gds ∧ Form.WF Lt P.2.1) ∧
    (Form.Encl P.2.2.1 σ' gsb ∧ Form.WF Lt P.2.2.1) ∧
    (Form.Encl P.2.2.2 σ' (gsb - (gm + gds)) ∧ Form.WF Lt P.2.2.2)

/-- The partials of every conducting MOS of a list (device `j` first) enclose its region
partials at the node voltages `v`. -/
def PartsAll (σ' : ℕ → ℝ) (Lt : ℕ) (N₀ : Netlist n r nx) (p₀ : Params nx) (v : Fin n → ℝ)
    (I : Inputs NetCheck.Form) (L0 : ℕ) : ℕ → List (Mos n r) → List Region → Prop
  | j, M :: ms, t :: ts =>
      (t ≠ .cutoff → PartsEncl σ' Lt
        (liftParts N₀ I L0 Lt j M (devDV (tubeAr L0 Lt) N₀ I M) t)
        (regionGm (mosP N₀ p₀ M) p₀.T (mosBias M (volt N₀ p₀ v)) t)
        (regionGds (mosP N₀ p₀ M) p₀.T (mosBias M (volt N₀ p₀ v)) t)
        (regionGsb (mosP N₀ p₀ M) p₀.T (mosBias M (volt N₀ p₀ v)) t)) ∧
      PartsAll σ' Lt N₀ p₀ v I L0 (j + 1) ms ts
  | _, _, _ => True

/-- One MOS of any tube pass: its `J` entries enclose `mosJac`, and its lifted partials
enclose the region partials, under every valuation that agrees with `σ` below `L0` and gives
its three aux symbols the values `t0, t1, t2`. -/
theorem mosJ_ok_gen (hσ : Val σ) (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N₀ p₀ v)
    (hLt : L0 ≤ Lt) {M : Mos n r} (hM : mosOk M = true) (tag : Region) (j : ℕ) :
    ∃ t0 t1 t2 : ℝ, |t0| ≤ 1 ∧ |t1| ≤ 1 ∧ |t2| ≤ 1 ∧
      ∀ σ' : ℕ → ℝ, (∀ s < L0, σ' s = σ s) →
        σ' (L0 + 3 * j) = t0 → σ' (L0 + 3 * j + 1) = t1 → σ' (L0 + 3 * j + 2) = t2 →
        JOK Lt σ' (mosJ (tubeAr L0 Lt) N₀ I L0 j M (devDV (tubeAr L0 Lt) N₀ I M) tag)
          (fun (i k : Fin n) => mosJac N₀ p₀ (volt N₀ p₀ v) M tag i.val k.val) ∧
        (tag ≠ .cutoff → PartsEncl σ' Lt
          (liftParts N₀ I L0 Lt j M (devDV (tubeAr L0 Lt) N₀ I M) tag)
          (regionGm (mosP N₀ p₀ M) p₀.T (mosBias M (volt N₀ p₀ v)) tag)
          (regionGds (mosP N₀ p₀ M) p₀.T (mosBias M (volt N₀ p₀ v)) tag)
          (regionGsb (mosP N₀ p₀ M) p₀.T (mosBias M (volt N₀ p₀ v)) tag)) := by
  by_cases htag : tag = .cutoff
  · subst htag
    refine ⟨0, 0, 0, by simp, by simp, by simp, fun σ' _ _ _ _ => ⟨?_, fun h => absurd rfl h⟩⟩
    rw [mosJ_cutoff]
    exact JOK.nil.congr (funext fun i => funext fun k => (mosJac_cutoff N₀ p₀ _ M _ _).symm)
  obtain ⟨-, hgm, hgds, hgsb⟩ := device_ok (tubeAr_ok hσ L0 Lt) hI hM htag
  obtain ⟨t0, ht0, f0⟩ := Form.lift_some_encl Lt (L0 + 3 * j) (by rw [hgm.2]; omega) hgm.1
  obtain ⟨t1, ht1, f1⟩ := Form.lift_some_encl Lt (L0 + 3 * j + 1) (by rw [hgds.2]; omega)
    hgds.1
  obtain ⟨t2, ht2, f2⟩ := Form.lift_some_encl Lt (L0 + 3 * j + 2) (by rw [hgsb.2]; omega)
    hgsb.1
  refine ⟨t0, t1, t2, ht0, ht1, ht2, fun σ' hag e0 e1 e2 => ?_⟩
  have a0 := f0 σ' (fun i hi => hag i (hgm.2 ▸ hi)) e0
  have a1 := f1 σ' (fun i hi => hag i (hgds.2 ▸ hi)) e1
  have a2 := f2 σ' (fun i hi => hag i (hgsb.2 ▸ hi)) e2
  have w0 := Form.lift_wf (some (L0 + 3 * j)) hgm.2 hLt
  have w1 := Form.lift_wf (some (L0 + 3 * j + 1)) hgds.2 hLt
  have w2 := Form.lift_wf (some (L0 + 3 * j + 2)) hgsb.2 hLt
  have aj := Form.sub_encl (w2.trans (Form.add_wf w0 w1).symm) a2
    (Form.add_encl (w0.trans w1.symm) a0 a1)
  have wj := Form.sub_wf w2 (Form.add_wf w0 w1)
  refine ⟨?_, fun _ => ⟨⟨a0, w0⟩, ⟨a1, w1⟩, ⟨a2, w2⟩, ⟨aj, wj⟩⟩⟩
  rw [mosJ_eq _ _ _ _ _ _ _ htag]
  exact mosJ_cols_ok (L0 := L0) M _ _ _ a0 w0 a1 w1 aj wj

/-- The MOS part of any tube pass (`mosJs`), by induction over the MOS list, with the lifted
partials of every device under the same valuation. -/
theorem mosJs_ok_gen (hσ : Val σ) (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N₀ p₀ v)
    (hLt : L0 ≤ Lt) :
    ∀ (ms : List (Mos n r)), (∀ M ∈ ms, mosOk M = true) → ∀ (ts : List Region) (j : ℕ),
      ∃ τ : ℕ → ℝ, (∀ s, |τ s| ≤ 1) ∧ ∀ σ' : ℕ → ℝ, (∀ s < L0, σ' s = σ s) →
        (∀ s, L0 + 3 * j ≤ s → σ' s = τ s) →
        JOK Lt σ' (mosJs (tubeAr L0 Lt) N₀ I L0 j ms (ms.map (devDV (tubeAr L0 Lt) N₀ I)) ts)
          (fun (i k : Fin n) => ((ms.zip ts).map (fun Mt =>
            mosJac N₀ p₀ (volt N₀ p₀ v) Mt.1 Mt.2 i.val k.val)).sum) ∧
        PartsAll σ' Lt N₀ p₀ v I L0 j ms ts
  | [], _, ts, j => ⟨fun _ => 0, by simp, fun σ' _ _ =>
      ⟨JOK.nil.congr (funext fun i => funext fun k => by simp), by simp [PartsAll]⟩⟩
  | M :: ms, hms, [], j => ⟨fun _ => 0, by simp, fun σ' _ _ =>
      ⟨JOK.nil.congr (funext fun i => funext fun k => by simp), by simp [PartsAll]⟩⟩
  | M :: ms, hms, t :: ts, j => by
    obtain ⟨t0, t1, t2, h0, h1, h2, hM⟩ := mosJ_ok_gen hσ hI hLt (hms M (by simp)) t j
    obtain ⟨τ, hτ, hrest⟩ := mosJs_ok_gen hσ hI hLt ms (fun M' h => hms M' (by simp [h])) ts
      (j + 1)
    refine ⟨fun s => if s = L0 + 3 * j then t0 else if s = L0 + 3 * j + 1 then t1 else
      if s = L0 + 3 * j + 2 then t2 else τ s, fun s => by
        dsimp only; split_ifs <;> simp_all, fun σ' hag hτ' => ?_⟩
    have e0 : σ' (L0 + 3 * j) = t0 := by rw [hτ' _ (by omega)]; simp
    have e1 : σ' (L0 + 3 * j + 1) = t1 := by rw [hτ' _ (by omega)]; simp
    have e2 : σ' (L0 + 3 * j + 2) = t2 := by rw [hτ' _ (by omega)]; simp
    have er : ∀ s, L0 + 3 * (j + 1) ≤ s → σ' s = τ s := fun s hs => by
      rw [hτ' s (by omega)]
      simp [show s ≠ L0 + 3 * j by omega, show s ≠ L0 + 3 * j + 1 by omega,
        show s ≠ L0 + 3 * j + 2 by omega]
    obtain ⟨hJ, hP⟩ := hM σ' hag e0 e1 e2
    obtain ⟨hJr, hPr⟩ := hrest σ' hag er
    refine ⟨(JOK.append hJ hJr).congr (funext fun i => funext fun k => ?_), hP, hPr⟩
    simp [List.map_cons]

/-- **Tube pass on any netlist and inputs** (`jacForms_encl` is its instance): if the inputs enclose
`p₀`, `v` at the valuation `σ` and every MOS has `mosOk`, there is a valuation `σ'` that
agrees with `σ` below `L0` (three aux symbols per MOS above), under which the `J` entries of
the pass enclose the Jacobian of the tagged residual of `N₀` at `v`, entry by entry, and every
conducting MOS's lifted partials enclose its region partials. -/
theorem jacOf_encl_gen (hσ : Val σ) (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N₀ p₀ v)
    (hLt : L0 ≤ Lt) (hmos : ∀ M ∈ N₀.mosList, mosOk M = true) (regs : List Region) :
    ∃ σ' : ℕ → ℝ, Val σ' ∧ (∀ s < L0, σ' s = σ s) ∧
      JOK Lt σ' (mosJs (tubeAr L0 Lt) N₀ I L0 0 N₀.mosList
          (N₀.mosList.map (devDV (tubeAr L0 Lt) N₀ I)) regs ++
          N₀.elems.flatMap (elemJ (tubeAr L0 Lt)))
        (fun i k => fderiv ℝ (residualTag N₀ p₀ regs) v (Pi.single k 1) i) ∧
      PartsAll σ' Lt N₀ p₀ v I L0 0 N₀.mosList regs := by
  obtain ⟨τ, hτ, hm⟩ := mosJs_ok_gen hσ hI hLt N₀.mosList hmos regs 0
  set σ' : ℕ → ℝ := fun s => if s < L0 then σ s else τ s
  have hval : Val σ' := fun s => by
    simp only [σ']; split_ifs
    · exact hσ s
    · exact hτ s
  have hag : ∀ s < L0, σ' s = σ s := fun s hs => by simp [σ', hs]
  obtain ⟨h1, hP⟩ := hm σ' hag (fun s hs => by simp [σ', show ¬ s < L0 by omega])
  refine ⟨σ', hval, hag, ?_, hP⟩
  have h2 := elemJs_ok (n := n) (Lt := Lt) (σ := σ') L0 N₀.elems
  have hb : ∀ M ∈ N₀.mosList, M.b.idx = none := fun M hM => (mosOk_spec (hmos M hM)).2.2
  exact (JOK.append h1 h2).congr (funext fun i => funext fun k =>
    (fderiv_residualTag_eq N₀ p₀ regs _ hb i k).symm)

end Generic

section TubeJ2

variable {Lt : ℕ} {σ : ℕ → ℝ}
variable {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {p : Params nx}

/-- One MOS's `J` entries (spec §5.4 step 7, §5.5): `gm`, `gds`, `gsb` lifted to aux symbols
`L0 + 3j`, `+1`, `+2`, `js = gsb − gm − gds`, drain row `+`, source row `−`. The instance of
`mosJ_ok_gen` at the leaf's tube inputs. -/
theorem mosJ_ok (hL : LeafOK N B L) (hp : InBox B p) {y : Fin n → ℝ}
    (hy : y ∈ tube (leafCert N B L).w) (hLt : tubeL0 n nx ≤ Lt) {M : Mos n r}
    (hM : M ∈ N.mosList) (tag : Region) (j : ℕ) :
    ∃ t0 t1 t2 : ℝ, |t0| ≤ 1 ∧ |t1| ≤ 1 ∧ |t2| ≤ 1 ∧
      ∀ σ' : ℕ → ℝ, (∀ s < tubeL0 n nx, σ' s = tubeVal N B L p y s) →
        σ' (tubeL0 n nx + 3 * j) = t0 → σ' (tubeL0 n nx + 3 * j + 1) = t1 →
        σ' (tubeL0 n nx + 3 * j + 2) = t2 →
        JOK Lt σ' (mosJ (tubeAr (tubeL0 n nx) Lt) N (tubeInputs N B L Lt) (tubeL0 n nx) j M
            (devDV (tubeAr (tubeL0 n nx) Lt) N (tubeInputs N B L Lt) M) tag)
          (fun (i k : Fin n) => mosJac N p (volt N p ((leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p + y)) M tag
            i.val k.val) := by
  obtain ⟨t0, t1, t2, h0, h1, h2, h⟩ := mosJ_ok_gen (tubeVal_val hL hp hy)
    (tubeInputs_ok hL hp hy Lt) hLt (hL.mosOk hM) tag j
  exact ⟨t0, t1, t2, h0, h1, h2, fun σ' hag e0 e1 e2 => (h σ' hag e0 e1 e2).1⟩

/-- The MOS part of `J` (`mosJs`): three aux symbols per device, `L0 + 3j`, `+1`, `+2` for
device `j`. The instance of `mosJs_ok_gen` at the leaf's tube inputs. -/
theorem mosJs_ok (hL : LeafOK N B L) (hp : InBox B p) {y : Fin n → ℝ}
    (hy : y ∈ tube (leafCert N B L).w) (hLt : tubeL0 n nx ≤ Lt) :
    ∀ (ms : List (Mos n r)), (∀ M ∈ ms, M ∈ N.mosList) → ∀ (ts : List Region) (j : ℕ),
      ∃ τ : ℕ → ℝ, (∀ s, |τ s| ≤ 1) ∧ ∀ σ' : ℕ → ℝ,
        (∀ s < tubeL0 n nx, σ' s = tubeVal N B L p y s) →
        (∀ s, tubeL0 n nx + 3 * j ≤ s → σ' s = τ s) →
        JOK Lt σ' (mosJs (tubeAr (tubeL0 n nx) Lt) N (tubeInputs N B L Lt) (tubeL0 n nx) j ms
            (ms.map (devDV (tubeAr (tubeL0 n nx) Lt) N (tubeInputs N B L Lt))) ts)
          (fun (i k : Fin n) => ((ms.zip ts).map (fun Mt => mosJac N p
            (volt N p ((leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p + y)) Mt.1 Mt.2 i.val
              k.val)).sum) := by
  intro ms hms ts j
  obtain ⟨τ, hτ, h⟩ := mosJs_ok_gen (tubeVal_val hL hp hy) (tubeInputs_ok hL hp hy Lt) hLt ms
    (fun M hM => hL.mosOk (hms M hM)) ts j
  exact ⟨τ, hτ, fun σ' hag hτ' => (h σ' hag hτ').1⟩

/-- **Tube pass Jacobian** (spec §5.4 step 7, §5.5, §6.4): for every parameter point of the
leaf box and every `y` in the tube there is a valuation that extends the tube pass's base
valuation (parameters, θ, `δ_i = y_i / w_i`) by three aux symbols per MOS, under which the `J`
entries of `circuitForms` enclose, entry by entry, the Jacobian
`fderiv ℝ (residualTag N p L.regions) (c(p) + y) (Pi.single k 1) i`. Every entry has the full
length `tubeLt N` and a node row and column. The instance of `jacOf_encl_gen` at the leaf's
tube inputs. -/
theorem jacForms_encl (hL : LeafOK N B L) (hp : InBox B p) {y : Fin n → ℝ}
    (hy : y ∈ tube (leafCert N B L).w) :
    ∃ σ' : ℕ → ℝ, Val σ' ∧ (∀ s < tubeL0 n nx, σ' s = tubeVal N B L p y s) ∧
      JOK (tubeLt N) σ' (circuitForms N B L).jac
        (fun i k => fderiv ℝ (residualTag N p L.regions)
          ((leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p + y) (Pi.single k 1) i) := by
  have hLt : tubeL0 n nx ≤ tubeLt N := by simp [tubeLt]
  obtain ⟨σ', hval, hag, hJ, -⟩ := jacOf_encl_gen (tubeVal_val hL hp hy)
    (tubeInputs_ok hL hp hy (tubeLt N)) hLt (fun M hM => hL.mosOk hM) L.regions
  exact ⟨σ', hval, hag, hJ⟩

/-! ## Guards on the tube, and the true residual at the centre -/

theorem forall_zip_expandTags (Q : Mos n r → Region → Prop) :
    ∀ (es : List (Elem n r nx)) (ts : List Region), (es.filterMap mosOf).length ≤ ts.length →
      (∀ Mt ∈ (es.filterMap mosOf).zip ts, Q Mt.1 Mt.2) →
      ∀ et ∈ es.zip (expandTags es ts), ∀ M, mosOf et.1 = some M → Q M et.2
  | [], _, _, _, et, h, _, _ => by simp [expandTags] at h
  | e :: es, ts, hl, hQ, et, h, M, hM => by
    cases e with
    | mos name model pol d g s b wl l =>
      cases ts with
      | nil => simp [mosOf] at hl
      | cons t ts =>
        simp only [expandTags, isMos, ↓reduceIte, List.headD_cons, List.tail_cons,
          List.zip_cons_cons, List.mem_cons] at h
        simp only [List.filterMap_cons, mosOf, List.zip_cons_cons, List.mem_cons,
          forall_eq_or_imp] at hQ
        rcases h with rfl | h
        · simp only [mosOf, Option.some.injEq] at hM; subst hM; exact hQ.1
        · exact forall_zip_expandTags Q es ts (by simpa [mosOf] using hl) hQ.2 et h M hM
    | res =>
      simp only [expandTags, isMos, Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons,
        List.mem_cons] at h
      rcases h with rfl | h
      · simp [mosOf] at hM
      · exact forall_zip_expandTags Q es ts (by simpa [List.filterMap_cons, mosOf] using hl)
          (by simpa [List.filterMap_cons, mosOf] using hQ) et h M hM
    | isrc =>
      simp only [expandTags, isMos, Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons,
        List.mem_cons] at h
      rcases h with rfl | h
      · simp [mosOf] at hM
      · exact forall_zip_expandTags Q es ts (by simpa [List.filterMap_cons, mosOf] using hl)
          (by simpa [List.filterMap_cons, mosOf] using hQ) et h M hM
    | cap =>
      simp only [expandTags, isMos, Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons,
        List.mem_cons] at h
      rcases h with rfl | h
      · simp [mosOf] at hM
      · exact forall_zip_expandTags Q es ts (by simpa [List.filterMap_cons, mosOf] using hl)
          (by simpa [List.filterMap_cons, mosOf] using hQ) et h M hM

theorem regionGuards_pos : ∀ (ts : List Region) (dvs : List (NetCheck.Form × NetCheck.Form)),
    (∀ x ∈ regionGuards ts dvs, 0 < x) → ∀ tdv ∈ ts.zip dvs, ∀ x ∈ guardLos tdv.1 tdv.2, 0 < x
  | [], _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, h, _, _ => by simp at h
  | t :: ts, dv :: dvs, hg, tdv, h, x, hx => by
    simp only [regionGuards, List.mem_append] at hg
    simp only [List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact hg x (Or.inl hx)
    · exact regionGuards_pos ts dvs (fun z hz => hg z (Or.inr hz)) tdv h x hx

theorem mem_zip_map {α β γ : Type} (f : α → γ) : ∀ (ms : List α) (ts : List β) (M : α) (t : β),
    (M, t) ∈ ms.zip ts → (t, f M) ∈ ts.zip (ms.map f)
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | m :: ms, t' :: ts, M, t, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | h
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (mem_zip_map f ms ts M t h)

/-- **Guards on the tube** (spec §6.3): if the checker's region guards pass (`guardsOk`), every
MOS satisfies the strict guard of its tag at every point `c(p) + y` of the tube, for every
parameter point of the leaf box. -/
theorem guards_encl (hL : LeafOK N B L) (hp : InBox B p)
    (hg : guardsOk L (circuitForms N B L) = true) {y : Fin n → ℝ}
    (hy : y ∈ tube (leafCert N B L).w) :
    Guards N p L.regions ((leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p + y) := by
  simp only [guardsOk, List.all_eq_true, decide_eq_true_eq] at hg
  have hpos := regionGuards_pos _ _ hg
  intro et het
  cases he : et.1 with
  | res => simp [elemGuard]
  | isrc => simp [elemGuard]
  | cap => simp [elemGuard]
  | mos name model pol d g s b wl l =>
    set M : Mos n r := ⟨name, pol, d, g, s, b, wl, l⟩
    have hQ := forall_zip_expandTags (fun M t => M ∈ N.mosList → regionGuard (mosP N p M) p.T
        (mosBias M (volt N p ((leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p + y))) t)
      N.elems L.regions (by rw [hL.regions_length]; rfl) (fun Mt hMt hM => ?_) et het M
      (by rw [he]; rfl)
    · have hMm : M ∈ N.mosList := List.mem_filterMap.mpr ⟨et.1, (List.of_mem_zip het).1,
        by rw [he]; rfl⟩
      have := hQ hMm
      simpa [elemGuard, mosP, mosBias, M] using this
    · obtain ⟨-, -, hgd, -⟩ := device_encl hL hp hy (tubeLt N) hM Mt.2
      exact hgd (hpos _ (mem_zip_map _ N.mosList L.regions Mt.1 Mt.2 hMt))

/-- Where the guards hold, the true residual equals the tagged one. -/
theorem residual_eq_residualTag (N : Netlist n r nx) (p : Params nx) (regs : List Region)
    (x : Fin n → ℝ) (hg : Guards N p regs x) : residual N p x = residualTag N p regs x :=
  (residual_eventuallyEq N p regs x hg).eq_of_nhds

/-- The node forms and the device forms of `circuitForms` are those of the tube pass's inputs
(`tubeInputs`) at the full length `tubeLt N`. -/
theorem circuitForms_X (N : Netlist n r nx) (B : NetCheck.Box) (L : LeafData) :
    (circuitForms N B L).X = (tubeInputs N B L (tubeLt N)).X := rfl

theorem circuitForms_dev (N : Netlist n r nx) (B : NetCheck.Box) (L : LeafData) :
    (circuitForms N B L).dev =
      N.mosList.map (devDV (tubeAr (tubeL0 n nx) (tubeLt N)) N (tubeInputs N B L (tubeLt N))) :=
  rfl

theorem nodeForms_length_min {α : Type} (ar : Ar α) (rads : List ℤ) (extra : ℕ → List ℤ) :
    ∀ (k : ℕ) (cs : List ℤ) (rows : List (List ℤ)),
      (nodeForms ar rads extra k cs rows).length = min cs.length rows.length
  | _, [], _ => by simp [nodeForms]
  | _, _ :: _, [] => by simp [nodeForms]
  | k, c :: cs, row :: rows => by
    simp [nodeForms, nodeForms_length_min ar rads extra (k + 1) cs rows, Nat.succ_min_succ]

/-- One node form per unknown node (so any default of `getD` is never read below `n`). -/
theorem circuitForms_X_length (hL : LeafOK N B L) : (circuitForms N B L).X.length = n := by
  rw [circuitForms_X]
  simp only [tubeInputs, mkInputs, nodeForms_length_min, hL.c0_length, hL.S_length, min_self]

theorem circuitForms_X_getD (hL : LeafOK N B L) {i : ℕ} (hi : i < n) (d d' : NetCheck.Form) :
    (circuitForms N B L).X.getD i d = (circuitForms N B L).X.getD i d' := by
  have h := circuitForms_X_length hL
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h ▸ hi), Option.getD_some]

/-! ## Both passes -/

/-- **The assembled circuit forms** (spec §5.5, §6.2, §6.5), for a leaf whose structure stage
passed (`LeafOK`) and every parameter point `p` of its box:
* tube pass: for every `y` in the tube, the `J` entries of `circuitForms` enclose the Jacobian
  entries `fderiv ℝ (residualTag N p L.regions) (c(p) + y) (Pi.single k 1) i`
  (`jacForms_encl`);
* residual pass: the `F` entries of `residualForms` enclose the tagged residual at the centre
  `c(p)` (`resForms_encl`);
each at a valuation (`Val`) that extends the pass's base valuation by its aux symbols. -/
theorem forms_encl (hL : LeafOK N B L) (hp : InBox B p) :
    (∀ y ∈ tube (leafCert N B L).w,
      ∃ σ' : ℕ → ℝ, Val σ' ∧ (∀ s < tubeL0 n nx, σ' s = tubeVal N B L p y s) ∧
        JOK (tubeLt N) σ' (circuitForms N B L).jac
          (fun i k => fderiv ℝ (residualTag N p L.regions)
            ((leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p + y) (Pi.single k 1) i)) ∧
    (∃ σ' : ℕ → ℝ, Val σ' ∧ (∀ s < resK nx, σ' s = resVal N B p s) ∧
      FOK (resK nx) (resK nx + N.mosList.length) σ' (residualForms N B L)
        (residualTag N p L.regions ((leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p))) :=
  ⟨fun _ hy => jacForms_encl hL hp hy, resForms_encl hL hp⟩

end TubeJ2

end NetSound
