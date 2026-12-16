import AnalogLean.Net.Dev.ResidualX
import AnalogLean.Net.Dev.Jacobian
import AnalogLean.Net.Dev.Leaf

/-!
# vt0 and gain-factor offsets in the X check (spec §16.3): per-device parameter points

The trusted `Net.residualX` evaluates element number `j` at `Net.pAt N p j`: a MOS at
`(p.vtAdd pol δ).muScale pol β` with `δ`, `β` its entries of `vtOff` and `betaOff`. The checker
gives MOS number `m` (in `mosList` order) the inputs `Dev.offIn`: its polarity's `vt0` slot
raised by `N.mosOffs.getD m`, then its `mucox` slot scaled by one plus `N.mosBetas.getD m`. Here
the elements are paired with their two offsets (`offElems`, `mosPairs`), so that every
per-device lemma of the plain DC proof applies at the device's own point `ptM p y`
(`inputsOK_inX`), and the X residual near a tube point is a tagged residual over these pairs
(`residualTagX`) whose derivative is the sum of the per-device Jacobians at their own points.
-/

namespace NetSound

open Filter Topology NetCheck Net NetCheck.Dev

variable {n r nx : ℕ} {Md : DevModel} {Cd : DevCheck}

/-! ## Elements with their offsets -/

/-- A MOS's two offsets: vt0 (V) and relative gain factor. -/
abbrev Off (nx : ℕ) := PExpr nx × PExpr nx

/-- The elements from position `i` on, each with its offsets `(vo.getD i, bo.getD i)`. -/
def offElemsFrom (vo bo : List (PExpr nx)) : ℕ → List (Elem n r nx) → List (Elem n r nx × Off nx)
  | _, [] => []
  | i, e :: es => (e, (vo.getD i (.const 0), bo.getD i (.const 0))) :: offElemsFrom vo bo (i + 1) es

/-- The elements of `N` with their offsets. -/
def offElems (N : Netlist n r nx) : List (Elem n r nx × Off nx) := offElemsFrom N.vtOff N.betaOff 0 N.elems

/-- The MOS among element–offset pairs, with their offsets. -/
def mosPairs (l : List (Elem n r nx × Off nx)) : List (Mos n r × Off nx) :=
  l.filterMap fun eo => (mosOf eo.1).map fun M => (M, eo.2)

theorem offElemsFrom_fst (vo bo : List (PExpr nx)) :
    ∀ (i : ℕ) (es : List (Elem n r nx)), (offElemsFrom vo bo i es).map Prod.fst = es
  | _, [] => rfl
  | i, e :: es => by simp [offElemsFrom, offElemsFrom_fst vo bo (i + 1) es]

theorem offElems_fst (N : Netlist n r nx) : (offElems N).map Prod.fst = N.elems :=
  offElemsFrom_fst _ _ _ _

theorem mosPairs_fst : ∀ l : List (Elem n r nx × Off nx),
    (mosPairs l).map Prod.fst = (l.map Prod.fst).filterMap mosOf
  | [] => rfl
  | eo :: l => by
    simp only [mosPairs, List.filterMap_cons, List.map_cons]
    cases h : mosOf eo.1 with
    | none => simpa [mosPairs] using mosPairs_fst l
    | some M => simpa [mosPairs] using mosPairs_fst l

theorem mosPairs_snd (vo bo : List (PExpr nx)) :
    ∀ (i : ℕ) (es : List (Elem n r nx)),
      (mosPairs (offElemsFrom vo bo i es)).map Prod.snd =
        (mosOffsFrom vo i es).zip (mosOffsFrom bo i es)
  | _, [] => rfl
  | i, e :: es => by
    simp only [offElemsFrom, mosPairs, List.filterMap_cons, mosOffsFrom]
    cases h : mosOf e with
    | none => simpa [mosPairs] using mosPairs_snd vo bo (i + 1) es
    | some M => simpa [mosPairs] using mosPairs_snd vo bo (i + 1) es

theorem mosPairs_offElems_fst (N : Netlist n r nx) :
    (mosPairs (offElems N)).map Prod.fst = N.mosList := by
  rw [mosPairs_fst, offElems_fst]; rfl

theorem mosPairs_offElems_snd (N : Netlist n r nx) :
    (mosPairs (offElems N)).map Prod.snd = N.mosOffs.zip N.mosBetas := mosPairs_snd _ _ _ _

theorem isMos_eq (e : Elem n r nx) : isMos e = (mosOf e).isSome := by
  cases e <;> rfl

/-- Sums over the element pairs with their tags: the MOS part. -/
theorem sum_zip_expandTagsP {β : Type} [AddCommMonoid β]
    (f : Elem n r nx × Off nx → Region → β) (g : Mos n r × Off nx → Region → β)
    (hf : ∀ eo t, f eo t = match mosOf eo.1 with | some M => g (M, eo.2) t | none => 0)
    (hg0 : ∀ y, g y .cutoff = 0) :
    ∀ (l : List (Elem n r nx × Off nx)) (ts : List Region),
      ((l.zip (expandTags (l.map Prod.fst) ts)).map (fun x => f x.1 x.2)).sum =
        (((mosPairs l).zip ts).map (fun y => g y.1 y.2)).sum
  | [], _ => by simp [expandTags, mosPairs]
  | eo :: l, ts => by
    have hm := isMos_eq eo.1
    cases h : mosOf eo.1 with
    | none =>
      have hi : isMos eo.1 = false := by rw [hm, h]; rfl
      have ih := sum_zip_expandTagsP f g hf hg0 l ts
      simp only [List.map_cons, expandTags, hi, Bool.false_eq_true, ↓reduceIte,
        List.zip_cons_cons, List.sum_cons, mosPairs, List.filterMap_cons, h, Option.map_none]
      rw [hf, h]
      simp only [mosPairs] at ih
      rw [ih]; simp
    | some M =>
      have hi : isMos eo.1 = true := by rw [hm, h]; rfl
      cases ts with
      | nil =>
        have ih := sum_zip_expandTagsP f g hf hg0 l []
        simp only [List.map_cons, expandTags, hi, ↓reduceIte, List.headD_nil, List.tail_nil,
          List.zip_cons_cons, List.sum_cons, mosPairs, List.filterMap_cons, h, Option.map_some,
          List.zip_nil_right, List.map_nil, List.sum_nil] at ih ⊢
        rw [hf, ih]; simp only [h, hg0, add_zero]
      | cons t ts =>
        have ih := sum_zip_expandTagsP f g hf hg0 l ts
        simp only [List.map_cons, expandTags, hi, ↓reduceIte, List.headD_cons, List.tail_cons,
          List.zip_cons_cons, List.sum_cons, mosPairs, List.filterMap_cons, h, Option.map_some]
        rw [hf, h]
        simp only [mosPairs] at ih
        rw [ih]

/-- Membership: a MOS pair with its tag in the tagged element list is in `mosPairs l` zipped
with the tags. -/
theorem mem_zip_expandTagsP :
    ∀ (l : List (Elem n r nx × Off nx)) (ts : List Region),
      ts.length = (mosPairs l).length →
      ∀ x ∈ l.zip (expandTags (l.map Prod.fst) ts), ∀ M, mosOf x.1.1 = some M →
        ((M, x.1.2), x.2) ∈ (mosPairs l).zip ts
  | [], _, _, x, h, _, _ => by simp [expandTags] at h
  | eo :: l, ts, hl, x, h, M, hM => by
    have hm := isMos_eq eo.1
    cases he : mosOf eo.1 with
    | none =>
      have hi : isMos eo.1 = false := by rw [hm, he]; rfl
      simp only [List.map_cons, expandTags, hi, Bool.false_eq_true, ↓reduceIte,
        List.zip_cons_cons, List.mem_cons] at h
      have hl' : ts.length = (mosPairs l).length := by
        simpa [mosPairs, List.filterMap_cons, he] using hl
      have hP : mosPairs (eo :: l) = mosPairs l := by simp [mosPairs, List.filterMap_cons, he]
      rcases h with rfl | h
      · simp [he] at hM
      · rw [hP]; exact mem_zip_expandTagsP l ts hl' x h M hM
    | some M' =>
      have hi : isMos eo.1 = true := by rw [hm, he]; rfl
      cases ts with
      | nil => simp [mosPairs, List.filterMap_cons, he] at hl
      | cons t ts =>
        simp only [List.map_cons, expandTags, hi, ↓reduceIte, List.headD_cons, List.tail_cons,
          List.zip_cons_cons, List.mem_cons] at h
        have hP : mosPairs (eo :: l) = (M', eo.2) :: mosPairs l := by
          simp [mosPairs, List.filterMap_cons, he]
        rw [hP, List.zip_cons_cons, List.mem_cons]
        rcases h with rfl | h
        · left
          rw [he, Option.some.injEq] at hM
          subst hM; rfl
        · right
          refine mem_zip_expandTagsP l ts ?_ x h M hM
          simpa [hP] using hl

/-- The linear part of a sum over the tagged element pairs. -/
theorem sum_zip_expandTagsP_fst {β : Type} [AddCommMonoid β] (h : Elem n r nx → β)
    (l : List (Elem n r nx × Off nx)) (ts : List Region) :
    ((l.zip (expandTags (l.map Prod.fst) ts)).map (fun x => h x.1.1)).sum =
      ((l.map Prod.fst).map h).sum := by
  have e := List.map_fst_zip (l₁ := l) (l₂ := expandTags (l.map Prod.fst) ts)
    (by rw [length_expandTags, List.length_map])
  conv_rhs => rw [← e]
  simp [List.map_map, Function.comp_def]

/-- A `mapIdx` sum from position `i0` as a sum over the element pairs. -/
theorem mapIdx_sum_offElemsFrom {β : Type} [AddCommMonoid β] (vo bo : List (PExpr nx))
    (F : ℕ → Elem n r nx → β) (G : Elem n r nx × Off nx → β)
    (hFG : ∀ k e, F k e = G (e, (vo.getD k (.const 0), bo.getD k (.const 0)))) :
    ∀ (es : List (Elem n r nx)) (i0 : ℕ),
      (es.mapIdx fun j e => F (i0 + j) e).sum = ((offElemsFrom vo bo i0 es).map G).sum
  | [], _ => by simp [offElemsFrom]
  | e :: es, i0 => by
    have h2 : (es.mapIdx fun j e => F (i0 + (j + 1)) e) =
        es.mapIdx fun j e => F (i0 + 1 + j) e := by
      congr 1; funext j e; congr 1; omega
    rw [List.mapIdx_cons, List.sum_cons, offElemsFrom, List.map_cons, List.sum_cons, Nat.add_zero,
      h2, mapIdx_sum_offElemsFrom vo bo F G hFG es (i0 + 1), hFG]

/-! ## Parameter points -/

theorem srcVal_vtAdd (p : Params nx) (pol : Pol) (δ : ℝ) (s : SrcVal nx) :
    srcVal (p.vtAdd pol δ) s = srcVal p s := by
  cases s <;> cases pol <;> rfl

theorem volt_vtAdd (N : Netlist n r nx) (p : Params nx) (pol : Pol) (δ : ℝ) :
    volt N (p.vtAdd pol δ) = volt N p := by
  funext v a
  cases a <;> simp [volt, srcVal_vtAdd]

theorem vtAdd_T (p : Params nx) (pol : Pol) (δ : ℝ) : (p.vtAdd pol δ).T = p.T := by
  cases pol <;> rfl

theorem thetaOf_vtAdd (N : Netlist n r nx) (p : Params nx) (pol : Pol) (δ : ℝ) :
    thetaOf N (p.vtAdd pol δ) = thetaOf N p := by
  simp [thetaOf, vtAdd_T]

theorem pvec_vtAdd (p : Params nx) (pol : Pol) (δ : ℝ) (j : ℕ) :
    pvec (p.vtAdd pol δ) j = pvec p j + if j = polBase pol + 1 then δ else 0 := by
  by_cases hj : j < 7 + nx
  · by_cases h7 : j < 7
    · have h1 := pvec_castAdd (p.vtAdd pol δ) ⟨j, h7⟩
      have h2 := pvec_castAdd p ⟨j, h7⟩
      simp only at h1 h2
      rw [h1, h2]
      cases pol <;> interval_cases j <;> simp [Params.vtAdd, polBase]
    · obtain ⟨k, rfl⟩ : ∃ k : Fin nx, j = 7 + k.val := ⟨⟨j - 7, by omega⟩, by simp; omega⟩
      have hne : ¬ 7 + k.val = polBase pol + 1 := by cases pol <;> simp [polBase] <;> omega
      rw [pvec_ext, pvec_ext]
      cases pol <;> simp [Params.vtAdd, hne]
  · have : ¬ j = polBase pol + 1 := by cases pol <;> simp [polBase] <;> omega
    simp [pvec, hj, this]

theorem srcVal_muScale (p : Params nx) (pol : Pol) (δ : ℝ) (s : SrcVal nx) :
    srcVal (p.muScale pol δ) s = srcVal p s := by
  cases s <;> cases pol <;> rfl

theorem volt_muScale (N : Netlist n r nx) (p : Params nx) (pol : Pol) (δ : ℝ) :
    volt N (p.muScale pol δ) = volt N p := by
  funext v a
  cases a <;> simp [volt, srcVal_muScale]

theorem muScale_T (p : Params nx) (pol : Pol) (δ : ℝ) : (p.muScale pol δ).T = p.T := by
  cases pol <;> rfl

theorem thetaOf_muScale (N : Netlist n r nx) (p : Params nx) (pol : Pol) (δ : ℝ) :
    thetaOf N (p.muScale pol δ) = thetaOf N p := by
  simp [thetaOf, muScale_T]

theorem pvec_muScale (p : Params nx) (pol : Pol) (δ : ℝ) (j : ℕ) :
    pvec (p.muScale pol δ) j = if j = polBase pol then pvec p j * (1 + δ) else pvec p j := by
  by_cases hj : j < 7 + nx
  · by_cases h7 : j < 7
    · have h1 := pvec_castAdd (p.muScale pol δ) ⟨j, h7⟩
      have h2 := pvec_castAdd p ⟨j, h7⟩
      simp only at h1 h2
      rw [h1, h2]
      cases pol <;> interval_cases j <;> simp [Params.muScale, polBase]
    · obtain ⟨k, rfl⟩ : ∃ k : Fin nx, j = 7 + k.val := ⟨⟨j - 7, by omega⟩, by simp; omega⟩
      have hne : ¬ 7 + k.val = polBase pol := by cases pol <;> simp [polBase] <;> omega
      rw [pvec_ext, pvec_ext]
      cases pol <;> simp [Params.muScale, hne]
  · have : ¬ j = polBase pol := by cases pol <;> simp [polBase] <;> omega
    simp [pvec, hj, this]

theorem eval_vtAdd (p : Params nx) (pol : Pol) (δ : ℝ) :
    ∀ o : PExpr nx, o.eval (p.vtAdd pol δ) = o.eval p
  | .const _ => rfl
  | .ext k => by cases pol <;> rfl
  | .add a b => by simp [PExpr.eval, eval_vtAdd p pol δ a, eval_vtAdd p pol δ b]
  | .sub a b => by simp [PExpr.eval, eval_vtAdd p pol δ a, eval_vtAdd p pol δ b]
  | .mul a b => by simp [PExpr.eval, eval_vtAdd p pol δ a, eval_vtAdd p pol δ b]

/-- The point of an element with its offset: a MOS at its polarity's shifted `vt0`. -/
noncomputable def ptE (p : Params nx) (eo : Elem n r nx × Off nx) : Params nx :=
  match eo.1 with
  | .mos _ _ pol _ _ _ _ _ _ => (p.vtAdd pol (eo.2.1.eval p)).muScale pol (eo.2.2.eval p)
  | _ => p

/-- The point of a MOS with its offset. -/
noncomputable def ptM (p : Params nx) (y : Mos n r × Off nx) : Params nx :=
  (p.vtAdd y.1.pol (y.2.1.eval p)).muScale y.1.pol (y.2.2.eval p)

theorem ptE_mos (p : Params nx) {eo : Elem n r nx × Off nx} {M : Mos n r}
    (h : mosOf eo.1 = some M) : ptE p eo = ptM p (M, eo.2) := by
  rcases eo with ⟨⟨name, model, pol, d, g, s, b, wl, l⟩ | _ | _ | _, o⟩
  all_goals simp [mosOf] at h
  subst h; rfl

theorem ptE_none (p : Params nx) {eo : Elem n r nx × Off nx} (h : mosOf eo.1 = none) :
    ptE p eo = p := by
  rcases eo with ⟨⟨name, model, pol, d, g, s, b, wl, l⟩ | _ | _ | _, o⟩
  all_goals simp [mosOf] at h
  all_goals rfl

theorem volt_ptE (N : Netlist n r nx) (p : Params nx) (eo : Elem n r nx × Off nx) :
    volt N (ptE p eo) = volt N p := by
  rcases eo with ⟨⟨name, model, pol, d, g, s, b, wl, l⟩ | _ | _ | _, o⟩
  · show volt N ((p.vtAdd pol _).muScale pol _) = _
    rw [volt_muScale, volt_vtAdd]
  all_goals rfl

theorem volt_ptM (N : Netlist n r nx) (p : Params nx) (y : Mos n r × Off nx) :
    volt N (ptM p y) = volt N p := by
  simp only [ptM, volt_muScale, volt_vtAdd]

theorem pAt_eq_ptE (N : Netlist n r nx) (p : Params nx) (j : ℕ) (e : Elem n r nx) :
    pAt N p j e = ptE p (e, (N.vtOff.getD j (.const 0), N.betaOff.getD j (.const 0))) := by
  cases e <;> rfl

/-! ## Shifted inputs -/

/-- The inputs of a MOS with its offsets (`Inputs.vtShift` at its polarity's `vt0`, then
`Inputs.muShift` at its `mucox`). -/
def inX {α : Type} (ar : Ar α) (I : Inputs α) (y : Mos n r × Off nx) : Inputs α :=
  (I.vtShift ar (polBase y.1.pol) y.2.1).muShift ar (polBase y.1.pol) y.2.2

/-- The shifted inputs enclose the shifted point (spec §16.3). -/
theorem inputsOK_vtShift {α : Type} {ar : Ar α} {σ : ℕ → ℝ} {Lb : ℕ} {G : α → ℝ → Prop}
    (hok : ArOK ar σ Lb G) {I : Inputs α} {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ}
    (hI : InputsOK ar G I N p v) (pol : Pol) (o : PExpr nx)
    (hlen : polBase pol + 1 < I.P.length) :
    InputsOK ar G (I.vtShift ar (polBase pol) o) N (p.vtAdd pol (o.eval p)) v := by
  unfold Inputs.vtShift
  split_ifs with ho
  · subst ho
    have : (PExpr.const 0 : PExpr nx).eval p = 0 := by simp [PExpr.eval]
    rw [this, vtAdd_zero]; exact hI
  · refine ⟨fun j => ?_, ?_, hI.X, ?_⟩
    · rw [pvec_vtAdd]
      have h0 := hI.P j
      by_cases hl : j < I.P.length
      · rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_mapIdx]
        rw [List.getD_eq_getElem _ _ hl] at h0
        split_ifs with hj
        · exact hok.add h0 (pform_ok hok hI o)
        · simpa using h0
      · rw [List.getD_eq_default _ _ (by simpa using hl)]
        rw [List.getD_eq_default _ _ (by omega)] at h0
        split_ifs with hj
        · omega
        · simpa using h0
    · simpa [thetaOf_vtAdd] using hI.TH
    · simpa [vtAdd_T] using hI.Tm

theorem vtShift_P_length {α : Type} (ar : Ar α) (I : Inputs α) (pb : ℕ) (o : PExpr nx) :
    (I.vtShift ar pb o).P.length = I.P.length := by
  unfold Inputs.vtShift; split_ifs <;> simp

/-- The gain-scaled inputs enclose the gain-scaled point (spec §16.3). -/
theorem inputsOK_muShift {α : Type} {ar : Ar α} {σ : ℕ → ℝ} {Lb : ℕ} {G : α → ℝ → Prop}
    (hok : ArOK ar σ Lb G) {I : Inputs α} {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ}
    (hI : InputsOK ar G I N p v) (pol : Pol) (o : PExpr nx)
    (hlen : polBase pol < I.P.length) :
    InputsOK ar G (I.muShift ar (polBase pol) o) N (p.muScale pol (o.eval p)) v := by
  unfold Inputs.muShift
  split_ifs with ho
  · subst ho
    have : (PExpr.const 0 : PExpr nx).eval p = 0 := by simp [PExpr.eval]
    rw [this, muScale_zero]; exact hI
  · refine ⟨fun j => ?_, ?_, hI.X, ?_⟩
    · rw [pvec_muScale]
      have h0 := hI.P j
      by_cases hl : j < I.P.length
      · rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_mapIdx]
        rw [List.getD_eq_getElem _ _ hl] at h0
        split_ifs with hj
        · refine G_congr (hok.mul h0 (hok.addConst NetCheck.D (pform_ok hok hI o))) ?_
          rw [ofFx_D]; ring
        · simpa using h0
      · rw [List.getD_eq_default _ _ (by simpa using hl)]
        rw [List.getD_eq_default _ _ (by omega)] at h0
        split_ifs with hj
        · omega
        · simpa using h0
    · simpa [thetaOf_muScale] using hI.TH
    · simpa [muScale_T] using hI.Tm

theorem inputsOK_inX {α : Type} {ar : Ar α} {σ : ℕ → ℝ} {Lb : ℕ} {G : α → ℝ → Prop}
    (hok : ArOK ar σ Lb G) {I : Inputs α} {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ}
    (hI : InputsOK ar G I N p v) (hlen : 4 < I.P.length) (y : Mos n r × Off nx) :
    InputsOK ar G (inX ar I y) N (ptM p y) v := by
  have h1 := inputsOK_vtShift hok hI y.1.pol y.2.1 (by cases y.1.pol <;> simp [polBase] <;> omega)
  have h2 := inputsOK_muShift hok h1 y.1.pol y.2.2
    (by rw [vtShift_P_length]; cases y.1.pol <;> simp [polBase] <;> omega)
  rw [eval_vtAdd] at h2
  exact h2

/-! ## The checker's per-MOS inputs by offset -/

theorem drop_cons_getD {β : Type} {l : List β} {j : ℕ} {a : β} {t : List β} (d : β)
    (h : l.drop j = a :: t) : l.getD j d = a ∧ l.drop (j + 1) = t := by
  have hj : j < l.length := by
    have := congrArg List.length h; simp at this; omega
  rw [List.drop_eq_getElem_cons hj, List.cons.injEq] at h
  exact ⟨by rw [List.getD_eq_getElem _ _ hj, h.1], h.2⟩

theorem drop_zip_cons {β γ : Type} {l1 : List β} {l2 : List γ} {j : ℕ} {a : β} {b : γ}
    {t : List (β × γ)} (c1 : β) (c2 : γ) (h : (l1.zip l2).drop j = (a, b) :: t) :
    l1.getD j c1 = a ∧ l2.getD j c2 = b ∧ (l1.zip l2).drop (j + 1) = t := by
  have hj : j < (l1.zip l2).length := by
    by_contra hc
    rw [List.drop_eq_nil_of_le (by omega)] at h
    simp at h
  have h1 : j < l1.length := by rw [List.length_zip] at hj; omega
  have h2 : j < l2.length := by rw [List.length_zip] at hj; omega
  rw [List.drop_eq_getElem_cons hj, List.cons.injEq, List.getElem_zip, Prod.mk.injEq] at h
  exact ⟨by rw [List.getD_eq_getElem _ _ h1, h.1.1], by rw [List.getD_eq_getElem _ _ h2, h.1.2],
    h.2⟩

theorem offIn_eq {α : Type} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) {j : ℕ}
    {y : Mos n r × Off nx} {ys : List (Mos n r × Off nx)}
    (h : (y :: ys).map Prod.snd = (N.mosOffs.zip N.mosBetas).drop j) :
    Dev.offIn ar N I j y.1 = inX ar I y ∧ ys.map Prod.snd = (N.mosOffs.zip N.mosBetas).drop (j + 1) := by
  have h' : (N.mosOffs.zip N.mosBetas).drop j = (y.2.1, y.2.2) :: ys.map Prod.snd := by
    rw [← h]; rfl
  obtain ⟨h1, h2, h3⟩ := drop_zip_cons (.const 0) (.const 0) h'
  refine ⟨?_, h3.symm⟩
  unfold Dev.offIn inX
  rw [h1, h2]

theorem mapIdx_offIn {α β : Type} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α)
    (f : Inputs α → Mos n r → β) :
    ∀ (ys : List (Mos n r × Off nx)) (j : ℕ), ys.map Prod.snd = (N.mosOffs.zip N.mosBetas).drop j →
      (ys.map Prod.fst).mapIdx (fun m M => f (Dev.offIn ar N I (j + m) M) M) =
        ys.map (fun y => f (inX ar I y) y.1)
  | [], _, _ => rfl
  | y :: ys, j, h => by
    obtain ⟨h1, h2⟩ := offIn_eq ar N I h
    have ih := mapIdx_offIn ar N I f ys (j + 1) h2
    have e : (ys.map Prod.fst).mapIdx (fun m M => f (Dev.offIn ar N I (j + (m + 1)) M) M) =
        (ys.map Prod.fst).mapIdx (fun m M => f (Dev.offIn ar N I (j + 1 + m) M) M) := by
      congr 1; funext m M; rw [show j + (m + 1) = j + 1 + m by omega]
    rw [List.map_cons, List.mapIdx_cons, e, ih, Nat.add_zero, h1, List.map_cons]

theorem devFormsX_eq {α : Type} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) :
    Dev.devFormsX Cd ar N I =
      (mosPairs (offElems N)).map (fun y => Cd.dv ar (devIn Cd ar N (inX ar I y) y.1)) := by
  have h := mapIdx_offIn ar N I (fun J M => Cd.dv ar (devIn Cd ar N J M))
    (mosPairs (offElems N)) 0 (by rw [mosPairs_offElems_snd]; rfl)
  rw [mosPairs_offElems_fst] at h
  simpa [Dev.devFormsX] using h

/-! ## The X residual over the element pairs, and its tagged form -/

theorem residualX_eq_pairs (Md : DevModel) (Dd : DiodeModel) (N : Netlist n r nx)
    (p : Params nx) (v : Fin n → ℝ) (i : Fin n) :
    residualX Md Dd N p v i =
      ((offElems N).map (fun eo => elemOutM Md N (ptE p eo) (volt N p v) i eo.1)).sum +
        ((brList Dd N).map (brOut p (volt N p v) i)).sum := by
  simp only [residualX]
  congr 1
  have h := mapIdx_sum_offElemsFrom N.vtOff N.betaOff
    (fun j e => elemOutM Md N (pAt N p j e) (volt N p v) i e)
    (fun eo => elemOutM Md N (ptE p eo) (volt N p v) i eo.1)
    (fun k e => by simp only [pAt_eq_ptE]) N.elems 0
  simpa [offElems] using h

/-- The X residual's element part with each MOS replaced by its tagged region current, each
element at its own point. -/
noncomputable def residualTagX (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx)
    (regs : List Region) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (((offElems N).zip (expandTags ((offElems N).map Prod.fst) regs)).map
    (fun x => elemOutTagM Kt N (ptE p x.1) (volt N p v) i x.2 x.1.1)).sum

/-- Every MOS satisfies the strict guard of its tag at its own point. -/
def GuardsX (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx) (regs : List Region)
    (v : Fin n → ℝ) : Prop :=
  ∀ x ∈ (offElems N).zip (expandTags ((offElems N).map Prod.fst) regs),
    elemGuardM Kt N (ptE p x.1) (volt N p v) x.2 x.1.1

theorem list_out_eventuallyEqX (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx)
    (x0 : Fin n → ℝ) :
    ∀ (l : List (Elem n r nx × Off nx)) (tags : List Region), tags.length = l.length →
      (∀ x ∈ l.zip tags, elemGuardM Kt N (ptE p x.1) (volt N p x0) x.2 x.1.1) →
      (fun x : Fin n → ℝ => fun i =>
          (l.map (fun eo => elemOutM Md N (ptE p eo) (volt N p x) i eo.1)).sum)
        =ᶠ[𝓝 x0] fun x => fun i =>
          ((l.zip tags).map (fun y => elemOutTagM Kt N (ptE p y.1) (volt N p x) i y.2 y.1.1)).sum
  | [], _, _, _ => Eventually.of_forall fun _ => by funext i; simp
  | _ :: _, [], hlen, _ => by simp at hlen
  | eo :: l, t :: ts, hlen, hg => by
    have hg1 := hg (eo, t) (by simp)
    rw [← volt_ptE N p eo] at hg1
    have h1 := elem_out_eventuallyEqM Kt N (ptE p eo) t eo.1 x0 hg1
    rw [volt_ptE] at h1
    have h2 := list_out_eventuallyEqX Kt N p x0 l ts (by simpa using hlen)
      (fun x hx => hg x (by simp [hx]))
    filter_upwards [h1, h2] with x hx1 hx2
    funext i
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [congrFun hx1 i, congrFun hx2 i]

/-- Strict guards at `x` ⇒ the X residual equals the tagged residual plus the branch sum near
`x`. -/
theorem residualX_eventuallyEq (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx)
    (regs : List Region) (x : Fin n → ℝ) (hg : GuardsX Kt N p regs x) :
    residualX Md Net.Dev.Shockley.model N p =ᶠ[𝓝 x]
      fun v => residualTagX Kt N p regs v + brSum N p v := by
  have h := list_out_eventuallyEqX (Md := Md) Kt N p x (offElems N) _
    (by rw [length_expandTags, List.length_map]) hg
  filter_upwards [h] with v hv
  funext i
  rw [residualX_eq_pairs, congrFun hv i]
  rfl

theorem elemOutTagM_differentiable (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx)
    (reg : Region) (e : Elem n r nx) :
    Differentiable ℝ (fun x : Fin n → ℝ => fun i => elemOutTagM Kt N p (volt N p x) i reg e) := by
  have hv : ∀ a : Node n r, Differentiable ℝ (fun x : Fin n → ℝ => volt N p x a) := fun a => by
    cases a with
    | gnd => exact differentiable_const _
    | rail j => exact differentiable_const _
    | free i => exact differentiable_apply i
  have hbr : ∀ (P : Md.P) (T : ℝ) (reg : Region),
      Differentiable ℝ (fun b : Env.Bias => Kt.br P T b reg) :=
    fun P T reg b => (Kt.br_deriv P T b reg).differentiableAt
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

theorem residualTagX_differentiable (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx)
    (regs : List Region) : Differentiable ℝ (residualTagX Kt N p regs) := by
  have hl : ∀ lp : List ((Elem n r nx × Off nx) × Region), Differentiable ℝ
      (fun x : Fin n → ℝ => fun i =>
        (lp.map (fun y => elemOutTagM Kt N (ptE p y.1) (volt N p x) i y.2 y.1.1)).sum) := by
    intro lp
    induction lp with
    | nil => simp
    | cons y lp ih =>
      simp only [List.map_cons, List.sum_cons]
      have h := elemOutTagM_differentiable Kt N (ptE p y.1) y.2 y.1.1
      rw [volt_ptE] at h
      exact h.add ih
  exact hl _

theorem residualTagX_line_hasDerivAt (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx)
    (regs : List Region) (x : Fin n → ℝ) (k : Fin n) (hb : ∀ M ∈ N.mosList, M.b.idx = none)
    (i : Fin n) :
    HasDerivAt (fun t : ℝ => residualTagX Kt N p regs (x + t • Pi.single k 1) i)
      ((((offElems N).zip (expandTags ((offElems N).map Prod.fst) regs)).map
        (fun y => elemJacM Kt N (ptE p y.1) (volt N p x) i.val k.val y.2 y.1.1)).sum) 0 := by
  simp only [residualTagX]
  have : ∀ l : List ((Elem n r nx × Off nx) × Region), (∀ y ∈ l, y.1.1 ∈ N.elems) →
      HasDerivAt (fun t : ℝ => (l.map (fun y =>
        elemOutTagM Kt N (ptE p y.1) (volt N p (x + t • Pi.single k 1)) i y.2 y.1.1)).sum)
        ((l.map (fun y => elemJacM Kt N (ptE p y.1) (volt N p x) i.val k.val y.2 y.1.1)).sum)
        0 := by
    intro l hl
    induction l with
    | nil => simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    | cons y l ih =>
      simp only [List.map_cons, List.sum_cons]
      have hM : ∀ M, mosOf y.1.1 = some M → M.b.idx = none := fun M hM =>
        hb M (List.mem_filterMap.mpr ⟨y.1.1, hl y (by simp), hM⟩)
      have h := elemOutTagM_hasDerivAt Kt N (ptE p y.1) x k y.1.1 hM y.2 i
      rw [volt_ptE] at h
      exact h.add (ih fun z hz => hl z (by simp [hz]))
  refine this _ (fun y h => ?_)
  rw [← offElems_fst N]
  exact List.mem_map_of_mem (List.of_mem_zip h).1

/-- The Jacobian of the tagged X residual: each MOS's at its own point, then the resistors. -/
theorem fderiv_residualTagX_eq (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx)
    (regs : List Region) (x : Fin n → ℝ) (hb : ∀ M ∈ N.mosList, M.b.idx = none) (i k : Fin n) :
    fderiv ℝ (residualTagX Kt N p regs) x (Pi.single k 1) i =
      (((mosPairs (offElems N)).zip regs).map
          (fun yt => mosJacM Kt N (ptM p yt.1) (volt N p x) yt.1.1 yt.2 i.val k.val)).sum +
        (N.elems.map (linJac i.val k.val)).sum := by
  have hF := (residualTagX_differentiable Kt N p regs x).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => x + t • (Pi.single k 1 : Fin n → ℝ)) (Pi.single k 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k 1 : Fin n → ℝ)).const_add x
  have hc := hF.comp_hasDerivAt_of_eq 0 hl (by simp)
  rw [((hasDerivAt_pi.mp hc) i).unique (residualTagX_line_hasDerivAt Kt N p regs x k hb i)]
  simp only [elemJacM]
  rw [List.sum_map_add]
  congr 1
  · exact sum_zip_expandTagsP
      (fun y t => match mosOf y.1 with
        | some M => mosJacM Kt N (ptE p y) (volt N p x) M t i.val k.val | none => 0)
      (fun y t => mosJacM Kt N (ptM p y) (volt N p x) y.1 t i.val k.val)
      (fun eo t => by
        cases h : mosOf eo.1 with
        | none => rfl
        | some M => simp only [ptE_mos p h])
      (fun y => mosJacM_cutoff Kt N _ _ _ _ _) (offElems N) regs
  · rw [sum_zip_expandTagsP_fst (fun e => linJac i.val k.val e), offElems_fst]

theorem linOut_ptE (N : Netlist n r nx) (p : Params nx) (V : Node n r → ℝ) (i : Fin n)
    (eo : Elem n r nx × Off nx) : linOut N (ptE p eo) V i eo.1 = linOut N p V i eo.1 := by
  rcases eo with ⟨⟨name, model, pol, d, g, s, b, wl, l⟩ | _ | _ | _, o⟩ <;> rfl

theorem residualTagX_split (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx)
    (regs : List Region) (v : Fin n → ℝ) (i : Fin n) :
    residualTagX Kt N p regs v i =
      (((mosPairs (offElems N)).zip regs).map
          (fun yt => mosOutM Kt N (ptM p yt.1) (volt N p v) yt.1.1 yt.2 i)).sum +
        (N.elems.map (linOut N p (volt N p v) i)).sum := by
  simp only [residualTagX]
  rw [List.map_congr_left (fun y _ => elemOutTagM_split Kt N (ptE p y.1) (volt N p v) i y.2 y.1.1),
    List.sum_map_add]
  congr 1
  · exact sum_zip_expandTagsP
      (fun y t => match mosOf y.1 with
        | some M => mosOutM Kt N (ptE p y) (volt N p v) M t i | none => 0)
      (fun y t => mosOutM Kt N (ptM p y) (volt N p v) y.1 t i)
      (fun eo t => by
        cases h : mosOf eo.1 with
        | none => rfl
        | some M => simp only [ptE_mos p h])
      (fun y => mosOutM_cutoff Kt N _ _ _ i) (offElems N) regs
  · rw [List.map_congr_left (fun y _ => linOut_ptE N p (volt N p v) i y.1),
      sum_zip_expandTagsP_fst (linOut N p (volt N p v) i), offElems_fst]

/-! ## Membership helpers -/

theorem mem_offElemsFrom (vo bo : List (PExpr nx)) :
    ∀ (es : List (Elem n r nx)) (i0 j : ℕ) (hj : j < es.length),
      (es[j], (vo.getD (i0 + j) (.const 0), bo.getD (i0 + j) (.const 0))) ∈
        offElemsFrom vo bo i0 es
  | [], _, _, hj => by simp at hj
  | e :: es, i0, 0, _ => by simp [offElemsFrom]
  | e :: es, i0, j + 1, hj => by
    have := mem_offElemsFrom vo bo es (i0 + 1) j (by simpa using hj)
    rw [show i0 + 1 + j = i0 + (j + 1) by omega] at this
    simp only [offElemsFrom, List.getElem_cons_succ, List.mem_cons]
    exact Or.inr this

theorem mem_offElems (N : Netlist n r nx) (j : ℕ) (hj : j < N.elems.length) :
    (N.elems[j], (N.vtOff.getD j (.const 0), N.betaOff.getD j (.const 0))) ∈ offElems N := by
  simpa [offElems] using mem_offElemsFrom N.vtOff N.betaOff N.elems 0 j hj

theorem mem_mosPairs {l : List (Elem n r nx × Off nx)} {eo : Elem n r nx × Off nx}
    {M : Mos n r} (he : eo ∈ l) (hM : mosOf eo.1 = some M) : (M, eo.2) ∈ mosPairs l :=
  List.mem_filterMap.mpr ⟨eo, he, by simp [hM]⟩

theorem mosOk_of_pairs {N : Netlist n r nx} (hmos : ∀ M ∈ N.mosList, mosOk M = true)
    {y : Mos n r × Off nx} (hy : y ∈ mosPairs (offElems N)) : mosOk y.1 = true :=
  hmos y.1 (by rw [← mosPairs_offElems_fst]; exact List.mem_map_of_mem hy)

theorem regionGuards_memG {β : Type} (f : β → NetCheck.Form × NetCheck.Form) :
    ∀ (ys : List β) (ts : List Region) (y : β) (t : Region), (y, t) ∈ ys.zip ts →
      ∀ x ∈ Cd.guards t (f y), x ∈ Dev.regionGuards Cd ts (ys.map f)
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | y' :: ys, t' :: ts, y, t, h => by
    intro x hx
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    simp only [List.map_cons, Dev.regionGuards, List.mem_append]
    rcases h with ⟨rfl, rfl⟩ | h
    · exact Or.inl hx
    · exact Or.inr (regionGuards_memG f ys ts y t h x hx)

theorem specsAll_memG {β : Type} (ex : List String) (dm mg : ℤ) (fm : β → Mos n r)
    (f : β → NetCheck.Form × NetCheck.Form) :
    ∀ ys : List β, Dev.specsAll Cd ex dm mg (ys.map fm) (ys.map f) = true →
      ∀ y ∈ ys, Dev.specAt Cd ex dm mg (fm y) (f y) = true
  | [], _ => by simp
  | y :: ys, h => by
    simp only [List.map_cons, Dev.specsAll, Bool.and_eq_true] at h
    intro y' hy'
    rcases List.mem_cons.mp hy' with rfl | hm
    · exact h.1
    · exact specsAll_memG ex dm mg fm f ys h.2 y' hm

theorem elemGuardM_none (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx)
    (V : Node n r → ℝ) (t : Region) {e : Elem n r nx} (h : mosOf e = none) :
    elemGuardM Kt N p V t e := by
  cases e <;> simp [mosOf] at h <;> trivial

theorem headroom_none (Md : DevModel) (N : Netlist n r nx) (Sp : Spec n) (p : Params nx)
    (V : Node n r → ℝ) {e : Elem n r nx} (h : mosOf e = none) : MeetsHeadroomM Md N Sp p V e := by
  cases e <;> simp [mosOf] at h <;> trivial

/-! ## One MOS: guard and headroom from its inputs -/

section One

variable (Kt : Contract Md Cd)
  {N₀ : Netlist n r nx} {p₀ : Params nx} {v : Fin n → ℝ} {I : Inputs NetCheck.Form}
  {σ : ℕ → ℝ} {L0 Lt : ℕ}

theorem guard_one (hσ : Val σ) (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N₀ p₀ v)
    {e : Elem n r nx} {M : Mos n r} (he : mosOf e = some M) (hM : mosOk M = true) (t : Region)
    (hg : ∀ x ∈ Cd.guards t (Cd.dv (tubeAr L0 Lt) (devIn Cd (tubeAr L0 Lt) N₀ I M)), 0 < x) :
    elemGuardM Kt N₀ p₀ (volt N₀ p₀ v) t e := by
  rcases e with ⟨name, model, pol, d, g, s, b, wl, l⟩ | _ | _ | _
  all_goals simp [mosOf] at he
  subst he
  obtain ⟨hd, hv, -⟩ := Kt.forms_ok (tubeAr_ok hσ L0 Lt)
    (devInOK_of_inputsOK Kt (tubeAr_ok hσ L0 Lt) hI hM)
  exact Kt.guards_ok hσ hd hv hg

include Kt in
theorem headroom_one {Sp : Spec n} (hσ : Val σ)
    (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N₀ p₀ v)
    {e : Elem n r nx} {M : Mos n r} (he : mosOf e = some M) (hM : mosOk M = true)
    (hsp : Dev.specAt Cd Sp.triodeByDesign (fromRatioUp Sp.dMin.num Sp.dMin.den)
      (fromRatioUp Sp.margin.num Sp.margin.den) M
      (Cd.dv (tubeAr L0 Lt) (devIn Cd (tubeAr L0 Lt) N₀ I M)) = true) :
    MeetsHeadroomM Md N₀ Sp p₀ (volt N₀ p₀ v) e := by
  rcases e with ⟨name, model, pol, d, g, s, b, wl, l⟩ | _ | _ | _
  all_goals simp [mosOf] at he
  subst he
  set M : Mos n r := ⟨name, pol, d, g, s, b, wl, l⟩
  obtain ⟨hd, hv, -⟩ := Kt.forms_ok (tubeAr_ok hσ L0 Lt)
    (devInOK_of_inputsOK Kt (tubeAr_ok hσ L0 Lt) hI hM)
  simp only [Dev.specAt, Bool.or_eq_true] at hsp
  rcases hsp with hx | hsp
  · exact Or.inl (by simpa using hx)
  · right
    show ((Sp.dMin : ℚ) : ℝ) ≤ Md.vdsat (devP Md N₀ p₀ M.pol M.wl M.l) p₀.T
        (mosBias M (volt N₀ p₀ v)) ∧
      Md.vdsat (devP Md N₀ p₀ M.pol M.wl M.l) p₀.T (mosBias M (volt N₀ p₀ v)) +
        ((Sp.margin : ℚ) : ℝ) ≤ (mosBias M (volt N₀ p₀ v)).vds
    have key : ofFx (fromRatioUp Sp.dMin.num Sp.dMin.den) ≤
          Md.vdsat (devP Md N₀ p₀ M.pol M.wl M.l) p₀.T (mosBias M (volt N₀ p₀ v)) ∧
        Md.vdsat (devP Md N₀ p₀ M.pol M.wl M.l) p₀.T (mosBias M (volt N₀ p₀ v)) +
          ofFx (fromRatioUp Sp.margin.num Sp.margin.den) ≤ (mosBias M (volt N₀ p₀ v)).vds :=
      Kt.spec_ok hσ hd hv hsp
    have hden : ∀ q : ℚ, (0 : ℤ) < (q.den : ℤ) := fun q => by exact_mod_cast q.den_pos
    have e1 := le_fromRatioUp Sp.dMin.num (hden Sp.dMin)
    have e2 := le_fromRatioUp Sp.margin.num (hden Sp.margin)
    rw [← rat_cast_eq] at e1 e2
    exact ⟨e1.trans key.1, by linarith [key.2]⟩

end One

/-! ## Guards and headroom of the X check at every device's own point -/

section Spec

variable (Kt : Contract Md Cd)
  {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ} {I : Inputs NetCheck.Form}
  {σ : ℕ → ℝ} {L0 Lt : ℕ}

theorem guardsX_of_inputs {regs : List Region} (hσ : Val σ)
    (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N p v) (hPl : 4 < I.P.length)
    (hmos : ∀ M ∈ N.mosList, mosOk M = true) (hlen : regs.length = N.mosList.length)
    (hg : ∀ x ∈ Dev.regionGuards Cd regs (Dev.devFormsX Cd (tubeAr L0 Lt) N I), 0 < x) :
    GuardsX Kt N p regs v := by
  rw [devFormsX_eq] at hg
  intro x hx
  cases hM : mosOf x.1.1 with
  | none => exact elemGuardM_none Kt N _ _ _ hM
  | some M =>
    have hmem := mem_zip_expandTagsP (offElems N) regs
      (by rw [hlen, ← mosPairs_offElems_fst, List.length_map]) x hx M hM
    have hy := (List.of_mem_zip hmem).1
    have hI' := inputsOK_inX (tubeAr_ok hσ L0 Lt) hI hPl (M, x.1.2)
    rw [ptE_mos p hM]
    have := guard_one Kt hσ hI' hM (mosOk_of_pairs hmos hy) x.2
      (fun z hz => hg z (regionGuards_memG _ _ regs _ _ hmem z hz))
    rwa [volt_ptM] at this

include Kt in
theorem headroomX_of_inputs {Sp : Spec n} (hσ : Val σ)
    (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N p v) (hPl : 4 < I.P.length)
    (hmos : ∀ M ∈ N.mosList, mosOk M = true)
    (hs : Dev.specsAll Cd Sp.triodeByDesign (fromRatioUp Sp.dMin.num Sp.dMin.den)
      (fromRatioUp Sp.margin.num Sp.margin.den) N.mosList
      (Dev.devFormsX Cd (tubeAr L0 Lt) N I) = true) :
    ∀ j (h : j < N.elems.length),
      MeetsHeadroomM Md N Sp (pAt N p j N.elems[j]) (volt N p v) N.elems[j] := by
  rw [devFormsX_eq, ← mosPairs_offElems_fst] at hs
  have hsp := specsAll_memG _ _ _ Prod.fst _ _ hs
  intro j hj
  rw [pAt_eq_ptE]
  cases hM : mosOf N.elems[j] with
  | none => exact headroom_none Md N Sp _ _ hM
  | some M =>
    have hy := mem_mosPairs (mem_offElems N j hj) hM
    have hI' := inputsOK_inX (tubeAr_ok hσ L0 Lt) hI hPl
      (M, (N.vtOff.getD j (.const 0), N.betaOff.getD j (.const 0)))
    rw [ptE_mos p (eo := (N.elems[j], (N.vtOff.getD j (.const 0), N.betaOff.getD j (.const 0))))
      hM]
    have := headroom_one Kt hσ hI' hM (mosOk_of_pairs hmos hy) (hsp _ hy)
    rwa [volt_ptM] at this

end Spec

/-! ## The MOS part of the passes, each device on its own inputs -/

section Bounded

variable (Kt : Contract Md Cd) {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ}

theorem mosJsX_ok_bnd {I : Inputs NetCheck.Form} {σ : ℕ → ℝ} {L0 Lt : ℕ} (hσ : Val σ)
    (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N p v) (hLt : L0 ≤ Lt) (hPl : 4 < I.P.length) :
    ∀ (ys : List (Mos n r × Off nx)), (∀ y ∈ ys, mosOk y.1 = true) →
      ∀ (ts : List Region) (j : ℕ), ys.map Prod.snd = (N.mosOffs.zip N.mosBetas).drop j →
      ∃ τ : ℕ → ℝ, (∀ s, |τ s| ≤ 1) ∧ ∀ σ' : ℕ → ℝ, (∀ s < L0, σ' s = σ s) →
        (∀ s, L0 + 3 * j ≤ s → s < L0 + 3 * (j + ys.length) → σ' s = τ s) →
        JOK Lt σ' (Dev.mosJsX Cd (tubeAr L0 Lt) N I L0 j (ys.map Prod.fst)
            (ys.map fun y => Cd.dv (tubeAr L0 Lt)
              (devIn Cd (tubeAr L0 Lt) N (inX (tubeAr L0 Lt) I y) y.1)) ts)
          (fun (i k : Fin n) => ((ys.zip ts).map (fun yt =>
            mosJacM Kt N (ptM p yt.1) (volt N p v) yt.1.1 yt.2 i.val k.val)).sum)
  | [], _, ts, j, _ => ⟨fun _ => 0, by simp, fun σ' _ _ =>
      JOK.nil.congr (funext fun i => funext fun k => by simp)⟩
  | y :: ys, hms, [], j, _ => ⟨fun _ => 0, by simp, fun σ' _ _ =>
      JOK.nil.congr (funext fun i => funext fun k => by simp)⟩
  | y :: ys, hms, t :: ts, j, hd => by
    obtain ⟨hoff, hd'⟩ := offIn_eq (tubeAr L0 Lt) N I hd
    have hI' := inputsOK_inX (tubeAr_ok hσ L0 Lt) hI hPl y
    obtain ⟨t0, t1, t2, h0, h1, h2, hM⟩ := mosJ_ok_genM Kt hσ hI' hLt (hms y (by simp)) t j
    obtain ⟨τ, hτ, hrest⟩ := mosJsX_ok_bnd hσ hI hLt hPl ys (fun y' h => hms y' (by simp [h]))
      ts (j + 1) hd'
    refine ⟨fun s => if s = L0 + 3 * j then t0 else if s = L0 + 3 * j + 1 then t1 else
      if s = L0 + 3 * j + 2 then t2 else τ s, fun s => by
        dsimp only; split_ifs <;> simp_all, fun σ' hag hτ' => ?_⟩
    have hl : (y :: ys).length = ys.length + 1 := rfl
    have e0 : σ' (L0 + 3 * j) = t0 := by rw [hτ' _ (by omega) (by omega)]; simp
    have e1 : σ' (L0 + 3 * j + 1) = t1 := by rw [hτ' _ (by omega) (by omega)]; simp
    have e2 : σ' (L0 + 3 * j + 2) = t2 := by rw [hτ' _ (by omega) (by omega)]; simp
    have er : ∀ s, L0 + 3 * (j + 1) ≤ s → s < L0 + 3 * (j + 1 + ys.length) → σ' s = τ s :=
      fun s hs hs' => by
        rw [hτ' s (by omega) (by omega)]
        simp [show s ≠ L0 + 3 * j by omega, show s ≠ L0 + 3 * j + 1 by omega,
          show s ≠ L0 + 3 * j + 2 by omega]
    have hJ := (hM σ' hag e0 e1 e2).1
    rw [volt_ptM] at hJ
    have hJr := hrest σ' hag er
    simp only [List.map_cons, Dev.mosJsX, hoff]
    refine (JOK.append hJ hJr).congr (funext fun i => funext fun k => ?_)
    simp [List.map_cons]

theorem mosFsX_ok_bnd {I : Inputs NetCheck.QForm} {σ : ℕ → ℝ} {K Lt : ℕ} (hσ : Val σ)
    (hI : InputsOK (resAr K Lt) (ResG σ K) I N p v) (hLt : K ≤ Lt) (hPl : 4 < I.P.length) :
    ∀ (ys : List (Mos n r × Off nx)), (∀ y ∈ ys, mosOk y.1 = true) →
      ∀ (ts : List Region) (j : ℕ), ys.map Prod.snd = (N.mosOffs.zip N.mosBetas).drop j →
      ∃ τ : ℕ → ℝ, (∀ s, |τ s| ≤ 1) ∧ ∀ σ' : ℕ → ℝ, (∀ s < K, σ' s = σ s) →
        (∀ s, K + j ≤ s → s < K + (j + ys.length) → σ' s = τ s) →
        FOK K Lt σ' (Dev.mosFsX Cd (resAr K Lt) N I K j (ys.map Prod.fst)
            (ys.map fun y => Cd.dv (resAr K Lt) (devIn Cd (resAr K Lt) N (inX (resAr K Lt) I y) y.1))
            ts)
          (fun i => ((ys.zip ts).map
            (fun yt => mosOutM Kt N (ptM p yt.1) (volt N p v) yt.1.1 yt.2 i)).sum)
  | [], _, ts, j, _ => ⟨fun _ => 0, by simp, fun σ' _ _ =>
      FOK.nil.congr (funext fun i => by simp)⟩
  | y :: ys, hms, [], j, _ => ⟨fun _ => 0, by simp, fun σ' _ _ =>
      FOK.nil.congr (funext fun i => by simp)⟩
  | y :: ys, hms, t :: ts, j, hd => by
    obtain ⟨hoff, hd'⟩ := offIn_eq (resAr K Lt) N I hd
    have hI' := inputsOK_inX (resAr_ok hσ K Lt) hI hPl y
    obtain ⟨t0, ht0, h0⟩ := mosF_ok_genM Kt hσ hI' hLt (hms y (by simp)) t j
    obtain ⟨τ, hτ, hrest⟩ := mosFsX_ok_bnd hσ hI hLt hPl ys (fun y' h => hms y' (by simp [h]))
      ts (j + 1) hd'
    refine ⟨fun s => if s = K + j then t0 else τ s, fun s => by
      dsimp only; split_ifs <;> simp_all, fun σ' hag hτ' => ?_⟩
    have hl : (y :: ys).length = ys.length + 1 := rfl
    have e0 : σ' (K + j) = t0 := by rw [hτ' _ le_rfl (by omega)]; simp
    have e1 : ∀ s, K + (j + 1) ≤ s → s < K + (j + 1 + ys.length) → σ' s = τ s :=
      fun s hs hs' => by rw [hτ' s (by omega) (by omega)]; simp [show s ≠ K + j by omega]
    have hF := h0 σ' hag e0
    rw [volt_ptM] at hF
    simp only [List.map_cons, Dev.mosFsX, hoff]
    refine (FOK.append hF (hrest σ' hag e1)).congr (funext fun i => ?_)
    simp [List.map_cons]

end Bounded

end NetSound
