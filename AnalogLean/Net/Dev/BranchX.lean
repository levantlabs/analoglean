import AnalogLean.Net.Dev.SemanticsX
import AnalogLean.Net.Dev.Models.Shockley
import AnalogLean.Net.Sound.Assembly
import AnalogLean.Net.Sound.Jacobian
import NetCheck.Dev.DCX

/-!
# Enclosures of the extra branches (spec §16.4, §17.3–§17.4) on any pass

The forms `NetCheck.Dev.checkCertX` builds for the ranged resistors and the diodes, over any
pass arithmetic satisfying `ArOK`:

* `pform_ok`: a parameter expression's form encloses `PExpr.eval`;
* `dioForms_ok`: the diode forms `(ψ, φ, rt)` enclose the Shockley law's `ψ`, `φ` and
  `E(recip 0, T)` of the diode's record (`dioRec`), for a value list `shockleyDio.valsOk`
  accepts and a positive `T0`;
* the current and conductance of each branch.

Proof side only; the trusted law is `Net.Dev.Shockley.model`.
-/

namespace NetSound

open NetCheck Net

variable {n r nx : ℕ}

section Forms

variable {α : Type} {ar : Ar α} {σ : ℕ → ℝ} {Lb : ℕ} {G : α → ℝ → Prop}
  {N : Netlist n r nx} {I : Inputs α} {p : Params nx} {v : Fin n → ℝ}

/-- A source value's form encloses `srcVal`. -/
theorem srcForm_ok (hok : ArOK ar σ Lb G) (hI : InputsOK ar G I N p v) :
    ∀ s : SrcVal nx, G (srcForm ar I.P s) (srcVal p s)
  | .const c => hok.constQ c
  | .ext k => G_congr (hI.P (7 + k.val)) (pvec_ext p k)

/-- A parameter expression's form encloses its value (spec §16.2). -/
theorem pform_ok (hok : ArOK ar σ Lb G) (hI : InputsOK ar G I N p v) :
    ∀ e : PExpr nx, G (pform ar I.P e) (e.eval p)
  | .const c => hok.constQ c
  | .ext k => G_congr (hI.P (7 + k.val)) (pvec_ext p k)
  | .add a b => hok.add (pform_ok hok hI a) (pform_ok hok hI b)
  | .sub a b => hok.sub (pform_ok hok hI a) (pform_ok hok hI b)
  | .mul a b => hok.mul (pform_ok hok hI a) (pform_ok hok hI b)

/-- The temperature form encloses `p.T`. -/
theorem tForm_ok (hI : InputsOK ar G I N p v) : G (I.P.getD tIdx ar.zero) p.T :=
  G_congr (hI.P 6) (pvec_T p)

end Forms

/-! ## The diode record and its values -/

/-- The Shockley record of diode `d` at `p` (the trusted law's `bind`). -/
noncomputable def dioRec (N : Netlist n r nx) (p : Params nx) (d : Dio n r nx) :
    Net.Dev.Shockley.Params :=
  Net.Dev.Shockley.model.bind (dioVals p d) N.T0

/-- Every value past the first is a constant (`shockleyDio.valsOk`): value `k ≥ 1` of the record
is `dioQ d k`. -/
theorem dioVals_of_valsOk {d : Dio n r nx} (h : Dev.shockleyDio.valsOk d.vals = true)
    (p : Params nx) {k : ℕ} (hk : 1 ≤ k) : dioVals p d k = ((dioQ d k : ℚ) : ℝ) := by
  simp only [Dev.shockleyDio, Bool.and_eq_true, List.all_eq_true] at h
  simp only [dioVals, dioQ]
  by_cases hl : k < d.vals.length
  · have hmem : d.vals[k] ∈ d.vals.drop 1 := by
      rw [List.mem_iff_getElem]
      exact ⟨k - 1, by simp; omega, by simp; congr 1; omega⟩
    have hc := h.2 _ hmem
    rw [List.getD_eq_getElem _ _ hl]
    cases hv : d.vals[k] with
    | const q => simp [srcVal]
    | ext _ => rw [hv] at hc; simp at hc
  · rw [List.getD_eq_default _ _ (not_lt.mp hl)]
    simp [srcVal]

theorem mul_num_div_den (x : ℝ) (q : ℚ) : x * (q.num : ℝ) / (q.den : ℤ) = x * (q : ℝ) := by
  rw [Rat.cast_def]; push_cast; ring

section Diode

variable {α : Type} {ar : Ar α} {σ : ℕ → ℝ} {Lb : ℕ} {G : α → ℝ → Prop}
  {N : Netlist n r nx} {I : Inputs α} {p : Params nx} {v : Fin n → ℝ}

/-- **The diode forms** (spec §17.3 steps 1–4) enclose the Shockley law's `ψ`, `φ` and `E(recip
0, T)` of the diode's record at `p` and the node voltages `v`. -/
theorem dioForms_ok (hok : ArOK ar σ Lb G) (hI : InputsOK ar G I N p v) (hT0 : 0 < N.T0.num)
    {d : Dio n r nx} (hd : Dev.shockleyDio.valsOk d.vals = true) :
    G (dioForms ar N I d).1 (Net.Dev.Shockley.psi (dioRec N p d) p.T) ∧
    G (dioForms ar N I d).2.1 (Net.Dev.Shockley.psi (dioRec N p d) p.T +
      (dioRec N p d).c * (volt N p v d.a - volt N p v d.b) * UFun.eval (.recip 0) p.T) ∧
    G (dioForms ar N I d).2.2 (UFun.eval (.recip 0) p.T) := by
  have hT := tForm_ok hI
  have htau := hok.scale (N.T0.den : ℤ) hT0 hT
  have hlt := hok.una (.ln 0) htau
  have hrt := hok.una (.recip 0) hT
  have hxn : (dioRec N p d).xn = ((dioQ d 1 : ℚ) : ℝ) := dioVals_of_valsOk hd p le_rfl
  have hc : (dioRec N p d).c = ((dioQ d 2 : ℚ) : ℝ) := dioVals_of_valsOk hd p (by norm_num)
  have hceg : (dioRec N p d).ceg = ((dioQ d 3 : ℚ) : ℝ) := dioVals_of_valsOk hd p (by norm_num)
  have hlnA : (dioRec N p d).lnA = ((dioQ d 4 : ℚ) : ℝ) := dioVals_of_valsOk hd p (by norm_num)
  have hlnIs : (dioRec N p d).lnIs = srcVal p (d.vals.getD 0 (.const 0)) := rfl
  have hT0r : (N.T0 : ℝ) ≠ 0 := by
    have : (0 : ℚ) < N.T0 := Rat.num_pos.mp hT0
    exact_mod_cast this.ne'
  have htauv : p.T * ((N.T0.den : ℤ) : ℝ) / (N.T0.num : ℝ) = p.T / (N.T0 : ℝ) := by
    rw [Rat.cast_def]; push_cast
    have : (N.T0.den : ℝ) ≠ 0 := by exact_mod_cast N.T0.den_nz
    field_simp
  have hpsi0 := hok.add (hok.scale (dioQ d 1).num (show (0 : ℤ) < ((dioQ d 1).den : ℤ) by exact_mod_cast (dioQ d 1).den_pos) hlt)
    (hok.scale (dioQ d 3).num (show (0 : ℤ) < ((dioQ d 3).den : ℤ) by exact_mod_cast (dioQ d 3).den_pos) (hok.mul hI.Tm hrt))
  have hpsi := hok.add (hok.add hpsi0 (srcForm_ok hok hI (d.vals.getD 0 (.const 0))))
    (hok.constQ (dioQ d 4))
  have hphi := hok.add hpsi (hok.scale (dioQ d 2).num (show (0 : ℤ) < ((dioQ d 2).den : ℤ) by exact_mod_cast (dioQ d 2).den_pos)
    (hok.mul (hok.sub (nodeForm_ok hok hI d.a) (nodeForm_ok hok hI d.b)) hrt))
  have epsi : UFun.eval (.ln 0) (p.T * ((N.T0.den : ℤ) : ℝ) / (N.T0.num : ℝ)) *
        ((dioQ d 1).num : ℝ) / ((dioQ d 1).den : ℤ) +
      (p.T - (N.T0 : ℝ)) * UFun.eval (.recip 0) p.T * ((dioQ d 3).num : ℝ) / ((dioQ d 3).den : ℤ) +
      srcVal p (d.vals.getD 0 (.const 0)) + ((dioQ d 4 : ℚ) : ℝ) =
      Net.Dev.Shockley.psi (dioRec N p d) p.T := by
    rw [mul_num_div_den, mul_num_div_den, htauv, Net.Dev.Shockley.psi, hxn, hceg, hlnA, ← hlnIs]
    have : (dioRec N p d).T0 = N.T0 := rfl
    rw [this]
    ring
  refine ⟨G_congr hpsi epsi, G_congr hphi ?_, hrt⟩
  rw [epsi, mul_num_div_den, hc]
  ring

end Diode

/-! ## Branch currents in the residual pass -/

/-- A branch's contribution to row `i`, as the two-terminal stamp writes it. -/
theorem brOut_eq_ind (p : Params nx) (V : Node n r → ℝ) (i : Fin n) (a b : Node n r)
    (f : Params nx → ℝ → ℝ) :
    brOut p V i (a, b, f) = (ind a i.val - ind b i.val) * f p (V a - V b) := by
  simp only [brOut, ite_free]; ring

/-- The diode stamps from aux symbol `k` on, diode by diode (`dioStampsF`'s list, recursively). -/
def dioFgo {α : Type} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) :
    ℕ → List (Dio n r nx) → List (ℕ × α)
  | _, [] => []
  | k, d :: ds => pairF ar d.a d.b (ar.lift (ar.sub (ar.una .exp (dioForms ar N I d).2.1)
      (ar.una .exp (dioForms ar N I d).1)) (some k)) ++ dioFgo ar N I (k + 1) ds

/-- The diode conductance stamps from aux symbol `k` on (`dioStampsJ`'s list, recursively). -/
def dioJgo {α : Type} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) :
    ℕ → List (Dio n r nx) → List (ℕ × ℕ × α)
  | _, [] => []
  | k, d :: ds => brJ ar d.a d.b (ar.lift (ar.scale (ar.mul (ar.una .exp (dioForms ar N I d).2.1)
      (dioForms ar N I d).2.2) (dioQ d 2).num (dioQ d 2).den) (some k)) ++ dioJgo ar N I (k + 1) ds

theorem range_zip_map_flatMap {β γ δ : Type} (H : ℕ → β → γ) (g : γ → List δ)
    (go : ℕ → List β → List δ) (hnil : ∀ k, go k [] = [])
    (hcons : ∀ k d ds, go k (d :: ds) = g (H k d) ++ go (k + 1) ds) :
    ∀ (ds : List β) (k : ℕ),
      (((List.range ds.length).zip ds).map (fun jd => H (k + jd.1) jd.2)).flatMap g = go k ds
  | [], k => by simp [hnil]
  | d :: ds, k => by
    rw [List.length_cons, List.range_succ_eq_map, List.zip_cons_cons, List.zip_map_left,
      List.map_cons, List.map_map, List.flatMap_cons, hcons]
    congr 1
    have := range_zip_map_flatMap H g go hnil hcons ds (k + 1)
    rw [← this]
    congr 2
    funext jd
    simp only [Function.comp, Prod.map, id]
    congr 1; omega

theorem dioStampsF_eq {α : Type} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) (K1 : ℕ) :
    dioStampsF ar N I K1 = dioFgo ar N I K1 N.diodes := by
  unfold dioStampsF dioBranchesF
  exact range_zip_map_flatMap
    (fun k d => (d.a, d.b, ar.lift (ar.sub (ar.una .exp (dioForms ar N I d).2.1)
      (ar.una .exp (dioForms ar N I d).1)) (some k)))
    (fun x => pairF ar x.1 x.2.1 x.2.2) (dioFgo ar N I) (fun _ => rfl) (fun _ _ _ => rfl) _ _

theorem dioStampsJ_eq {α : Type} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) (L1 : ℕ) :
    dioStampsJ ar N I L1 = dioJgo ar N I L1 N.diodes := by
  unfold dioStampsJ dioBranchesJ
  exact range_zip_map_flatMap
    (fun k d => (d.a, d.b, ar.lift (ar.scale (ar.mul (ar.una .exp (dioForms ar N I d).2.1)
      (dioForms ar N I d).2.2) (dioQ d 2).num (dioQ d 2).den) (some k)))
    (fun x => brJ ar x.1 x.2.1 x.2.2) (dioJgo ar N I) (fun _ => rfl) (fun _ _ _ => rfl) _ _

section ResBr

variable {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ} {I : Inputs NetCheck.QForm}
  {σ : ℕ → ℝ} {K Lt : ℕ}

/-- The ranged resistors' `F` stamps (no aux symbol) enclose their branch currents. -/
theorem resxFs_ok (hσ : Val σ) (hI : InputsOK (resAr K Lt) (ResG σ K) I N p v) (hLt : K ≤ Lt) :
    ∀ xs : List (ResX n r nx),
      FOK K Lt σ (xs.flatMap fun x => pairF (resAr K Lt) x.a x.b
          ((resAr K Lt).lift ((resAr K Lt).mul ((resAr K Lt).sub (nodeForm (resAr K Lt) N I x.a)
            (nodeForm (resAr K Lt) N I x.b)) (pform (resAr K Lt) I.P x.g)) none))
        (fun i => ((xs.map (fun x => ((x.a, x.b, fun p u => x.g.eval p * u) :
          Node n r × Node n r × (Params nx → ℝ → ℝ)))).map (brOut p (volt N p v) i)).sum)
  | [] => FOK.nil.congr (funext fun i => by simp)
  | x :: xs => by
    have hok := resAr_ok hσ K Lt
    have h := hok.mul (hok.sub (nodeForm_ok hok hI x.a) (nodeForm_ok hok hI x.b))
      (pform_ok hok hI x.g)
    have h1 := pairF_ok (a := x.a) (b := x.b) (QForm.lift_none_encl Lt h.1)
      (QForm.lift_wf none h.2 hLt)
    refine (FOK.append h1 (resxFs_ok hσ hI hLt xs)).congr (funext fun i => ?_)
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, brOut_eq_ind]
    ring

theorem branchStampsF_ok (hσ : Val σ) (hI : InputsOK (resAr K Lt) (ResG σ K) I N p v)
    (hLt : K ≤ Lt) :
    FOK K Lt σ (branchStampsF (resAr K Lt) N I)
      (fun i => ((N.resx.map (fun x => ((x.a, x.b, fun p u => x.g.eval p * u) :
          Node n r × Node n r × (Params nx → ℝ → ℝ)))).map (brOut p (volt N p v) i)).sum) := by
  have := resxFs_ok hσ hI hLt N.resx
  unfold branchStampsF branchesF
  rw [List.flatMap_map]
  exact this

/-- The diodes' `F` stamps from aux symbol `k ≥ K` on enclose their Shockley currents. -/
theorem dioFs_ok (hσ : Val σ) (hI : InputsOK (resAr K Lt) (ResG σ K) I N p v) (hLt : K ≤ Lt)
    (hT0 : 0 < N.T0.num) :
    ∀ ds : List (Dio n r nx), (∀ d ∈ ds, Dev.shockleyDio.valsOk d.vals = true) → ∀ k, K ≤ k →
      ∃ τ : ℕ → ℝ, (∀ s, |τ s| ≤ 1) ∧ ∀ σ' : ℕ → ℝ, (∀ s < K, σ' s = σ s) →
        (∀ s, k ≤ s → σ' s = τ s) →
        FOK K Lt σ' (dioFgo (resAr K Lt) N I k ds)
          (fun i => ((ds.map fun d => ((d.a, d.b, fun p u =>
            Net.Dev.Shockley.cur (dioRec N p d) p.T u) :
              Node n r × Node n r × (Params nx → ℝ → ℝ))).map (brOut p (volt N p v) i)).sum)
  | [], _, k, _ => ⟨fun _ => 0, by simp, fun σ' _ _ => FOK.nil.congr (funext fun i => by simp)⟩
  | d :: ds, hds, k, hk => by
    have hok := resAr_ok hσ K Lt
    obtain ⟨hpsi, hphi, -⟩ := dioForms_ok hok hI hT0 (hds d (by simp))
    have hA := hok.sub (hok.una .exp hphi) (hok.una .exp hpsi)
    obtain ⟨t, ht, hf⟩ := QForm.lift_some_encl (K := K) Lt k (by rw [hA.2.1]; omega) hA.1
    have hw := QForm.lift_wf (Lt := Lt) (some k) hA.2 hLt
    obtain ⟨τ, hτ, hrest⟩ := dioFs_ok hσ hI hLt hT0 ds (fun d' h => hds d' (by simp [h])) (k + 1)
      (by omega)
    refine ⟨fun s => if s = k then t else τ s, fun s => by
      dsimp only; split_ifs <;> simp_all, fun σ' hag hτ' => ?_⟩
    have e0 : σ' k = t := by rw [hτ' _ le_rfl]; simp
    have e1 : ∀ s, k + 1 ≤ s → σ' s = τ s := fun s hs => by
      rw [hτ' s (by omega)]; simp [show s ≠ k by omega]
    have h1 := hf σ' (fun i hi => hag i (hA.2.1 ▸ hi)) (fun i hi => hag i hi) e0
    refine (FOK.append (pairF_ok (a := d.a) (b := d.b) h1 hw) (hrest σ' hag e1)).congr
      (funext fun i => ?_)
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, brOut_eq_ind, Net.Dev.Shockley.cur]

end ResBr

/-! ## Branch conductances in the tube pass -/

/-- The slope of diode `d`'s current in its branch voltage where `φ < 128`:
`E(exp, φ)·E(recip 0, T)·c`. -/
noncomputable def dioSlope (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (d : Dio n r nx) :
    ℝ :=
  UFun.eval .exp (Net.Dev.Shockley.psi (dioRec N p d) p.T +
      (dioRec N p d).c * (volt N p v d.a - volt N p v d.b) * UFun.eval (.recip 0) p.T) *
    UFun.eval (.recip 0) p.T * (dioRec N p d).c

theorem brJ_eq {α : Type} (ar : Ar α) (a b : Node n r) (gd : α) :
    brJ ar a b gd = ent2 a.idx a.idx gd ++ ent2 a.idx b.idx (ar.neg gd) ++ ent2 b.idx b.idx gd ++
      ent2 b.idx a.idx (ar.neg gd) := rfl

theorem tubeAr_lift (L0 Lt : ℕ) (A : NetCheck.Form) (k : Option ℕ) :
    (tubeAr L0 Lt).lift A k = Form.lift A Lt k := rfl

section TubeBr

variable {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ} {I : Inputs NetCheck.Form}
  {σ : ℕ → ℝ} {L0 Lt : ℕ}

/-- A branch's four conductance entries. -/
theorem brJ_ok {a b : Node n r} {A : NetCheck.Form} {x : ℝ} (hA : Form.Encl A σ x)
    (hw : Form.WF Lt A) :
    JOK (n := n) Lt σ (brJ (tubeAr L0 Lt) a b A)
      (fun i k => (ind a i.val - ind b i.val) * (ind a k.val - ind b k.val) * x) := by
  rw [brJ_eq]
  have ha : ∀ i, a.idx = some i → i < n := fun i h => idx_lt h
  have hb : ∀ i, b.idx = some i → i < n := fun i h => idx_lt h
  refine (((JOK.append (JOK.append (ent2_ok ha ha hA hw)
    (ent2_ok ha hb (Form.neg_encl hA) (Form.neg_wf hw)))
    (ent2_ok hb hb hA hw)) |>.append
    (ent2_ok hb ha (Form.neg_encl hA) (Form.neg_wf hw)))).congr
    (funext fun i => funext fun k => ?_)
  simp only [Pi.add_apply, ind]
  ring

/-- The ranged resistors' `J` stamps (no aux symbol): conductance `g(p)`. -/
theorem resxJs_ok (hσ : Val σ) (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N p v)
    (hLt : L0 ≤ Lt) :
    ∀ xs : List (ResX n r nx),
      JOK (n := n) Lt σ (xs.flatMap fun x => brJ (tubeAr L0 Lt) x.a x.b
          ((tubeAr L0 Lt).lift (pform (tubeAr L0 Lt) I.P x.g) none))
        (fun i k => (xs.map fun x =>
          (ind x.a i.val - ind x.b i.val) * (ind x.a k.val - ind x.b k.val) * x.g.eval p).sum)
  | [] => JOK.nil.congr (funext fun _ => funext fun _ => by simp)
  | x :: xs => by
    have h := pform_ok (tubeAr_ok hσ L0 Lt) hI x.g
    have h1 := brJ_ok (L0 := L0) (a := x.a) (b := x.b) (Form.lift_none_encl Lt h.1)
      (Form.lift_wf none h.2 hLt)
    exact (JOK.append h1 (resxJs_ok hσ hI hLt xs)).congr
      (funext fun i => funext fun k => by simp [List.map_cons])

theorem branchStampsJ_ok (hσ : Val σ) (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N p v)
    (hLt : L0 ≤ Lt) :
    JOK (n := n) Lt σ (branchStampsJ (tubeAr L0 Lt) N I)
      (fun i k => (N.resx.map fun x =>
        (ind x.a i.val - ind x.b i.val) * (ind x.a k.val - ind x.b k.val) * x.g.eval p).sum) := by
  have := resxJs_ok hσ hI hLt N.resx
  unfold branchStampsJ branchesJ
  rw [List.flatMap_map]
  exact this

/-- The diodes' `J` stamps from aux symbol `k ≥ L0` on enclose their slopes. -/
theorem dioJs_ok (hσ : Val σ) (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N p v)
    (hLt : L0 ≤ Lt) (hT0 : 0 < N.T0.num) :
    ∀ ds : List (Dio n r nx), (∀ d ∈ ds, Dev.shockleyDio.valsOk d.vals = true) → ∀ k, L0 ≤ k →
      ∃ τ : ℕ → ℝ, (∀ s, |τ s| ≤ 1) ∧ ∀ σ' : ℕ → ℝ, (∀ s < L0, σ' s = σ s) →
        (∀ s, k ≤ s → σ' s = τ s) →
        JOK (n := n) Lt σ' (dioJgo (tubeAr L0 Lt) N I k ds)
          (fun i k' => (ds.map fun d => (ind d.a i.val - ind d.b i.val) *
            (ind d.a k'.val - ind d.b k'.val) * dioSlope N p v d).sum)
  | [], _, k, _ => ⟨fun _ => 0, by simp, fun σ' _ _ =>
      JOK.nil.congr (funext fun _ => funext fun _ => by simp)⟩
  | d :: ds, hds, k, hk => by
    have hok := tubeAr_ok hσ L0 Lt
    have hd := hds d (by simp)
    obtain ⟨-, hphi, hrt⟩ := dioForms_ok hok hI hT0 hd
    have hA := hok.scale (dioQ d 2).num
      (show (0 : ℤ) < ((dioQ d 2).den : ℤ) by exact_mod_cast (dioQ d 2).den_pos)
      (hok.mul (hok.una .exp hphi) hrt)
    obtain ⟨t, ht, hf⟩ := Form.lift_some_encl Lt k (by rw [hA.2]; omega) hA.1
    have hw := Form.lift_wf (some k) hA.2 hLt
    obtain ⟨τ, hτ, hrest⟩ := dioJs_ok hσ hI hLt hT0 ds (fun d' h => hds d' (by simp [h])) (k + 1)
      (by omega)
    refine ⟨fun s => if s = k then t else τ s, fun s => by
      dsimp only; split_ifs <;> simp_all, fun σ' hag hτ' => ?_⟩
    have e0 : σ' k = t := by rw [hτ' _ le_rfl]; simp
    have e1 : ∀ s, k + 1 ≤ s → σ' s = τ s := fun s hs => by
      rw [hτ' s (by omega)]; simp [show s ≠ k by omega]
    have hlen := hA.2
    unfold Form.WF at hlen
    have h1 := hf σ' (fun i hi => hag i (by omega)) e0
    have hc : (dioRec N p d).c = ((dioQ d 2 : ℚ) : ℝ) := dioVals_of_valsOk hd p (by norm_num)
    have hb := brJ_ok (n := n) (L0 := L0) (a := d.a) (b := d.b) h1 hw
    have hr := hrest σ' hag e1
    have happ := JOK.append hb hr
    have e : dioJgo (tubeAr L0 Lt) N I k (d :: ds) =
        brJ (tubeAr L0 Lt) d.a d.b ((tubeAr L0 Lt).lift ((tubeAr L0 Lt).scale
          ((tubeAr L0 Lt).mul ((tubeAr L0 Lt).una .exp (dioForms (tubeAr L0 Lt) N I d).2.1)
          (dioForms (tubeAr L0 Lt) N I d).2.2) (dioQ d 2).num (dioQ d 2).den) (some k)) ++
        dioJgo (tubeAr L0 Lt) N I (k + 1) ds := rfl
    rw [e, tubeAr_lift]
    refine happ.congr (funext fun i => funext fun k' => ?_)
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, dioSlope, mul_num_div_den, hc]

end TubeBr

end NetSound
