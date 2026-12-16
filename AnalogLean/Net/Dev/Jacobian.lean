import AnalogLean.Net.Dev.Assembly
import AnalogLean.Net.Sound.Jacobian
import NetCheck.Dev.Gain

/-!
# The tube pass over a device contract

`Sound/Jacobian.lean` with the contract's region derivatives (`Kt.gm`, `Kt.gds`, `Kt.gsb`,
from `Kt.br_deriv`) and the record's derivative forms (`Cd.der`): the closed-form Jacobian of
`residualTagM` (`fderiv_residualTagM_eq`) and the generic tube pass (`jacOf_encl_genM`). The
resistors' entries are the original ones (`elemJs_ok`).
-/

namespace NetSound

open NetCheck Net NetCheck.Dev

variable {n r nx : ℕ} {Md : DevModel} {Cd : DevCheck}

section Deriv

variable (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx) (V : Node n r → ℝ)

/-- Jacobian contribution of a MOS at `(i, k)` under the contract. -/
noncomputable def mosJacM (M : Mos n r) (tag : Region) (i k : ℕ) : ℝ :=
  let P := devP Md N p M.pol M.wl M.l
  let b := mosBias M V
  (ind M.d i - ind M.s i) *
    (Kt.gm P p.T b tag * ind M.g k + Kt.gds P p.T b tag * ind M.d k +
      (Kt.gsb P p.T b tag - (Kt.gm P p.T b tag + Kt.gds P p.T b tag)) * ind M.s k)

/-- Jacobian contribution of an element with its tag. -/
noncomputable def elemJacM (i k : ℕ) (tag : Region) (e : Elem n r nx) : ℝ :=
  (match mosOf e with | some M => mosJacM Kt N p V M tag i k | none => 0) + linJac i k e

theorem mosJacM_cutoff (M : Mos n r) (i k : ℕ) : mosJacM Kt N p V M .cutoff i k = 0 := by
  simp [mosJacM, Kt.gm_cutoff, Kt.gds_cutoff, Kt.gsb_cutoff]

end Deriv

theorem mosOutM_hasDerivAt (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx)
    (x : Fin n → ℝ) (k : Fin n) (M : Mos n r) (hb : M.b.idx = none) (tag : Region) (i : Fin n) :
    HasDerivAt (fun t : ℝ => mosOutM Kt N p (volt N p (x + t • Pi.single k 1)) M tag i)
      (mosJacM Kt N p (volt N p x) M tag i.val k.val) 0 := by
  set u := orientedBias M.pol (ind M.d k.val) (ind M.g k.val) (ind M.s k.val) (ind M.b k.val)
  set β0 := mosBias M (volt N p x)
  have hline : ∀ t : ℝ, mosBias M (volt N p (x + t • Pi.single k 1)) = β0 + t • u := by
    intro t
    simp only [mosBias, volt_line]
    exact orientedBias_line _ _ _ _ _ _ _ _ _ t
  have hl : HasDerivAt (fun t : ℝ => β0 + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add β0
  have hc := (Kt.br_deriv (devP Md N p M.pol M.wl M.l) p.T β0 tag).comp_hasDerivAt_of_eq 0 hl
    (by simp)
  have hm := (hc.const_mul (sgn M.pol)).const_mul (ind M.d i.val - ind M.s i.val)
  have hbk : ind M.b k.val = 0 := by simp [ind, hb]
  refine (hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [mosOutM, mosCurM, Function.comp, hline]
  · simp only [biasDeriv_apply, u, β0, orientedBias, mosJacM, hbk]
    cases M.pol <;> simp only [sgn] <;> ring

theorem elemOutTagM_hasDerivAt (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx)
    (x : Fin n → ℝ) (k : Fin n) (e : Elem n r nx) (he : ∀ M, mosOf e = some M → M.b.idx = none)
    (tag : Region) (i : Fin n) :
    HasDerivAt (fun t : ℝ => elemOutTagM Kt N p (volt N p (x + t • Pi.single k 1)) i tag e)
      (elemJacM Kt N p (volt N p x) i.val k.val tag e) 0 := by
  have hl := linOut_hasDerivAt N p x k e i
  simp only [elemOutTagM_split, elemJacM]
  cases hm : mosOf e with
  | none => simp only [zero_add]; exact hl
  | some M => exact (mosOutM_hasDerivAt Kt N p x k M (he M hm) tag i).add hl

theorem residualTagM_line_hasDerivAt (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx)
    (regs : List Region) (x : Fin n → ℝ) (k : Fin n) (hb : ∀ M ∈ N.mosList, M.b.idx = none)
    (i : Fin n) :
    HasDerivAt (fun t : ℝ => residualTagM Kt N p regs (x + t • Pi.single k 1) i)
      (((N.elems.zip (expandTags N.elems regs)).map
        (fun et => elemJacM Kt N p (volt N p x) i.val k.val et.2 et.1)).sum) 0 := by
  simp only [residualTagM]
  have : ∀ l : List (Elem n r nx × Region), (∀ et ∈ l, et.1 ∈ N.elems) →
      HasDerivAt (fun t : ℝ => (l.map (fun et =>
        elemOutTagM Kt N p (volt N p (x + t • Pi.single k 1)) i et.2 et.1)).sum)
        ((l.map (fun et => elemJacM Kt N p (volt N p x) i.val k.val et.2 et.1)).sum) 0 := by
    intro l hl
    induction l with
    | nil => simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    | cons et l ih =>
      simp only [List.map_cons, List.sum_cons]
      refine (elemOutTagM_hasDerivAt Kt N p x k et.1 (fun M hM => hb M ?_) et.2 i).add
        (ih (fun et' h => hl et' (by simp [h])))
      exact List.mem_filterMap.mpr ⟨et.1, hl et (by simp), hM⟩
  exact this _ (fun et h => (List.of_mem_zip h).1)

theorem fderiv_residualTagM_apply (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx)
    (regs : List Region) (x : Fin n → ℝ) (k i : Fin n) {D : ℝ}
    (hD : HasDerivAt (fun t : ℝ => residualTagM Kt N p regs (x + t • Pi.single k 1) i) D 0) :
    fderiv ℝ (residualTagM Kt N p regs) x (Pi.single k 1) i = D := by
  have hF := (residualTagM_differentiable Kt N p regs x).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => x + t • (Pi.single k 1 : Fin n → ℝ)) (Pi.single k 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k 1 : Fin n → ℝ)).const_add x
  have hc := hF.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact ((hasDerivAt_pi.mp hc) i).unique hD

/-- The Jacobian of the tagged residual in closed form: the MOS list with its tags, then the
resistors. -/
theorem fderiv_residualTagM_eq (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx)
    (regs : List Region) (x : Fin n → ℝ) (hb : ∀ M ∈ N.mosList, M.b.idx = none) (i k : Fin n) :
    fderiv ℝ (residualTagM Kt N p regs) x (Pi.single k 1) i =
      ((N.mosList.zip regs).map
          (fun Mt => mosJacM Kt N p (volt N p x) Mt.1 Mt.2 i.val k.val)).sum +
        (N.elems.map (linJac i.val k.val)).sum := by
  rw [fderiv_residualTagM_apply Kt N p regs x k i
    (residualTagM_line_hasDerivAt Kt N p regs x k hb i)]
  simp only [elemJacM]
  rw [List.sum_map_add]
  congr 1
  · exact sum_zip_expandTags _ (fun M t => mosJacM Kt N p (volt N p x) M t i.val k.val)
      (fun _ _ => rfl) (fun M => mosJacM_cutoff Kt N p _ M _ _) N.elems regs
  · have h := List.map_fst_zip (l₁ := N.elems) (l₂ := expandTags N.elems regs)
      (by rw [length_expandTags])
    conv_rhs => rw [← h]
    rw [List.map_map]; rfl

theorem mosJ_eqD {α : Type} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) (L0 j : ℕ)
    (M : Mos n r) (dv : α × α) {tag : Region} (htag : tag ≠ .cutoff) :
    Dev.mosJ Cd ar N I L0 j M dv tag =
      let g := Cd.der ar (devIn Cd ar N I M) tag dv
      let gm := ar.lift g.1 (some (L0 + 3 * j))
      let gds := ar.lift g.2.1 (some (L0 + 3 * j + 1))
      let gsb := ar.lift g.2.2 (some (L0 + 3 * j + 2))
      let js := ar.sub gsb (ar.add gm gds)
      let cols := [(M.g.idx, gm), (M.d.idx, gds), (M.s.idx, js)]
      optRow ar M.d.idx false cols ++ optRow ar M.s.idx true cols := by
  cases tag with
  | cutoff => exact absurd rfl htag
  | triode => rfl
  | sat => rfl

/-- The four lifted partials `(gmL, gdsL, gsbL, jsL)` of MOS number `j` of the generic pass, as
`Dev.mosJ` builds them. -/
def liftPartsD (Cd : DevCheck) (N₀ : Netlist n r nx) (I : Inputs NetCheck.Form) (L0 Lt j : ℕ)
    (M : Mos n r) (dv : NetCheck.Form × NetCheck.Form) (tag : Region) :
    NetCheck.Form × NetCheck.Form × NetCheck.Form × NetCheck.Form :=
  let ar := tubeAr L0 Lt
  let g := Cd.der ar (devIn Cd ar N₀ I M) tag dv
  let gm := ar.lift g.1 (some (L0 + 3 * j))
  let gds := ar.lift g.2.1 (some (L0 + 3 * j + 1))
  let gsb := ar.lift g.2.2 (some (L0 + 3 * j + 2))
  (gm, gds, gsb, ar.sub gsb (ar.add gm gds))

/-- The generic checker's `mosParts` is `liftPartsD` for a conducting MOS. -/
theorem mosParts_eqD (N₀ : Netlist n r nx) (I : Inputs NetCheck.Form) (L0 Lt j : ℕ)
    (M : Mos n r) (dv : NetCheck.Form × NetCheck.Form) {tag : Region} (htag : tag ≠ .cutoff) :
    Dev.mosParts Cd N₀ I L0 Lt j M dv tag = some (liftPartsD Cd N₀ I L0 Lt j M dv tag) := by
  cases tag with
  | cutoff => exact absurd rfl htag
  | triode => rfl
  | sat => rfl

/-- The partials of every conducting MOS of a list (device `j` first) enclose the contract's
region partials at the node voltages `v`. -/
def PartsAllD (Kt : Contract Md Cd) (σ' : ℕ → ℝ) (Lt : ℕ) (N₀ : Netlist n r nx)
    (p₀ : Params nx) (v : Fin n → ℝ) (I : Inputs NetCheck.Form) (L0 : ℕ) :
    ℕ → List (Mos n r) → List Region → Prop
  | j, M :: ms, t :: ts =>
      (t ≠ .cutoff → PartsEncl σ' Lt
        (liftPartsD Cd N₀ I L0 Lt j M (Cd.dv (tubeAr L0 Lt) (devIn Cd (tubeAr L0 Lt) N₀ I M)) t)
        (Kt.gm (devP Md N₀ p₀ M.pol M.wl M.l) p₀.T (mosBias M (volt N₀ p₀ v)) t)
        (Kt.gds (devP Md N₀ p₀ M.pol M.wl M.l) p₀.T (mosBias M (volt N₀ p₀ v)) t)
        (Kt.gsb (devP Md N₀ p₀ M.pol M.wl M.l) p₀.T (mosBias M (volt N₀ p₀ v)) t)) ∧
      PartsAllD Kt σ' Lt N₀ p₀ v I L0 (j + 1) ms ts
  | _, _, _ => True

section Generic

variable (Kt : Contract Md Cd)
  {N₀ : Netlist n r nx} {p₀ : Params nx} {v : Fin n → ℝ} {I : Inputs NetCheck.Form}
  {σ : ℕ → ℝ} {L0 Lt : ℕ}

/-- One MOS of any tube pass under the contract. -/
theorem mosJ_ok_genM (hσ : Val σ) (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N₀ p₀ v)
    (hLt : L0 ≤ Lt) {M : Mos n r} (hM : mosOk M = true) (tag : Region) (j : ℕ) :
    ∃ t0 t1 t2 : ℝ, |t0| ≤ 1 ∧ |t1| ≤ 1 ∧ |t2| ≤ 1 ∧
      ∀ σ' : ℕ → ℝ, (∀ s < L0, σ' s = σ s) →
        σ' (L0 + 3 * j) = t0 → σ' (L0 + 3 * j + 1) = t1 → σ' (L0 + 3 * j + 2) = t2 →
        JOK Lt σ' (Dev.mosJ Cd (tubeAr L0 Lt) N₀ I L0 j M
            (Cd.dv (tubeAr L0 Lt) (devIn Cd (tubeAr L0 Lt) N₀ I M)) tag)
          (fun (i k : Fin n) => mosJacM Kt N₀ p₀ (volt N₀ p₀ v) M tag i.val k.val) ∧
        (tag ≠ .cutoff → PartsEncl σ' Lt
          (liftPartsD Cd N₀ I L0 Lt j M (Cd.dv (tubeAr L0 Lt) (devIn Cd (tubeAr L0 Lt) N₀ I M))
            tag)
          (Kt.gm (devP Md N₀ p₀ M.pol M.wl M.l) p₀.T (mosBias M (volt N₀ p₀ v)) tag)
          (Kt.gds (devP Md N₀ p₀ M.pol M.wl M.l) p₀.T (mosBias M (volt N₀ p₀ v)) tag)
          (Kt.gsb (devP Md N₀ p₀ M.pol M.wl M.l) p₀.T (mosBias M (volt N₀ p₀ v)) tag)) := by
  by_cases htag : tag = .cutoff
  · subst htag
    refine ⟨0, 0, 0, by simp, by simp, by simp, fun σ' _ _ _ _ => ⟨?_, fun h => absurd rfl h⟩⟩
    exact JOK.nil.congr (funext fun i => funext fun k => (mosJacM_cutoff Kt N₀ p₀ _ M _ _).symm)
  obtain ⟨hgm, hgds, hgsb⟩ := ((Kt.forms_ok (tubeAr_ok hσ L0 Lt)
    (devInOK_of_inputsOK Kt (tubeAr_ok hσ L0 Lt) hI hM)).2.2 tag htag).2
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
  rw [mosJ_eqD _ _ _ _ _ _ _ htag]
  exact mosJ_cols_ok (L0 := L0) M _ _ _ a0 w0 a1 w1 aj wj

theorem mosJs_ok_genM (hσ : Val σ) (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N₀ p₀ v)
    (hLt : L0 ≤ Lt) :
    ∀ (ms : List (Mos n r)), (∀ M ∈ ms, mosOk M = true) → ∀ (ts : List Region) (j : ℕ),
      ∃ τ : ℕ → ℝ, (∀ s, |τ s| ≤ 1) ∧ ∀ σ' : ℕ → ℝ, (∀ s < L0, σ' s = σ s) →
        (∀ s, L0 + 3 * j ≤ s → σ' s = τ s) →
        JOK Lt σ' (Dev.mosJs Cd (tubeAr L0 Lt) N₀ I L0 j ms
            (ms.map fun M => Cd.dv (tubeAr L0 Lt) (devIn Cd (tubeAr L0 Lt) N₀ I M)) ts)
          (fun (i k : Fin n) => ((ms.zip ts).map (fun Mt =>
            mosJacM Kt N₀ p₀ (volt N₀ p₀ v) Mt.1 Mt.2 i.val k.val)).sum) ∧
        PartsAllD Kt σ' Lt N₀ p₀ v I L0 j ms ts
  | [], _, ts, j => ⟨fun _ => 0, by simp, fun σ' _ _ =>
      ⟨JOK.nil.congr (funext fun i => funext fun k => by simp), by simp [PartsAllD]⟩⟩
  | M :: ms, hms, [], j => ⟨fun _ => 0, by simp, fun σ' _ _ =>
      ⟨JOK.nil.congr (funext fun i => funext fun k => by simp), by simp [PartsAllD]⟩⟩
  | M :: ms, hms, t :: ts, j => by
    obtain ⟨t0, t1, t2, h0, h1, h2, hM⟩ := mosJ_ok_genM Kt hσ hI hLt (hms M (by simp)) t j
    obtain ⟨τ, hτ, hrest⟩ := mosJs_ok_genM hσ hI hLt ms (fun M' h => hms M' (by simp [h])) ts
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

/-- **Tube pass under the contract**, on any netlist and inputs. -/
theorem jacOf_encl_genM (hσ : Val σ) (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N₀ p₀ v)
    (hLt : L0 ≤ Lt) (hmos : ∀ M ∈ N₀.mosList, mosOk M = true) (regs : List Region) :
    ∃ σ' : ℕ → ℝ, Val σ' ∧ (∀ s < L0, σ' s = σ s) ∧
      JOK Lt σ' (Dev.mosJs Cd (tubeAr L0 Lt) N₀ I L0 0 N₀.mosList
          (Dev.devForms Cd (tubeAr L0 Lt) N₀ I) regs ++
          N₀.elems.flatMap (elemJ (tubeAr L0 Lt)))
        (fun i k => fderiv ℝ (residualTagM Kt N₀ p₀ regs) v (Pi.single k 1) i) ∧
      PartsAllD Kt σ' Lt N₀ p₀ v I L0 0 N₀.mosList regs := by
  obtain ⟨τ, hτ, hm⟩ := mosJs_ok_genM Kt hσ hI hLt N₀.mosList hmos regs 0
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
    (fderiv_residualTagM_eq Kt N₀ p₀ regs _ hb i k).symm)

end Generic

end NetSound
