import AnalogLean.Net.Dev.FitPVTDevice
import AnalogLean.Net.Dev.FitPVTReduce
import AnalogLean.Net.Dev.FitPass

/-!
# The coordinate-fit check's residual and tube passes are sound

As `FitPass.lean`, for the coordinate fit table: where each MOS's device function (the point
family `F : DevFam`, in use `Dp N D p`) is within its window's bands at `p` (`BandAtC`), the
residual pass's `F` entries enclose `residualF N F p` (`resPass_encl_C`) and the tube pass's `J`
entries enclose its Jacobian (`jacOf_encl_C`).
-/

namespace NetSound.FitPVT

open NetCheck Net NetCheck.Dev.FitPVT NetSound.Fit
open NetCheck.Dev.Fit (exactD fx distinct)

variable {n r nx : ℕ}

section Shared

variable {α : Type} (ar : Ar α)

/-- A table of monomial products returns the product it is asked for. -/
theorem monoV_tab (s : List α) (es : List (List Nat)) (e : List Nat) :
    monoV ar s (monoTab ar s es) e = prodF ar (facs s e) := by
  unfold monoV
  induction es with
  | nil => rfl
  | cons k es ih =>
    simp only [monoTab, List.map_cons, List.lookup_cons] at ih ⊢
    by_cases h : (e == k) = true
    · rw [h]
      simp only
      rw [beq_iff_eq.1 h]
    · simp only [Bool.not_eq_true] at h
      rw [h]
      exact ih

theorem monoCT_eq (s : List α) (es : List (List Nat)) (m : List Nat × Rat) :
    monoCT ar s (monoTab ar s es) m = monoC ar s m := by
  unfold monoCT monoC
  rw [monoV_tab]
  cases facs s m.1 <;> rfl

theorem cpolyT_eq (s : List α) (es : List (List Nat)) (q : CPoly) :
    cpolyT ar s (monoTab ar s es) q = cpoly ar s q := by
  unfold cpolyT cpoly
  congr 1
  exact List.map_congr_left (fun m _ => monoCT_eq ar s es m)

theorem termCs_eq {nx : Nat} (s : List α) (w : FitDataC nx) :
    termCs ar s w = w.terms.map fun t => (t.1, cpoly ar s t.2) := by
  unfold termCs
  exact List.map_congr_left (fun t _ => by rw [cpolyT_eq])

/-- The shared current is `curC`. -/
theorem curCT_eq {nx : Nat} (wid : α → Int → α) (s : List α) (u : α × α × α)
    (w : FitDataC nx) : curCT ar wid u w (termCs ar s w) = curC ar wid s u w := by
  unfold curCT curC
  rw [termCs_eq, List.map_map]
  rfl

theorem dTermT_eq (s : List α) (u : α × α × α) (j : Nat) (t : (Nat × Nat × Nat) × CPoly) :
    dTermT ar u j (t.1, cpoly ar s t.2) = dTerm ar s u j t := rfl

/-- The shared derivatives are `derC`. -/
theorem derCT_eq {nx : Nat} (wid : α → Int → α) (s : List α) (u : α × α × α)
    (w : FitDataC nx) : derCT ar wid u w (termCs ar s w) = derC ar wid s u w := by
  unfold derCT derC dSum
  rw [termCs_eq, List.filterMap_map, List.filterMap_map, List.filterMap_map]
  rfl

end Shared

/-- Item 1's admissibility of one coordinate fit, unpacked. -/
theorem winOkC_spec {w : FitDataC nx} (h : winOkC w = true) :
    (∀ c ∈ w.coords, 0 < c.2.2 ∧ exactD c.2.1 = true) ∧
      exactD w.hg = true ∧ exactD w.hd = true ∧ exactD w.hb = true ∧
      exactD w.epsI = true ∧ exactD w.epsGm = true ∧ exactD w.epsGds = true ∧
      exactD w.epsGmb = true ∧
      0 ≤ w.epsI ∧ 0 ≤ w.epsGm ∧ 0 ≤ w.epsGds ∧ 0 ≤ w.epsGmb := by
  simp only [winOkC, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, -⟩, -⟩ := h
  have hc : ∀ c ∈ w.coords, 0 < c.2.2 ∧ exactD c.2.1 = true := by
    intro c hc
    have := List.all_eq_true.1 h1 c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  have hx := List.all_eq_true.1 h9
  exact ⟨hc, hx _ (by simp), hx _ (by simp), hx _ (by simp), hx _ (by simp), hx _ (by simp),
    hx _ (by simp), hx _ (by simp), of_decide_eq_true h10, of_decide_eq_true h11,
    of_decide_eq_true h12, of_decide_eq_true h13⟩

/-- At terminal voltages `V`, the MOS `M`'s coordinate fit is admissible and the point family
`F` is within the fit's bands at `p` (value and the three partials) at its bias. -/
def BandAtC (fits : FitTableC nx) (F : DevFam) (p : Params nx) (V : Node n r → ℝ)
    (M : Mos n r) : Prop :=
  let w := winDC fits M.name
  let W := w.atPt p
  let u := mosU V M
  winOkC w = true ∧
    |F M.name p.T u - W.poly u| ≤ W.epsI ∧
    |fderiv ℝ (F M.name p.T) u (1, 0, 0) - fderiv ℝ W.poly u (1, 0, 0)| ≤ W.epsGm ∧
    |fderiv ℝ (F M.name p.T) u (0, 1, 0) - fderiv ℝ W.poly u (0, 1, 0)| ≤ W.epsGds ∧
    |fderiv ℝ (F M.name p.T) u (0, 0, 1) - fderiv ℝ W.poly u (0, 0, 1)| ≤ W.epsGmb

theorem mosF_eqC {α : Type} (ar : Ar α) (fits : FitTableC nx) (wid : α → ℤ → α)
    (N : Netlist n r nx) (I : Inputs α) (K j : ℕ) (M : Mos n r) :
    NetCheck.Dev.FitPVT.mosF ar fits wid N I K j M =
      pairF ar M.d M.s (sIof ar M.pol (ar.lift (curC ar wid (sOf ar I (winDC fits M.name))
        (coordsC ar N I M (winDC fits M.name)) (winDC fits M.name)) (some (K + j)))) := by
  unfold NetCheck.Dev.FitPVT.mosF
  simp only [curCT_eq]
  obtain ⟨_, pol, _, _, _, _, _, _⟩ := M; cases pol <;> rfl

section Dev

variable {α : Type} {ar : Ar α} {σ : ℕ → ℝ} {Lb : ℕ} {G : α → ℝ → Prop}

/-- The current form of a MOS encloses the point family's value at its bias. -/
theorem curC_dev_ok (hok : ArOK ar σ Lb G) {wid : α → ℤ → α} (hwid : WidenOK G wid)
    {fits : FitTableC nx} {F : DevFam} {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ}
    {I : Inputs α} (hI : InputsOK ar G I N p v) {M : Mos n r}
    (hband : BandAtC fits F p (volt N p v) M) :
    G (curC ar wid (sOf ar I (winDC fits M.name)) (coordsC ar N I M (winDC fits M.name))
      (winDC fits M.name)) (F M.name p.T (mosU (volt N p v) M)) := by
  obtain ⟨hw, hval, -⟩ := hband
  have hs := winOkC_spec hw
  obtain ⟨ha, hb, hc⟩ := coordsC_ok hok hI M (winDC fits M.name) hs.1
  refine curC_ok hok hwid hs.2.2.2.2.1 (sOf_ok hok hI _ hs.1) ha hb hc ?_
  rw [atPt_poly_eq] at hval
  exact hval

/-- The derivative forms of a MOS enclose the point family's partials at its bias. -/
theorem derC_dev_ok (hok : ArOK ar σ Lb G) {wid : α → ℤ → α} (hwid : WidenOK G wid)
    {fits : FitTableC nx} {F : DevFam} {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ}
    {I : Inputs α} (hI : InputsOK ar G I N p v) {M : Mos n r}
    (hband : BandAtC fits F p (volt N p v) M) :
    let g := derC ar wid (sOf ar I (winDC fits M.name)) (coordsC ar N I M (winDC fits M.name))
      (winDC fits M.name)
    G g.1 (partF F p (volt N p v) M (1, 0, 0)) ∧ G g.2.1 (partF F p (volt N p v) M (0, 1, 0)) ∧
      G g.2.2 (-partF F p (volt N p v) M (0, 0, 1)) := by
  intro g
  obtain ⟨hw, -, hgm, hgds, hgb⟩ := hband
  have hs := winOkC_spec hw
  obtain ⟨ha, hb, hc⟩ := coordsC_ok hok hI M (winDC fits M.name) hs.1
  obtain ⟨d1, d2, d3⟩ := atPt_poly_fderiv (winDC fits M.name) p (mosU (volt N p v) M)
  rw [d1] at hgm
  rw [d2] at hgds
  rw [d3] at hgb
  exact derC_ok hok hwid ⟨hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1⟩
    (sOf_ok hok hI _ hs.1) ha hb hc hgm hgds hgb

end Dev

section Res

variable {fits : FitTableC nx} {F : DevFam} {N₀ : Netlist n r nx} {p₀ : Params nx}
  {v : Fin n → ℝ} {I : Inputs NetCheck.QForm} {σ : ℕ → ℝ} {K Lt : ℕ}

theorem mosF_ok_C (hσ : Val σ) (hI : InputsOK (resAr K Lt) (ResG σ K) I N₀ p₀ v)
    (hLt : K ≤ Lt) {M : Mos n r} (hband : BandAtC fits F p₀ (volt N₀ p₀ v) M) (j : ℕ) :
    ∃ t : ℝ, |t| ≤ 1 ∧ ∀ σ' : ℕ → ℝ, (∀ s < K, σ' s = σ s) → σ' (K + j) = t →
      FOK K Lt σ' (NetCheck.Dev.FitPVT.mosF (resAr K Lt) fits NetCheck.QForm.widen N₀ I K j M)
        (mosOutF F p₀ (volt N₀ p₀ v) M) := by
  have hcur := curC_dev_ok (resAr_ok hσ K Lt) (res_widenOK σ K) hI hband
  obtain ⟨t, ht, hf⟩ := QForm.lift_some_encl (K := K) Lt (K + j)
    (by rw [hcur.2.1]; omega) hcur.1
  refine ⟨t, ht, fun σ' hag hj => ?_⟩
  have h1 := hf σ' (fun i hi => hag i (hcur.2.1 ▸ hi)) (fun i hi => hag i hi) hj
  have hwf := QForm.lift_wf (Lt := Lt) (some (K + j)) hcur.2 hLt
  rw [mosF_eqC]
  have hs : ∀ pol : Pol, ∀ {A : NetCheck.QForm} {x : ℝ}, QForm.Encl K A σ' x →
      QForm.WF K Lt A → QForm.Encl K (sIof (resAr K Lt) pol A) σ'
        (sgn pol * x) ∧ QForm.WF K Lt (sIof (resAr K Lt) pol A) := by
    intro pol A x hA hwA
    cases pol
    · exact ⟨by simpa [sgn, sIof] using hA, hwA⟩
    · exact ⟨by simpa [sgn, sIof, resAr] using QForm.neg_encl hA, QForm.neg_wf hwA⟩
  obtain ⟨hs1, hs2⟩ := hs M.pol h1 hwf
  exact (pairF_ok hs1 hs2).congr rfl

theorem mosFs_ok_C (hσ : Val σ) (hI : InputsOK (resAr K Lt) (ResG σ K) I N₀ p₀ v)
    (hLt : K ≤ Lt) :
    ∀ (ms : List (Mos n r)), (∀ M ∈ ms, BandAtC fits F p₀ (volt N₀ p₀ v) M) → ∀ j : ℕ,
      ∃ τ : ℕ → ℝ, (∀ s, |τ s| ≤ 1) ∧ ∀ σ' : ℕ → ℝ, (∀ s < K, σ' s = σ s) →
        (∀ s, K + j ≤ s → σ' s = τ s) →
        FOK K Lt σ' (NetCheck.Dev.FitPVT.mosFs (resAr K Lt) fits NetCheck.QForm.widen N₀ I K j ms)
          (fun i => (ms.map (fun M => mosOutF F p₀ (volt N₀ p₀ v) M i)).sum)
  | [], _, j => ⟨fun _ => 0, by simp, fun σ' _ _ =>
      FOK.nil.congr (funext fun i => by simp)⟩
  | M :: ms, hms, j => by
    obtain ⟨t0, ht0, h0⟩ := mosF_ok_C hσ hI hLt (hms M (by simp)) j
    obtain ⟨τ, hτ, hrest⟩ := mosFs_ok_C hσ hI hLt ms (fun M' h => hms M' (by simp [h])) (j + 1)
    refine ⟨fun s => if s = K + j then t0 else τ s, fun s => by
      dsimp only; split_ifs <;> simp_all,
      fun σ' hag hτ' => ?_⟩
    have e0 : σ' (K + j) = t0 := by rw [hτ' _ le_rfl]; simp
    have e1 : ∀ s, K + (j + 1) ≤ s → σ' s = τ s := fun s hs => by
      rw [hτ' s (by omega)]; simp [show s ≠ K + j by omega]
    refine (FOK.append (h0 σ' hag e0) (hrest σ' hag e1)).congr (funext fun i => ?_)
    simp [List.map_cons]

/-- **Residual pass of the coordinate-fit check.** -/
theorem resPass_encl_C (hσ : Val σ) (hI : InputsOK (resAr K Lt) (ResG σ K) I N₀ p₀ v)
    (hLt : K ≤ Lt) (hband : ∀ M ∈ N₀.mosList, BandAtC fits F p₀ (volt N₀ p₀ v) M) :
    ∃ σ' : ℕ → ℝ, Val σ' ∧ (∀ s < K, σ' s = σ s) ∧
      FOK K Lt σ' (NetCheck.Dev.FitPVT.mosFs (resAr K Lt) fits NetCheck.QForm.widen N₀ I K 0
          N₀.mosList ++ N₀.elems.flatMap (elemF (resAr K Lt) N₀ I))
        (residualF N₀ F p₀ v) := by
  obtain ⟨τ, hτ, hm⟩ := mosFs_ok_C hσ hI hLt N₀.mosList hband 0
  set σ' : ℕ → ℝ := fun s => if s < K then σ s else τ s
  have hval : Val σ' := fun s => by
    simp only [σ']; split_ifs
    · exact hσ s
    · exact hτ s
  have hag : ∀ s < K, σ' s = σ s := fun s hs => by simp [σ', hs]
  refine ⟨σ', hval, hag, ?_⟩
  have h1 := hm σ' hag (fun s hs => by simp [σ', show ¬ s < K by omega])
  have h2 := elemFs_ok_gen hval (hI.resCongr hag) hLt N₀.elems
  exact (FOK.append h1 h2).congr (funext fun i => (residualF_split N₀ F p₀ v i).symm)

end Res

section Tube

variable {fits : FitTableC nx} {F : DevFam} {N₀ : Netlist n r nx} {p₀ : Params nx}
  {v : Fin n → ℝ} {I : Inputs NetCheck.Form} {σ : ℕ → ℝ} {L0 Lt : ℕ}

/-- The lifted partials `(gm, gds, gsb, gsb − (gm + gds))` of MOS number `j` (the forms
`FitPVT.mosJ` adds to `J`; the gain check's `FitPVT.mosParts`). -/
def liftPartsC (fits : FitTableC nx) (N₀ : Netlist n r nx) (I : Inputs NetCheck.Form)
    (L0 Lt j : ℕ) (M : Mos n r) :
    NetCheck.Form × NetCheck.Form × NetCheck.Form × NetCheck.Form :=
  NetCheck.Dev.FitPVT.mosParts fits N₀ I L0 Lt j M

/-- The partials of every MOS of a list (device `j` first) enclose the point family's partials. -/
def PartsAllC (fits : FitTableC nx) (F : DevFam) (σ' : ℕ → ℝ) (Lt : ℕ) (N₀ : Netlist n r nx)
    (p₀ : Params nx) (v : Fin n → ℝ) (I : Inputs NetCheck.Form) (L0 : ℕ) :
    ℕ → List (Mos n r) → Prop
  | j, M :: ms =>
      PartsEncl σ' Lt (liftPartsC fits N₀ I L0 Lt j M)
        (partF F p₀ (volt N₀ p₀ v) M (1, 0, 0)) (partF F p₀ (volt N₀ p₀ v) M (0, 1, 0))
        (-partF F p₀ (volt N₀ p₀ v) M (0, 0, 1)) ∧
      PartsAllC fits F σ' Lt N₀ p₀ v I L0 (j + 1) ms
  | _, [] => True

theorem mosJ_ok_C (hσ : Val σ) (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N₀ p₀ v)
    (hLt : L0 ≤ Lt) {M : Mos n r} (hband : BandAtC fits F p₀ (volt N₀ p₀ v) M) (j : ℕ) :
    ∃ t0 t1 t2 : ℝ, |t0| ≤ 1 ∧ |t1| ≤ 1 ∧ |t2| ≤ 1 ∧
      ∀ σ' : ℕ → ℝ, (∀ s < L0, σ' s = σ s) →
        σ' (L0 + 3 * j) = t0 → σ' (L0 + 3 * j + 1) = t1 → σ' (L0 + 3 * j + 2) = t2 →
        JOK Lt σ' (NetCheck.Dev.FitPVT.mosJ (tubeAr L0 Lt) fits NetCheck.Form.widen N₀ I L0 j M)
          (fun (i k : Fin n) => mosJacF F p₀ (volt N₀ p₀ v) M i.val k.val) ∧
        PartsEncl σ' Lt (liftPartsC fits N₀ I L0 Lt j M)
          (partF F p₀ (volt N₀ p₀ v) M (1, 0, 0)) (partF F p₀ (volt N₀ p₀ v) M (0, 1, 0))
          (-partF F p₀ (volt N₀ p₀ v) M (0, 0, 1)) := by
  have hd := derC_dev_ok (tubeAr_ok hσ L0 Lt) (tube_widenOK σ L0) hI hband
  simp only [← derCT_eq] at hd
  obtain ⟨hgm', hgds', hgsb'⟩ := hd
  obtain ⟨t0, ht0, f0⟩ := Form.lift_some_encl Lt (L0 + 3 * j) (by rw [hgm'.2]; omega) hgm'.1
  obtain ⟨t1, ht1, f1⟩ := Form.lift_some_encl Lt (L0 + 3 * j + 1) (by rw [hgds'.2]; omega)
    hgds'.1
  obtain ⟨t2, ht2, f2⟩ := Form.lift_some_encl Lt (L0 + 3 * j + 2) (by rw [hgsb'.2]; omega)
    hgsb'.1
  refine ⟨t0, t1, t2, ht0, ht1, ht2, fun σ' hag e0 e1 e2 => ?_⟩
  have a0 := f0 σ' (fun i hi => hag i (hgm'.2 ▸ hi)) e0
  have a1 := f1 σ' (fun i hi => hag i (hgds'.2 ▸ hi)) e1
  have a2 := f2 σ' (fun i hi => hag i (hgsb'.2 ▸ hi)) e2
  have w0 := Form.lift_wf (some (L0 + 3 * j)) hgm'.2 hLt
  have w1 := Form.lift_wf (some (L0 + 3 * j + 1)) hgds'.2 hLt
  have w2 := Form.lift_wf (some (L0 + 3 * j + 2)) hgsb'.2 hLt
  have aj := Form.sub_encl (w2.trans (Form.add_wf w0 w1).symm) a2
    (Form.add_encl (w0.trans w1.symm) a0 a1)
  have wj := Form.sub_wf w2 (Form.add_wf w0 w1)
  exact ⟨mosJ_cols_ok (L0 := L0) M _ _ _ a0 w0 a1 w1 aj wj,
    ⟨a0, w0⟩, ⟨a1, w1⟩, ⟨a2, w2⟩, ⟨aj, wj⟩⟩

theorem mosJs_ok_C (hσ : Val σ) (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N₀ p₀ v)
    (hLt : L0 ≤ Lt) :
    ∀ (ms : List (Mos n r)), (∀ M ∈ ms, BandAtC fits F p₀ (volt N₀ p₀ v) M) → ∀ j : ℕ,
      ∃ τ : ℕ → ℝ, (∀ s, |τ s| ≤ 1) ∧ ∀ σ' : ℕ → ℝ, (∀ s < L0, σ' s = σ s) →
        (∀ s, L0 + 3 * j ≤ s → σ' s = τ s) →
        JOK Lt σ' (NetCheck.Dev.FitPVT.mosJs (tubeAr L0 Lt) fits NetCheck.Form.widen N₀ I L0 j ms)
          (fun (i k : Fin n) => (ms.map (fun M =>
            mosJacF F p₀ (volt N₀ p₀ v) M i.val k.val)).sum) ∧
        PartsAllC fits F σ' Lt N₀ p₀ v I L0 j ms
  | [], _, j => ⟨fun _ => 0, by simp, fun σ' _ _ =>
      ⟨JOK.nil.congr (funext fun i => funext fun k => by simp), trivial⟩⟩
  | M :: ms, hms, j => by
    obtain ⟨t0, t1, t2, h0, h1, h2, hM⟩ := mosJ_ok_C hσ hI hLt (hms M (by simp)) j
    obtain ⟨τ, hτ, hrest⟩ := mosJs_ok_C hσ hI hLt ms (fun M' h => hms M' (by simp [h])) (j + 1)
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
    obtain ⟨jM, pM⟩ := hM σ' hag e0 e1 e2
    obtain ⟨jr, pr⟩ := hrest σ' hag er
    refine ⟨(JOK.append jM jr).congr (funext fun i => funext fun k => ?_), pM, pr⟩
    simp [List.map_cons]

/-- **Tube pass of the coordinate-fit check**; also the lifted partials. -/
theorem jacOf_encl_C (hσ : Val σ) (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N₀ p₀ v)
    (hLt : L0 ≤ Lt) (hmos : ∀ M ∈ N₀.mosList, mosOk M = true)
    (hband : ∀ M ∈ N₀.mosList, BandAtC fits F p₀ (volt N₀ p₀ v) M)
    (hd : DiffAtAll N₀ F p₀ v) :
    ∃ σ' : ℕ → ℝ, Val σ' ∧ (∀ s < L0, σ' s = σ s) ∧
      JOK Lt σ' (NetCheck.Dev.FitPVT.mosJs (tubeAr L0 Lt) fits NetCheck.Form.widen N₀ I L0 0
          N₀.mosList ++ N₀.elems.flatMap (elemJ (tubeAr L0 Lt)))
        (fun i k => fderiv ℝ (residualF N₀ F p₀) v (Pi.single k 1) i) ∧
      PartsAllC fits F σ' Lt N₀ p₀ v I L0 0 N₀.mosList := by
  obtain ⟨τ, hτ, hm⟩ := mosJs_ok_C hσ hI hLt N₀.mosList hband 0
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
    (fderiv_residualF_eq N₀ F p₀ v hb hd i k).symm)

end Tube

end NetSound.FitPVT
