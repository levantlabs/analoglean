import AnalogLean.Net.Dev.FitNet
import AnalogLean.Net.Sound.Assembly

/-!
# The fit check's residual and tube passes are sound

Where each MOS's device function is within its window's bands of the fitted polynomial at its
bias (`BandAt`), the residual pass's `F` entries enclose `residualF` (`resPass_encl_F`) and the
tube pass's `J` entries enclose the closed-form Jacobian (`jacOf_encl_F`). The linear elements'
entries are the original ones (`elemFs_ok_gen`, `elemJs_ok`).
-/

namespace NetSound.Fit

open NetCheck Net NetCheck.Dev.Fit

variable {n r nx : ℕ}

/-- At terminal voltages `V`, the MOS `M`'s window is admissible and its device function is
within the window's bands of the polynomial (value and the three partials) at its bias. -/
def BandAt (fits : FitTable) (D : DevFam) (p : Params nx) (V : Node n r → ℝ) (M : Mos n r) :
    Prop :=
  let w := winD fits M.name
  let u := mosU V M
  winOk w = true ∧
    |D M.name p.T u - w.poly u| ≤ w.epsI ∧
    |fderiv ℝ (D M.name p.T) u (1, 0, 0) - fderiv ℝ w.poly u (1, 0, 0)| ≤ w.epsGm ∧
    |fderiv ℝ (D M.name p.T) u (0, 1, 0) - fderiv ℝ w.poly u (0, 1, 0)| ≤ w.epsGds ∧
    |fderiv ℝ (D M.name p.T) u (0, 0, 1) - fderiv ℝ w.poly u (0, 0, 1)| ≤ w.epsGmb

theorem mosF_eqF {α : Type} (ar : Ar α) (fits : FitTable) (wid : α → ℤ → α)
    (N : Netlist n r nx) (I : Inputs α) (K j : ℕ) (M : Mos n r) :
    NetCheck.Dev.Fit.mosF ar fits wid N I K j M =
      pairF ar M.d M.s (sIof ar M.pol (ar.lift (curF ar wid
        (coords ar N I M (winD fits M.name)) (winD fits M.name)) (some (K + j)))) := by
  obtain ⟨_, pol, _, _, _, _, _, _⟩ := M; cases pol <;> rfl

section Res

variable {fits : FitTable} {D : DevFam} {N₀ : Netlist n r nx} {p₀ : Params nx} {v : Fin n → ℝ}
  {I : Inputs NetCheck.QForm} {σ : ℕ → ℝ} {K Lt : ℕ}

theorem mosF_ok_F (hσ : Val σ) (hI : InputsOK (resAr K Lt) (ResG σ K) I N₀ p₀ v)
    (hLt : K ≤ Lt) {M : Mos n r} (hband : BandAt fits D p₀ (volt N₀ p₀ v) M) (j : ℕ) :
    ∃ t : ℝ, |t| ≤ 1 ∧ ∀ σ' : ℕ → ℝ, (∀ s < K, σ' s = σ s) → σ' (K + j) = t →
      FOK K Lt σ' (NetCheck.Dev.Fit.mosF (resAr K Lt) fits NetCheck.QForm.widen N₀ I K j M)
        (mosOutF D p₀ (volt N₀ p₀ v) M) := by
  obtain ⟨hw, hval, -⟩ := hband
  obtain ⟨ha, hb, hc⟩ := coords_ok (resAr_ok hσ K Lt) hI M hw
  have hcur := curF_ok (resAr_ok hσ K Lt) (res_widenOK σ K) hw ha hb hc
    (I := D M.name p₀.T (mosU (volt N₀ p₀ v) M)) (by rw [← poly_eq]; exact hval)
  obtain ⟨t, ht, hf⟩ := QForm.lift_some_encl (K := K) Lt (K + j)
    (by rw [hcur.2.1]; omega) hcur.1
  refine ⟨t, ht, fun σ' hag hj => ?_⟩
  have h1 := hf σ' (fun i hi => hag i (hcur.2.1 ▸ hi)) (fun i hi => hag i hi) hj
  have hwf := QForm.lift_wf (Lt := Lt) (some (K + j)) hcur.2 hLt
  rw [mosF_eqF]
  have hs : ∀ pol : Pol, ∀ {A : NetCheck.QForm} {x : ℝ}, QForm.Encl K A σ' x →
      QForm.WF K Lt A → QForm.Encl K (sIof (resAr K Lt) pol A) σ'
        (sgn pol * x) ∧ QForm.WF K Lt (sIof (resAr K Lt) pol A) := by
    intro pol A x hA hwA
    cases pol
    · exact ⟨by simpa [sgn, sIof] using hA, hwA⟩
    · exact ⟨by simpa [sgn, sIof, resAr] using QForm.neg_encl hA, QForm.neg_wf hwA⟩
  obtain ⟨hs1, hs2⟩ := hs M.pol h1 hwf
  exact (pairF_ok hs1 hs2).congr rfl

theorem mosFs_ok_F (hσ : Val σ) (hI : InputsOK (resAr K Lt) (ResG σ K) I N₀ p₀ v)
    (hLt : K ≤ Lt) :
    ∀ (ms : List (Mos n r)), (∀ M ∈ ms, BandAt fits D p₀ (volt N₀ p₀ v) M) → ∀ j : ℕ,
      ∃ τ : ℕ → ℝ, (∀ s, |τ s| ≤ 1) ∧ ∀ σ' : ℕ → ℝ, (∀ s < K, σ' s = σ s) →
        (∀ s, K + j ≤ s → σ' s = τ s) →
        FOK K Lt σ' (NetCheck.Dev.Fit.mosFs (resAr K Lt) fits NetCheck.QForm.widen N₀ I K j ms)
          (fun i => (ms.map (fun M => mosOutF D p₀ (volt N₀ p₀ v) M i)).sum)
  | [], _, j => ⟨fun _ => 0, by simp, fun σ' _ _ =>
      FOK.nil.congr (funext fun i => by simp)⟩
  | M :: ms, hms, j => by
    obtain ⟨t0, ht0, h0⟩ := mosF_ok_F hσ hI hLt (hms M (by simp)) j
    obtain ⟨τ, hτ, hrest⟩ := mosFs_ok_F hσ hI hLt ms (fun M' h => hms M' (by simp [h])) (j + 1)
    refine ⟨fun s => if s = K + j then t0 else τ s, fun s => by
      dsimp only; split_ifs <;> simp_all,
      fun σ' hag hτ' => ?_⟩
    have e0 : σ' (K + j) = t0 := by rw [hτ' _ le_rfl]; simp
    have e1 : ∀ s, K + (j + 1) ≤ s → σ' s = τ s := fun s hs => by
      rw [hτ' s (by omega)]; simp [show s ≠ K + j by omega]
    refine (FOK.append (h0 σ' hag e0) (hrest σ' hag e1)).congr (funext fun i => ?_)
    simp [List.map_cons]

/-- **Residual pass of the fit check.** -/
theorem resPass_encl_F (hσ : Val σ) (hI : InputsOK (resAr K Lt) (ResG σ K) I N₀ p₀ v)
    (hLt : K ≤ Lt) (hband : ∀ M ∈ N₀.mosList, BandAt fits D p₀ (volt N₀ p₀ v) M) :
    ∃ σ' : ℕ → ℝ, Val σ' ∧ (∀ s < K, σ' s = σ s) ∧
      FOK K Lt σ' (NetCheck.Dev.Fit.mosFs (resAr K Lt) fits NetCheck.QForm.widen N₀ I K 0
          N₀.mosList ++ N₀.elems.flatMap (elemF (resAr K Lt) N₀ I))
        (residualF N₀ D p₀ v) := by
  obtain ⟨τ, hτ, hm⟩ := mosFs_ok_F hσ hI hLt N₀.mosList hband 0
  set σ' : ℕ → ℝ := fun s => if s < K then σ s else τ s
  have hval : Val σ' := fun s => by
    simp only [σ']; split_ifs
    · exact hσ s
    · exact hτ s
  have hag : ∀ s < K, σ' s = σ s := fun s hs => by simp [σ', hs]
  refine ⟨σ', hval, hag, ?_⟩
  have h1 := hm σ' hag (fun s hs => by simp [σ', show ¬ s < K by omega])
  have h2 := elemFs_ok_gen hval (hI.resCongr hag) hLt N₀.elems
  exact (FOK.append h1 h2).congr (funext fun i => (residualF_split N₀ D p₀ v i).symm)

end Res

section Tube

variable {fits : FitTable} {D : DevFam} {N₀ : Netlist n r nx} {p₀ : Params nx} {v : Fin n → ℝ}
  {I : Inputs NetCheck.Form} {σ : ℕ → ℝ} {L0 Lt : ℕ}

/-- The lifted partials `(gm, gds, gsb, gsb − (gm + gds))` of MOS number `j` (the forms
`Fit.mosJ` adds to `J`; the gain check's `Fit.mosParts`). -/
def liftPartsF (fits : FitTable) (N₀ : Netlist n r nx) (I : Inputs NetCheck.Form)
    (L0 Lt j : ℕ) (M : Mos n r) :
    NetCheck.Form × NetCheck.Form × NetCheck.Form × NetCheck.Form :=
  let ar := tubeAr L0 Lt
  let w := winD fits M.name
  let g := derF ar NetCheck.Form.widen (coords ar N₀ I M w) w
  let gm := ar.lift g.1 (some (L0 + 3 * j))
  let gds := ar.lift g.2.1 (some (L0 + 3 * j + 1))
  let gsb := ar.lift g.2.2 (some (L0 + 3 * j + 2))
  (gm, gds, gsb, ar.sub gsb (ar.add gm gds))

/-- The partials of every MOS of a list (device `j` first) enclose the family's partials at
the node voltages `v` (`gm`, `gds`, `gsb = −∂/∂vbs`). -/
def PartsAllF (fits : FitTable) (D : DevFam) (σ' : ℕ → ℝ) (Lt : ℕ) (N₀ : Netlist n r nx)
    (p₀ : Params nx) (v : Fin n → ℝ) (I : Inputs NetCheck.Form) (L0 : ℕ) :
    ℕ → List (Mos n r) → Prop
  | j, M :: ms =>
      PartsEncl σ' Lt (liftPartsF fits N₀ I L0 Lt j M)
        (partF D p₀ (volt N₀ p₀ v) M (1, 0, 0)) (partF D p₀ (volt N₀ p₀ v) M (0, 1, 0))
        (-partF D p₀ (volt N₀ p₀ v) M (0, 0, 1)) ∧
      PartsAllF fits D σ' Lt N₀ p₀ v I L0 (j + 1) ms
  | _, [] => True

theorem mosJ_ok_F (hσ : Val σ) (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N₀ p₀ v)
    (hLt : L0 ≤ Lt) {M : Mos n r} (hband : BandAt fits D p₀ (volt N₀ p₀ v) M) (j : ℕ) :
    ∃ t0 t1 t2 : ℝ, |t0| ≤ 1 ∧ |t1| ≤ 1 ∧ |t2| ≤ 1 ∧
      ∀ σ' : ℕ → ℝ, (∀ s < L0, σ' s = σ s) →
        σ' (L0 + 3 * j) = t0 → σ' (L0 + 3 * j + 1) = t1 → σ' (L0 + 3 * j + 2) = t2 →
        JOK Lt σ' (NetCheck.Dev.Fit.mosJ (tubeAr L0 Lt) fits NetCheck.Form.widen N₀ I L0 j M)
          (fun (i k : Fin n) => mosJacF D p₀ (volt N₀ p₀ v) M i.val k.val) ∧
        PartsEncl σ' Lt (liftPartsF fits N₀ I L0 Lt j M)
          (partF D p₀ (volt N₀ p₀ v) M (1, 0, 0)) (partF D p₀ (volt N₀ p₀ v) M (0, 1, 0))
          (-partF D p₀ (volt N₀ p₀ v) M (0, 0, 1)) := by
  obtain ⟨hw, -, hgm, hgds, hgb⟩ := hband
  obtain ⟨ha, hb, hc⟩ := coords_ok (tubeAr_ok hσ L0 Lt) hI M hw
  rw [poly_fderiv] at hgm hgds hgb
  simp only [mul_one, mul_zero, add_zero, zero_add] at hgm hgds hgb
  obtain ⟨hgm', hgds', hgsb'⟩ := derF_ok (tubeAr_ok hσ L0 Lt) (tube_widenOK σ L0) hw ha hb hc
    hgm hgds hgb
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

theorem mosJs_ok_F (hσ : Val σ) (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N₀ p₀ v)
    (hLt : L0 ≤ Lt) :
    ∀ (ms : List (Mos n r)), (∀ M ∈ ms, BandAt fits D p₀ (volt N₀ p₀ v) M) → ∀ j : ℕ,
      ∃ τ : ℕ → ℝ, (∀ s, |τ s| ≤ 1) ∧ ∀ σ' : ℕ → ℝ, (∀ s < L0, σ' s = σ s) →
        (∀ s, L0 + 3 * j ≤ s → σ' s = τ s) →
        JOK Lt σ' (NetCheck.Dev.Fit.mosJs (tubeAr L0 Lt) fits NetCheck.Form.widen N₀ I L0 j ms)
          (fun (i k : Fin n) => (ms.map (fun M =>
            mosJacF D p₀ (volt N₀ p₀ v) M i.val k.val)).sum) ∧
        PartsAllF fits D σ' Lt N₀ p₀ v I L0 j ms
  | [], _, j => ⟨fun _ => 0, by simp, fun σ' _ _ =>
      ⟨JOK.nil.congr (funext fun i => funext fun k => by simp), trivial⟩⟩
  | M :: ms, hms, j => by
    obtain ⟨t0, t1, t2, h0, h1, h2, hM⟩ := mosJ_ok_F hσ hI hLt (hms M (by simp)) j
    obtain ⟨τ, hτ, hrest⟩ := mosJs_ok_F hσ hI hLt ms (fun M' h => hms M' (by simp [h])) (j + 1)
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

/-- **Tube pass of the fit check**, at any point where every device function is differentiable
at its bias and within its bands; also the lifted partials (for the gain right-hand side). -/
theorem jacOf_encl_F (hσ : Val σ) (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N₀ p₀ v)
    (hLt : L0 ≤ Lt) (hmos : ∀ M ∈ N₀.mosList, mosOk M = true)
    (hband : ∀ M ∈ N₀.mosList, BandAt fits D p₀ (volt N₀ p₀ v) M)
    (hd : DiffAtAll N₀ D p₀ v) :
    ∃ σ' : ℕ → ℝ, Val σ' ∧ (∀ s < L0, σ' s = σ s) ∧
      JOK Lt σ' (NetCheck.Dev.Fit.mosJs (tubeAr L0 Lt) fits NetCheck.Form.widen N₀ I L0 0
          N₀.mosList ++ N₀.elems.flatMap (elemJ (tubeAr L0 Lt)))
        (fun i k => fderiv ℝ (residualF N₀ D p₀) v (Pi.single k 1) i) ∧
      PartsAllF fits D σ' Lt N₀ p₀ v I L0 0 N₀.mosList := by
  obtain ⟨τ, hτ, hm⟩ := mosJs_ok_F hσ hI hLt N₀.mosList hband 0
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
    (fderiv_residualF_eq N₀ D p₀ v hb hd i k).symm)

end Tube

end NetSound.Fit
