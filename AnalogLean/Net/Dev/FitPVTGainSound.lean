import AnalogLean.Net.Dev.FitPVTSound
import AnalogLean.Net.Dev.FitGainSound
import NetCheck.Dev.FitPVTGain

/-!
# The coordinate-fit gain check is sound

`checkGCertC_sound`: a passing `NetCheck.Dev.FitPVT.checkGCertC fits N R Sp G s` proves the
PVT-box gain template: the DC statement of `checkCertC_sound` with
`MeetsGainFP N G D p v` added for the unique solution `v`.

At each point the gain definitions are the fitted kind's with the point family `Dp N D p`
(`meetsGainFP_iff_Dp`; `gainModelOkC` keeps a transfer source out of the model lists). The
right-hand side and the matrices are as `FitGainSound.lean`, with the coordinate fit's partials;
the broken netlist reads the lifted table at `p.snocExt vt`, which is the table at `p`
(`liftFit_atPt`).
-/

namespace NetSound.FitPVT

open NetCheck Net Matrix NetCheck.Dev.FitPVT NetSound.Fit
open NetCheck.Dev.Fit (exactD fx distinct)

variable {n r nx : ℕ}

/-! ## The right-hand side -/

section RHS

variable {fits : FitTableC nx} {D : DevFam} {Lt : ℕ} {σ : ℕ → ℝ} {N₀ : Netlist n r nx}
  {p₀ : Params nx} {x : Fin n → ℝ} {I : Inputs NetCheck.Form} {L0 : ℕ}

theorem mosRs_okC (v : Node n r) :
    ∀ (ms : List (Mos n r)) (j : ℕ), PartsAllC fits D σ Lt N₀ p₀ x I L0 j ms →
      ROK (n := n) Lt σ (NetCheck.Dev.FitPVT.mosRs fits N₀ I L0 Lt v j ms)
        (fun i => -(ms.map (fun M => mosColF D p₀ (volt N₀ p₀ x) M (nodeE v) i.val)).sum)
  | [], j, _ => ROK.nil.congr (funext fun i => by simp)
  | M :: ms, j, ⟨hM, hrest⟩ => by
    have ih := mosRs_okC v ms (j + 1) hrest
    refine (ROK.append (mosR_ok v M hM) ih).congr (funext fun i => ?_)
    simp only [Pi.add_apply, List.map_cons, List.sum_cons, mosColF]
    ring

theorem nodeR_okC (hP : PartsAllC fits D σ Lt N₀ p₀ x I L0 0 N₀.mosList) (v : Node n r)
    (hv : v.idx = none) :
    ROK (n := n) Lt σ (NetCheck.Dev.FitPVT.nodeR fits N₀ I L0 Lt v)
      (fun i => -((N₀.mosList.map (fun M =>
          mosColF D p₀ (volt N₀ p₀ x) M (nodeE v) i.val)).sum +
        (N₀.elems.map (resCol v i.val)).sum)) := by
  refine (ROK.append (mosRs_okC v _ 0 hP)
    (ROK.flatMap _ _ N₀.elems fun e _ => elemR_ok (Lt := Lt) (σ := σ) v hv e)).congr
    (funext fun i => ?_)
  simp only [Pi.add_apply, list_sum_map_neg, neg_add]

end RHS

/-- **The right-hand side of external parameter `k`** under the family. -/
theorem extR_okC {fits : FitTableC nx} {D : DevFam} {Lt : ℕ} {σ : ℕ → ℝ} {N₀ : Netlist n r nx}
    {p₀ : Params nx} {x : Fin n → ℝ} {I : Inputs NetCheck.Form} {L0 : ℕ}
    (hP : PartsAllC fits D σ Lt N₀ p₀ x I L0 0 N₀.mosList) (k : Fin nx) :
    ROK (n := n) Lt σ (NetCheck.Dev.FitPVT.extR fits N₀ I L0 Lt k.val)
      (fun i => -extDerF N₀ D p₀ x k i) := by
  have h1 := ROK.flatMap (Lt := Lt) (σ := σ) (n := n)
    (fun j => if (N₀.railVal j).isExt k.val = true then
      NetCheck.Dev.FitPVT.nodeR fits N₀ I L0 Lt (.rail j) else [])
    (fun j i => if (N₀.railVal j).isExt k.val = true then
      -((N₀.mosList.map (fun M =>
          mosColF D p₀ (volt N₀ p₀ x) M (nodeE (.rail j)) i.val)).sum +
        (N₀.elems.map (resCol (.rail j) i.val)).sum) else 0)
    (List.finRange r) (fun j _ => ROK.ite fun _ => nodeR_okC hP (.rail j) rfl)
  have h2 := ROK.flatMap (Lt := Lt) (σ := σ) (n := n) (isrcR Lt k.val) _ N₀.elems
    fun e _ => isrcR_ok k e
  refine (ROK.append h1 h2).congr (funext fun i => ?_)
  simp only [extDerF, Pi.add_apply]
  rw [← Fin.sum_univ_def]
  have e1 : ∀ j : Fin r, (if (N₀.railVal j).isExt k.val = true then
      -((N₀.mosList.map (fun M =>
          mosColF D p₀ (volt N₀ p₀ x) M (nodeE (.rail j)) i.val)).sum +
        (N₀.elems.map (resCol (.rail j) i.val)).sum) else 0) =
      -((if N₀.railVal j = .ext k then (1 : ℝ) else 0) *
        (N₀.mosList.map (fun M =>
          mosColF D p₀ (volt N₀ p₀ x) M (nodeE (.rail j)) i.val)).sum +
       (if N₀.railVal j = .ext k then (1 : ℝ) else 0) *
        (N₀.elems.map (resCol (.rail j) i.val)).sum) := fun j => by
    by_cases h : N₀.railVal j = .ext k
    · have h' : (N₀.railVal j).isExt k.val = true := (isExt_iff _ k).mpr h
      simp only [h', ↓reduceIte]; simp only [h, ↓reduceIte]; ring
    · have h' : ¬ (N₀.railVal j).isExt k.val = true := fun h'' => h ((isExt_iff _ k).mp h'')
      simp only [h', Bool.false_eq_true, ↓reduceIte]; simp only [h, ↓reduceIte]; ring
  simp only [e1, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [sum_fin_list_comm (fun j => if N₀.railVal j = .ext k then (1 : ℝ) else 0)
      (fun (M : Mos n r) (j : Fin r) =>
        mosColF D p₀ (volt N₀ p₀ x) M (nodeE (.rail j)) i.val),
    sum_fin_list_comm (fun j => if N₀.railVal j = .ext k then (1 : ℝ) else 0)
      (fun (e : Elem n r nx) (j : Fin r) => resCol (.rail j) i.val e)]
  simp only [mosColF_rails, resCol_rails]
  have e2 : (N₀.elems.map (linCol N₀ k i.val)).sum =
      (N₀.elems.map (fun e => match e with
        | .res _ a b g => (ind a i.val - ind b i.val) * ((g : ℝ) * (extW N₀ k a - extW N₀ k b))
        | _ => 0)).sum +
      (N₀.elems.map (fun e => match e with
        | .isrc _ a b val => (ind a i.val - ind b i.val) * srcW k val
        | _ => 0)).sum := by
    rw [← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    cases e <;> simp [linCol]
  rw [e2]
  simp only [list_sum_map_neg]
  ring_nf
  rfl

/-! ## The lifted table of the broken netlist -/

theorem winDC_liftFits (fits : FitTableC nx) (nm : String) :
    winDC (liftFits fits) nm = liftFit (winDC fits nm) := by
  have h : fitsOfC (liftFits fits) nm = (fitsOfC fits nm).map liftFit := by
    induction fits with
    | nil => rfl
    | cons q t ih =>
        by_cases hq : q.1 = nm
        · simp [fitsOfC, liftFits, hq] at ih ⊢
          rw [ih]
        · simp [fitsOfC, liftFits, hq] at ih ⊢
          exact ih
  unfold winDC winC
  rw [h]
  rcases fitsOfC fits nm with _ | ⟨w, _ | ⟨w', ws⟩⟩ <;> rfl

theorem winOkC_liftFit (w : FitDataC nx) : winOkC (liftFit w) = winOkC w := by
  unfold winOkC liftFit
  simp only [List.length_map, List.all_map]
  rfl

theorem liftFit_atPt (w : FitDataC nx) (p : Params nx) (vt : ℝ) :
    (liftFit w).atPt (p.snocExt vt) = w.atPt p := by
  have hs : (liftFit w).coords.map (normCoord (p.snocExt vt)) = w.coords.map (normCoord p) := by
    simp only [liftFit, List.map_map]
    apply List.map_congr_left
    intro c _
    rcases c with ⟨_ | k, mid, half⟩
    · simp [normCoord, coordVal, Coord.lift, Params.snocExt]
    · simp [normCoord, coordVal, Coord.lift, Params.snocExt]
  simp only [FitDataC.atPt, hs]
  rfl

/-! ## The gain leaf -/

/-- **Coordinate-fit gain leaf soundness**: at every tube point where the bands hold, the gain
claim for the point family. -/
theorem checkGainLeaf_soundC {fits : FitTableC nx} {N : Netlist n r nx} {F : DevFam}
    {G : GainSpec n} {B : NetCheck.Box} {L : LeafData} {gd : GainData} (hL : LeafOK N B L)
    (h : Dev.FitPVT.checkGainLeaf fits N G B L gd = true) (p : Params nx)
    (hp : InBox B p) (y : Fin n → ℝ) (hy : y ∈ tube (leafCert N B L).w)
    (hbd : ∀ M ∈ N.mosList, BandAtC fits F p (volt N p (ctr N B L p + y)) M ∧
      DifferentiableAt ℝ (F M.name p.T) (mosU (volt N p (ctr N B L p + y)) M)) :
    MeetsGainF N G F p (ctr N B L p + y) := by
  simp only [Dev.FitPVT.checkGainLeaf, Bool.and_eq_true] at h
  obtain ⟨⟨hst, hrows⟩, hmin⟩ := h
  obtain ⟨hwl, hwp, hspec⟩ := gainStructureOk_spec hst
  have hmin' := of_decide_eq_true hmin
  have hrow := gainRowsOk_spec hrows
  set x := ctr N B L p + y with hx
  have hσ := tubeVal_val hL hp hy
  have hI := tubeInputs_ok hL hp hy (tubeLt N)
  have hLt : tubeL0 n nx ≤ tubeLt N := by simp [tubeLt]
  have hmos : ∀ M ∈ N.mosList, mosOk M = true := fun M hM => hL.mosOk hM
  have hq : (GainCert.ofData (n := n) gd).q < 1 := by show (9 / 10 : ℝ) < 1; norm_num
  unfold MeetsGainF
  cases hk : G.kind with
  | transfer src o =>
    obtain ⟨hsrc, -⟩ := gainSpecOk_transfer hk hspec
    have hM : Dev.FitPVT.gainM fits N G B L = (Dev.FitPVT.circuitForms fits N B L).jac := by
      simp only [Dev.FitPVT.gainM, hk]
    have hR : Dev.FitPVT.gainR fits N G B L = Dev.FitPVT.srcR fits N src B L := by
      simp only [Dev.FitPVT.gainR, hk]
    rw [hM, hR] at hrow
    simp only [gainBound, gainSg, gainOut, hk] at hmin'
    obtain ⟨hBq, hself⟩ := gainRows_sound (tubeLt N) gd _ _ hwl hrow
    obtain ⟨σ', hσ', -, hJ, hP⟩ := jacOf_encl_C hσ hI hLt hmos (fun M hM => (hbd M hM).1)
      (fun M hM => (hbd M hM).2)
    have hJ' : JOK (tubeLt N) σ' (Dev.FitPVT.circuitForms fits N B L).jac (jacF N F p x) := hJ
    have hRk : ROK (n := n) (tubeLt N) σ' (Dev.FitPVT.srcR fits N src B L)
        (fun i => -extDerF N F p x ⟨src, hsrc⟩ i) := extR_okC hP ⟨src, hsrc⟩
    obtain ⟨a, ha, hab⟩ := transferGainF_of_bounds N F p ⟨src, hsrc⟩ x
      (fun M hM => (hbd M hM).2) _ _ _ _ _ _ (gainW_pos gd hwp) hq hBq hself
      (fun i k => bm_bound hσ' gd hJ' i k) (fun i => gainRg_sound hσ' gd hJ' hRk i) o
    have hm2 : ((G.min : ℚ) : ℝ) ≤ Net.gainSign G * (GainCert.ofData (n := n) gd).xt o -
        (GainCert.ofData (n := n) gd).w o := by
      have h := gainMin_sound hmin'
      simp only [ofFx] at h
      push_cast at h
      rw [gainSign_cast] at h
      simp only [GainCert.ofData, ofFx]
      linarith
    exact ⟨hsrc, a, ha, hm2.trans (Net.gainSign_le G hab)⟩
  | loop dev =>
    obtain ⟨g, hb⟩ := gainSpecOk_loop hk hspec
    have hM : Dev.FitPVT.gainM fits N G B L = Dev.FitPVT.brkJac fits N dev g.val B L := by
      simp only [Dev.FitPVT.gainM, hk, hb]
    have hR : Dev.FitPVT.gainR fits N G B L = Dev.FitPVT.brkR fits N dev g.val B L := by
      simp only [Dev.FitPVT.gainR, hk, hb]
    rw [hM, hR] at hrow
    simp only [gainBound, gainSg, gainOut, hk, hb] at hmin'
    obtain ⟨hBq, hself⟩ := gainRows_sound (tubeLt N) gd _ _ hwl hrow
    have hI' : InputsOK (tubeAr (tubeL0 n nx) (tubeLt N))
        (TubeG (tubeVal N B L p y) (tubeL0 n nx))
        (brkInputs (tubeL0 n nx) (gainInputs N B L) g.val) (N.breakAt dev)
        (p.snocExt (x g)) x :=
      inputsOK_breakAt hI (tubeInputs_P_length hL (tubeLt N))
        (tubeAr_ok hσ (tubeL0 n nx) (tubeLt N)).zero dev g _ (hI.X g)
    have hbd' : ∀ M' ∈ (N.breakAt dev).mosList,
        BandAtC (liftFits fits) F (p.snocExt (x g))
          (volt (N.breakAt dev) (p.snocExt (x g)) x) M' ∧
        DifferentiableAt ℝ (F M'.name (p.snocExt (x g)).T)
          (mosU (volt (N.breakAt dev) (p.snocExt (x g)) x) M') := by
      intro M' hM'
      obtain ⟨M, hM, hn, hu⟩ := mosU_breakAt hb p x M' hM'
      obtain ⟨b1, b2⟩ := hbd M hM
      unfold BandAtC at b1 ⊢
      rw [hn, hu, Params.snocExt_T, winDC_liftFits]
      simp only [winOkC_liftFit, liftFit_atPt]
      exact ⟨b1, b2⟩
    obtain ⟨σ', hσ', -, hJ, hP⟩ := jacOf_encl_C hσ hI' hLt (mosOk_breakAt dev hmos)
      (fun M hM => (hbd' M hM).1) (fun M hM => (hbd' M hM).2)
    have hJ' : JOK (tubeLt N) σ' (Dev.FitPVT.brkJac fits N dev g.val B L)
        (jacF (N.breakAt dev) F (p.snocExt (x g)) x) := hJ
    have hRk : ROK (n := n) (tubeLt N) σ' (Dev.FitPVT.brkR fits N dev g.val B L)
        (fun i => -extDerF (N.breakAt dev) F (p.snocExt (x g)) x (Fin.last nx) i) :=
      extR_okC hP (Fin.last nx)
    obtain ⟨a, ha, hab⟩ := transferGainF_of_bounds (N.breakAt dev) F (p.snocExt (x g))
      (Fin.last nx) x (fun M hM => (hbd' M hM).2) _ _ _ _ _ _ (gainW_pos gd hwp) hq hBq hself
      (fun i k => bm_bound hσ' gd hJ' i k) (fun i => gainRg_sound hσ' gd hJ' hRk i) g
    have hm2 : ((G.min : ℚ) : ℝ) ≤ Net.gainSign G * (-(GainCert.ofData (n := n) gd).xt g) -
        (GainCert.ofData (n := n) gd).w g := by
      have h := gainMin_sound hmin'
      simp only [ofFx] at h
      push_cast at h
      rw [gainSign_cast] at h
      simp only [GainCert.ofData, ofFx]
      linarith
    refine ⟨-a, loopGainF_of_transfer N F p x dev hb ha, hm2.trans (Net.gainSign_le G ?_)⟩
    rw [show -a - -(GainCert.ofData (n := n) gd).xt g =
      -(a - (GainCert.ofData (n := n) gd).xt g) by ring, abs_neg]
    exact hab

/-! ## Leaf, cover, certificate -/

theorem checkLeaf_bandsC {fits : FitTableC nx} {N : Netlist n r nx} {R : Ranges nx}
    {D : DevFamP} (hfo : fitsOkC fits = true) (hP : PolCons N)
    (hwin : ∀ M ∈ N.mosList, (winC fits M.name).isSome = true)
    (hfit : FitsAllFP R N fits D)
    {B : NetCheck.Box} {L : LeafData} {Sp : Spec n}
    (h : Dev.FitPVT.checkLeaf fits N B L Sp = true) (p : Params nx) (hp : InBox B p)
    (hR : p.In R) (y : Fin n → ℝ) (hy : y ∈ tube (leafCert N B L).w) :
    ∀ M ∈ N.mosList, BandAtC fits (Dp N D p) p (volt N p (ctr N B L p + y)) M ∧
      DifferentiableAt ℝ (Dp N D p M.name p.T) (mosU (volt N p (ctr N B L p + y)) M) := by
  simp only [Dev.FitPVT.checkLeaf, Bool.and_eq_true] at h
  obtain ⟨hst, hstg⟩ := h
  have hL := LeafOK.of_structureOk hst
  simp only [Dev.FitPVT.leafStagesOk, Bool.and_eq_true] at hstg
  obtain ⟨⟨⟨hg, -⟩, -⟩, -⟩ := hstg
  have hwM : ∀ M ∈ N.mosList, ∃ w, winC fits M.name = some w := fun M hM =>
    Option.isSome_iff_exists.mp (hwin M hM)
  have hokM : ∀ M ∈ N.mosList, winOkC (winDC fits M.name) = true := fun M hM => by
    obtain ⟨w, hw⟩ := hwM M hM
    rw [winDC_of_winC hw]; exact winOkC_of_mem hfo (winC_mem hw)
  intro M hM
  simp only [Dev.FitPVT.guardsOk, List.all_eq_true, decide_eq_true_eq] at hg
  obtain ⟨a, b, c⟩ := guards_windowC (tubeVal_val hL hp hy)
    (tubeInputs_ok hL hp hy (tubeLt N)) hokM hg M hM
  obtain ⟨w, hw⟩ := hwM M hM
  have hwd := winDC_of_winC hw
  exact band_of_windowC (hokM M hM) (hwd ▸ localFit_at hP hfit hR hM (winC_mem hw))
    ⟨a.le, b.le, c.le⟩

theorem checkGLeaf_soundC {fits : FitTableC nx} {N : Netlist n r nx} {R : Ranges nx}
    {D : DevFamP} (hfo : fitsOkC fits = true) (hP : PolCons N)
    (hwin : ∀ M ∈ N.mosList, (winC fits M.name).isSome = true)
    (hfit : FitsAllFP R N fits D) {B : NetCheck.Box} {L : LeafData} {Sp : Spec n}
    {G : GainSpec n} (hG : gainModelOkC N G = true) {gd : GainData}
    (h : Dev.FitPVT.checkGLeaf fits N B L Sp G gd = true) (p : Params nx)
    (hp : InBox B p) (hR : p.In R) :
    ∃ v, IsDCSolutionFP N D p v ∧ MeetsWindowsFC N Sp fits p v ∧
      (∀ v', IsDCSolutionFP N D p v' → (∀ i, |v' i - v i| ≤ ((Sp.rad i : ℚ) : ℝ)) → v' = v) ∧
      MeetsGainFP N G D p v := by
  simp only [Dev.FitPVT.checkGLeaf, Bool.and_eq_true] at h
  obtain ⟨hdc, hg⟩ := h
  have hL : LeafOK N B L := by
    simp only [Dev.FitPVT.checkLeaf, Bool.and_eq_true] at hdc
    exact LeafOK.of_structureOk hdc.1
  have hsem := checkLeaf_soundC hfo hP hwin hfit hdc
  obtain ⟨hw, hq, hη, -, hrad, Bm, ρ, hBq, hself, hall⟩ := hsem
  obtain ⟨hres, htube⟩ := hall p hp hR
  set F := Dp N D p
  set c := (leafCert N B L).centre N.T0 p
  have hJ : ∀ y ∈ tube (leafCert N B L).w, HasFDerivAt (fun y => residualF N F p (c + y))
      (fderiv ℝ (residualF N F p) (c + y)) y := by
    intro y hy
    have h1 := (residualF_differentiableAt N F p (c + y) (htube y hy).1).hasFDerivAt
    have h2 := h1.comp y ((hasFDerivAt_id y).const_add c)
    simpa using h2
  obtain ⟨y, hy, hG0, hin, huniq⟩ := leaf_core (fun y => residualF N F p (c + y))
    (leafCert N B L).C Bm (leafCert N B L).w ρ hw (leafCert N B L).q (leafCert N B L).η hq hη
    _ hJ (fun y hy => (htube y hy).2.2) (by simpa using hres) hBq hself
  refine ⟨c + y, (isDCSolutionFP_iff_Dp N hP D p _).2 ((isDCSolutionF_iff _ _ _ _).mpr hG0),
    (htube y hy).2.1, fun v' hv' hnear => ?_, ?_⟩
  · have hv'' := (isDCSolutionF_iff _ _ _ _).mp ((isDCSolutionFP_iff_Dp N hP D p _).1 hv')
    have hy' : v' - c ∈ tube (leafCert N B L).w := by
      refine mem_tube_of_near (leafCert N B L).w y (v' - c) (leafCert N B L).η hin fun i => ?_
      have := hnear i
      simp only [Pi.add_apply] at this
      simp only [Pi.sub_apply]
      calc |v' i - c i - y i| = |v' i - (c i + y i)| := by ring_nf
        _ ≤ ((Sp.rad i : ℚ) : ℝ) := this
        _ ≤ (leafCert N B L).η * (leafCert N B L).w i := hrad i
    have := huniq _ hy' (by simpa using hv'')
    rw [← this]; simp
  · rw [meetsGainFP_iff_Dp N hP G hG]
    exact checkGainLeaf_soundC hL hg p hp y hy
      (checkLeaf_bandsC hfo hP hwin hfit hdc p hp hR y hy)

theorem checkGTree_allLeavesC (fits : FitTableC nx) (N : Netlist n r nx) (Sp : Spec n)
    (G : GainSpec n) :
    ∀ (k : ℕ) (t : GTree) (B : NetCheck.Box),
      Dev.FitPVT.checkGTree fits N Sp G k t B = true → B.length = 7 + nx →
      GTree.AllLeaves (fun IB d g => Dev.FitPVT.checkGLeaf fits N (boxOf IB) d Sp G g = true)
        t (ibox (7 + nx) B)
  | _, .leaf d g, B, h, hl => by
    simp only [GTree.AllLeaves, boxOf_ibox hl]
    simpa [Dev.FitPVT.checkGTree] using h
  | 0, .split _ _ _ _, _, h, _ => by simp [Dev.FitPVT.checkGTree] at h
  | k + 1, .split dim cut lo hi, B, h, hl => by
    simp only [Dev.FitPVT.checkGTree, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    refine ⟨hl ▸ hd, ?_, ?_⟩
    · rw [← ibox_lowerBox B dim cut hd]
      exact checkGTree_allLeavesC fits N Sp G k lo _ hlo (by rw [lowerBox_length, hl])
    · rw [← ibox_upperBox B dim cut hd]
      exact checkGTree_allLeavesC fits N Sp G k hi _ hhi (by rw [upperBox_length, hl])

/-- **The coordinate-fit gain cover check is sound.** -/
theorem checkCoverGain_soundC (fits : FitTableC nx) (N : Netlist n r nx) (R : Ranges nx)
    (Sp : Spec n) (G : GainSpec n) (t : GTree)
    (h : Dev.FitPVT.checkCoverGain fits N R Sp G t = true) :
    (∃ p : Params nx, p.In R) ∧ (∃ D, FitsAllFP R N fits D) ∧
      ∀ D : DevFamP, FitsAllFP R N fits D → ∀ p : Params nx, p.In R →
        ∃ v, IsDCSolutionFP N D p v ∧ MeetsWindowsFC N Sp fits p v ∧
          (∀ v', IsDCSolutionFP N D p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
          MeetsGainFP N G D p v := by
  simp only [Dev.FitPVT.checkCoverGain, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hR⟩, hfo⟩, ho⟩, hG⟩, hwin⟩, -⟩, -⟩, ht⟩ := h
  have hP := (ownOk_spec ho).2
  refine ⟨exists_in_of_rangesOk hR, fitsAllFP_of_ok R hfo ho, fun D hfit p hp => ?_⟩
  obtain ⟨IB, d, g, hc, hmem⟩ := GTree.cover _ t (ibox (7 + nx) (rootBox R))
    (checkGTree_allLeavesC fits N Sp G _ t _ ht (rootBox_length hR)) p.toVec
    (rootBox_mem hR p hp)
  have hp' : InBox (boxOf IB) p := by
    unfold InBox; rw [ibox_boxOf]; exact hmem
  exact checkGLeaf_soundC hfo hP hwin hfit hG hc p hp' hp

/-- **The coordinate-fit gain certificate check is sound**: the PVT-box gain template. -/
theorem checkGCertC_sound (fits : FitTableC nx) (N : Netlist n r nx) (R : Ranges nx)
    (Sp : Spec n) (G : GainSpec n) (s : String)
    (h : Dev.FitPVT.checkGCertC fits N R Sp G s = true) :
    (∃ p : Params nx, p.In R) ∧ (∃ D, FitsAllFP R N fits D) ∧
      ∀ D : DevFamP, FitsAllFP R N fits D → ∀ p : Params nx, p.In R →
        ∃ v, IsDCSolutionFP N D p v ∧ MeetsWindowsFC N Sp fits p v ∧
          (∀ v', IsDCSolutionFP N D p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
          MeetsGainFP N G D p v := by
  unfold Dev.FitPVT.checkGCertC at h
  split at h
  · exact checkCoverGain_soundC fits N R Sp G _ h
  · exact absurd h (by simp)

end NetSound.FitPVT
