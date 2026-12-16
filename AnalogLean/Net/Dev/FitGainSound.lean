import AnalogLean.Net.Dev.FitSound
import AnalogLean.Net.Dev.FitGainNet
import AnalogLean.Net.Sound.Gain
import NetCheck.Dev.FitGain

/-!
# The fit gain check is sound

`checkGCertF_sound`: a passing `NetCheck.Dev.Fit.checkGCert fits N R Sp G s` proves the fitted
gain statement of `LocalFit.lean`'s template: the DC statement of `checkCertF_sound` with
`MeetsGainF N G D p v` added for the unique solution `v`.

The right-hand side `extR` encloses `−extDerF` (`extR_okF`, from the tube pass's lifted
partials); the matrices are the tube passes of `N` and of the broken netlist (`jacOf_encl_F`,
whose biases are `N`'s at `vt = v g`, `mosU_breakAt`); the integer comparisons
(`bm_bound`, `gainRows_sound`, `gainMin_sound`, `gainRg_sound`) and the linear elements'
entries are the original lemmas.
-/

namespace NetSound.Fit

open NetCheck Net Matrix
open NetCheck.Dev.Fit (fitsOk win winD winOk)

variable {n r nx : ℕ}

/-! ## The right-hand side -/

section RHS

variable {fits : FitTable} {D : DevFam} {Lt : ℕ} {σ : ℕ → ℝ} {N₀ : Netlist n r nx}
  {p₀ : Params nx} {x : Fin n → ℝ} {I : Inputs NetCheck.Form} {L0 : ℕ}

theorem mosRs_okF (v : Node n r) :
    ∀ (ms : List (Mos n r)) (j : ℕ), PartsAllF fits D σ Lt N₀ p₀ x I L0 j ms →
      ROK (n := n) Lt σ (NetCheck.Dev.Fit.mosRs fits N₀ I L0 Lt v j ms)
        (fun i => -(ms.map (fun M => mosColF D p₀ (volt N₀ p₀ x) M (nodeE v) i.val)).sum)
  | [], j, _ => ROK.nil.congr (funext fun i => by simp)
  | M :: ms, j, ⟨hM, hrest⟩ => by
    have ih := mosRs_okF v ms (j + 1) hrest
    refine (ROK.append (mosR_ok v M hM) ih).congr (funext fun i => ?_)
    simp only [Pi.add_apply, List.map_cons, List.sum_cons, mosColF]
    ring

theorem nodeR_okF (hP : PartsAllF fits D σ Lt N₀ p₀ x I L0 0 N₀.mosList) (v : Node n r)
    (hv : v.idx = none) :
    ROK (n := n) Lt σ (NetCheck.Dev.Fit.nodeR fits N₀ I L0 Lt v)
      (fun i => -((N₀.mosList.map (fun M =>
          mosColF D p₀ (volt N₀ p₀ x) M (nodeE v) i.val)).sum +
        (N₀.elems.map (resCol v i.val)).sum)) := by
  refine (ROK.append (mosRs_okF v _ 0 hP)
    (ROK.flatMap _ _ N₀.elems fun e _ => elemR_ok (Lt := Lt) (σ := σ) v hv e)).congr
    (funext fun i => ?_)
  simp only [Pi.add_apply, list_sum_map_neg, neg_add]

end RHS

theorem mosColF_rails (D : DevFam) (N : Netlist n r nx) (p : Params nx)
    (V : Node n r → ℝ) (k : Fin nx) (M : Mos n r) (i : ℕ) :
    ∑ j : Fin r, (if N.railVal j = .ext k then (1 : ℝ) else 0) *
        mosColF D p V M (nodeE (.rail j)) i = mosColF D p V M (extW N k) i := by
  simp only [mosColF, ← extW_eq N k, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The right-hand side of external parameter `k`** under the family. -/
theorem extR_okF {fits : FitTable} {D : DevFam} {Lt : ℕ} {σ : ℕ → ℝ} {N₀ : Netlist n r nx}
    {p₀ : Params nx} {x : Fin n → ℝ} {I : Inputs NetCheck.Form} {L0 : ℕ}
    (hP : PartsAllF fits D σ Lt N₀ p₀ x I L0 0 N₀.mosList) (k : Fin nx) :
    ROK (n := n) Lt σ (NetCheck.Dev.Fit.extR fits N₀ I L0 Lt k.val)
      (fun i => -extDerF N₀ D p₀ x k i) := by
  have h1 := ROK.flatMap (Lt := Lt) (σ := σ) (n := n)
    (fun j => if (N₀.railVal j).isExt k.val = true then
      NetCheck.Dev.Fit.nodeR fits N₀ I L0 Lt (.rail j) else [])
    (fun j i => if (N₀.railVal j).isExt k.val = true then
      -((N₀.mosList.map (fun M =>
          mosColF D p₀ (volt N₀ p₀ x) M (nodeE (.rail j)) i.val)).sum +
        (N₀.elems.map (resCol (.rail j) i.val)).sum) else 0)
    (List.finRange r) (fun j _ => ROK.ite fun _ => nodeR_okF hP (.rail j) rfl)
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

/-! ## The DC leaf at every tube point: bands and differentiability -/

theorem checkLeaf_bands {fits : FitTable} {N : Netlist n r nx} {R : Ranges nx} {D : DevFam}
    (hfo : fitsOk fits = true) (hwin : ∀ M ∈ N.mosList, (win fits M.name).isSome = true)
    (hfit : FitsAllF R fits D)
    {B : NetCheck.Box} {L : LeafData} {Sp : Spec n}
    (h : NetCheck.Dev.Fit.checkLeaf fits N B L Sp = true) (p : Params nx) (hp : InBox B p)
    (hR : p.In R) (y : Fin n → ℝ) (hy : y ∈ tube (leafCert N B L).w) :
    ∀ M ∈ N.mosList, BandAt fits D p (volt N p (ctr N B L p + y)) M ∧
      DifferentiableAt ℝ (D M.name p.T) (mosU (volt N p (ctr N B L p + y)) M) := by
  simp only [NetCheck.Dev.Fit.checkLeaf, Bool.and_eq_true] at h
  obtain ⟨hst, hstg⟩ := h
  have hL := LeafOK.of_structureOk hst
  simp only [NetCheck.Dev.Fit.leafStagesOk, Bool.and_eq_true] at hstg
  obtain ⟨⟨⟨hg, -⟩, -⟩, -⟩ := hstg
  have hwM : ∀ M ∈ N.mosList, ∃ w, win fits M.name = some w := fun M hM =>
    Option.isSome_iff_exists.mp (hwin M hM)
  have hokM : ∀ M ∈ N.mosList, winOk (winD fits M.name) = true := fun M hM => by
    obtain ⟨w, hw⟩ := hwM M hM
    rw [winD_of_win hw]; exact winOk_of_mem hfo (win_mem hw)
  intro M hM
  simp only [NetCheck.Dev.Fit.guardsOk, List.all_eq_true, decide_eq_true_eq] at hg
  obtain ⟨a, b, c⟩ := guards_window (tubeVal_val hL hp hy)
    (tubeInputs_ok hL hp hy (tubeLt N)) hokM hg M hM
  obtain ⟨w, hw⟩ := hwM M hM
  have hwd := winD_of_win hw
  have hin : mosU (volt N p (ctr N B L p + y)) M ∈ (winD fits M.name).window :=
    ⟨a.le, b.le, c.le⟩
  exact band_of_window hwd (hwd ▸ hokM M hM) (hfit p hR M.name w (win_mem hw)) (hwd ▸ hin)

theorem leaf_soundF_tube {fits : FitTable} {N : Netlist n r nx} {R : Ranges nx} {Sp : Spec n}
    {D : DevFam} {B : Box (7 + nx)} {L : LeafCert n nx} (h : LeafSemF fits N R Sp D B L)
    (p : Params nx) (hp : B.Mem p.toVec) (hR : p.In R) :
    ∃ y ∈ tube L.w, IsDCSolutionF N D p (L.centre N.T0 p + y) ∧
      MeetsWindowsF N Sp fits p (L.centre N.T0 p + y) ∧
      ∀ v', IsDCSolutionF N D p v' →
        (∀ i, |v' i - (L.centre N.T0 p + y) i| ≤ ((Sp.rad i : ℚ) : ℝ)) →
        v' = L.centre N.T0 p + y := by
  obtain ⟨hw, hq, hη, -, hrad, Bm, ρ, hBq, hself, hall⟩ := h
  obtain ⟨hres, htube⟩ := hall p hp hR
  set c := L.centre N.T0 p
  have hJ : ∀ y ∈ tube L.w, HasFDerivAt (fun y => residualF N D p (c + y))
      (fderiv ℝ (residualF N D p) (c + y)) y := by
    intro y hy
    have h1 := (residualF_differentiableAt N D p (c + y) (htube y hy).1).hasFDerivAt
    have h2 := h1.comp y ((hasFDerivAt_id y).const_add c)
    simpa using h2
  obtain ⟨y, hy, hG, hin, huniq⟩ := leaf_core (fun y => residualF N D p (c + y)) L.C Bm L.w ρ
    hw L.q L.η hq hη _ hJ (fun y hy => (htube y hy).2.2) (by simpa using hres) hBq hself
  refine ⟨y, hy, (isDCSolutionF_iff _ _ _ _).mpr hG, (htube y hy).2.1, fun v' hv' hnear => ?_⟩
  have hy' : v' - c ∈ tube L.w := by
    refine mem_tube_of_near L.w y (v' - c) L.η hin fun i => ?_
    have := hnear i
    simp only [Pi.add_apply] at this
    simp only [Pi.sub_apply]
    calc |v' i - c i - y i| = |v' i - (c i + y i)| := by ring_nf
      _ ≤ ((Sp.rad i : ℚ) : ℝ) := this
      _ ≤ L.η * L.w i := hrad i
  have := huniq _ hy' (by simpa using (isDCSolutionF_iff _ _ _ _).mp hv')
  rw [← this]; simp

/-! ## The gain leaf -/

/-- **Fit gain leaf soundness**: at every tube point where the bands hold, the gain claim. -/
theorem checkGainLeaf_soundF {fits : FitTable} {N : Netlist n r nx} {D : DevFam}
    {G : GainSpec n} {B : NetCheck.Box} {L : LeafData} {gd : GainData} (hL : LeafOK N B L)
    (h : NetCheck.Dev.Fit.checkGainLeaf fits N G B L gd = true) (p : Params nx)
    (hp : InBox B p) (y : Fin n → ℝ) (hy : y ∈ tube (leafCert N B L).w)
    (hbd : ∀ M ∈ N.mosList, BandAt fits D p (volt N p (ctr N B L p + y)) M ∧
      DifferentiableAt ℝ (D M.name p.T) (mosU (volt N p (ctr N B L p + y)) M)) :
    MeetsGainF N G D p (ctr N B L p + y) := by
  simp only [NetCheck.Dev.Fit.checkGainLeaf, Bool.and_eq_true] at h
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
    have hM : NetCheck.Dev.Fit.gainM fits N G B L =
        (NetCheck.Dev.Fit.circuitForms fits N B L).jac := by
      simp only [NetCheck.Dev.Fit.gainM, hk]
    have hR : NetCheck.Dev.Fit.gainR fits N G B L = NetCheck.Dev.Fit.srcR fits N src B L := by
      simp only [NetCheck.Dev.Fit.gainR, hk]
    rw [hM, hR] at hrow
    simp only [gainBound, gainSg, gainOut, hk] at hmin'
    obtain ⟨hBq, hself⟩ := gainRows_sound (tubeLt N) gd _ _ hwl hrow
    obtain ⟨σ', hσ', -, hJ, hP⟩ := jacOf_encl_F hσ hI hLt hmos (fun M hM => (hbd M hM).1)
      (fun M hM => (hbd M hM).2)
    have hJ' : JOK (tubeLt N) σ' (NetCheck.Dev.Fit.circuitForms fits N B L).jac
        (jacF N D p x) := hJ
    have hRk : ROK (n := n) (tubeLt N) σ' (NetCheck.Dev.Fit.srcR fits N src B L)
        (fun i => -extDerF N D p x ⟨src, hsrc⟩ i) := extR_okF hP ⟨src, hsrc⟩
    obtain ⟨a, ha, hab⟩ := transferGainF_of_bounds N D p ⟨src, hsrc⟩ x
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
    have hM : NetCheck.Dev.Fit.gainM fits N G B L =
        NetCheck.Dev.Fit.brkJac fits N dev g.val B L := by
      simp only [NetCheck.Dev.Fit.gainM, hk, hb]
    have hR : NetCheck.Dev.Fit.gainR fits N G B L =
        NetCheck.Dev.Fit.brkR fits N dev g.val B L := by
      simp only [NetCheck.Dev.Fit.gainR, hk, hb]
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
        BandAt fits D (p.snocExt (x g)) (volt (N.breakAt dev) (p.snocExt (x g)) x) M' ∧
        DifferentiableAt ℝ (D M'.name (p.snocExt (x g)).T)
          (mosU (volt (N.breakAt dev) (p.snocExt (x g)) x) M') := by
      intro M' hM'
      obtain ⟨M, hM, hn, hu⟩ := mosU_breakAt hb p x M' hM'
      obtain ⟨b1, b2⟩ := hbd M hM
      unfold BandAt at b1 ⊢
      rw [hn, hu, Params.snocExt_T]
      exact ⟨b1, b2⟩
    obtain ⟨σ', hσ', -, hJ, hP⟩ := jacOf_encl_F hσ hI' hLt (mosOk_breakAt dev hmos)
      (fun M hM => (hbd' M hM).1) (fun M hM => (hbd' M hM).2)
    have hJ' : JOK (tubeLt N) σ' (NetCheck.Dev.Fit.brkJac fits N dev g.val B L)
        (jacF (N.breakAt dev) D (p.snocExt (x g)) x) := hJ
    have hRk : ROK (n := n) (tubeLt N) σ' (NetCheck.Dev.Fit.brkR fits N dev g.val B L)
        (fun i => -extDerF (N.breakAt dev) D (p.snocExt (x g)) x (Fin.last nx) i) :=
      extR_okF hP (Fin.last nx)
    obtain ⟨a, ha, hab⟩ := transferGainF_of_bounds (N.breakAt dev) D (p.snocExt (x g))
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
    refine ⟨-a, loopGainF_of_transfer N D p x dev hb ha, hm2.trans (Net.gainSign_le G ?_)⟩
    rw [show -a - -(GainCert.ofData (n := n) gd).xt g =
      -(a - (GainCert.ofData (n := n) gd).xt g) by ring, abs_neg]
    exact hab

/-! ## Leaf, cover, certificate -/

theorem checkGLeaf_soundF {fits : FitTable} {N : Netlist n r nx} {R : Ranges nx} {D : DevFam}
    (hfo : fitsOk fits = true) (hwin : ∀ M ∈ N.mosList, (win fits M.name).isSome = true)
    (hfit : FitsAllF R fits D) {B : NetCheck.Box} {L : LeafData} {Sp : Spec n}
    {G : GainSpec n} {gd : GainData}
    (h : NetCheck.Dev.Fit.checkGLeaf fits N B L Sp G gd = true) (p : Params nx)
    (hp : InBox B p) (hR : p.In R) :
    ∃ v, IsDCSolutionF N D p v ∧ MeetsWindowsF N Sp fits p v ∧
      (∀ v', IsDCSolutionF N D p v' → (∀ i, |v' i - v i| ≤ ((Sp.rad i : ℚ) : ℝ)) → v' = v) ∧
      MeetsGainF N G D p v := by
  simp only [NetCheck.Dev.Fit.checkGLeaf, Bool.and_eq_true] at h
  obtain ⟨hdc, hg⟩ := h
  have hL : LeafOK N B L := by
    simp only [NetCheck.Dev.Fit.checkLeaf, Bool.and_eq_true] at hdc
    exact LeafOK.of_structureOk hdc.1
  obtain ⟨y, hy, hsol, hwv, huniq⟩ :=
    leaf_soundF_tube (checkLeaf_soundF hfo hwin hfit hdc) p hp hR
  exact ⟨_, hsol, hwv, huniq, checkGainLeaf_soundF hL hg p hp y hy
    (checkLeaf_bands hfo hwin hfit hdc p hp hR y hy)⟩

theorem checkGTree_allLeavesF (fits : FitTable) (N : Netlist n r nx) (Sp : Spec n)
    (G : GainSpec n) :
    ∀ (k : ℕ) (t : GTree) (B : NetCheck.Box),
      NetCheck.Dev.Fit.checkGTree fits N Sp G k t B = true → B.length = 7 + nx →
      GTree.AllLeaves (fun IB d g => NetCheck.Dev.Fit.checkGLeaf fits N (boxOf IB) d Sp G g = true)
        t (ibox (7 + nx) B)
  | _, .leaf d g, B, h, hl => by
    simp only [GTree.AllLeaves, boxOf_ibox hl]
    simpa [NetCheck.Dev.Fit.checkGTree] using h
  | 0, .split _ _ _ _, _, h, _ => by simp [NetCheck.Dev.Fit.checkGTree] at h
  | k + 1, .split dim cut lo hi, B, h, hl => by
    simp only [NetCheck.Dev.Fit.checkGTree, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    refine ⟨hl ▸ hd, ?_, ?_⟩
    · rw [← ibox_lowerBox B dim cut hd]
      exact checkGTree_allLeavesF fits N Sp G k lo _ hlo (by rw [lowerBox_length, hl])
    · rw [← ibox_upperBox B dim cut hd]
      exact checkGTree_allLeavesF fits N Sp G k hi _ hhi (by rw [upperBox_length, hl])

/-- **The fit gain cover check is sound.** -/
theorem checkCoverGain_soundF (fits : FitTable) (N : Netlist n r nx) (R : Ranges nx)
    (Sp : Spec n) (G : GainSpec n) (t : GTree)
    (h : NetCheck.Dev.Fit.checkCoverGain fits N R Sp G t = true) :
    (∃ p : Params nx, p.In R) ∧ (∃ D, FitsAllF R fits D) ∧
      ∀ D : DevFam, FitsAllF R fits D → ∀ p : Params nx, p.In R →
        ∃ v, IsDCSolutionF N D p v ∧ MeetsWindowsF N Sp fits p v ∧
          (∀ v', IsDCSolutionF N D p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
          MeetsGainF N G D p v := by
  simp only [NetCheck.Dev.Fit.checkCoverGain, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hR⟩, hfo⟩, hwin⟩, -⟩, -⟩, ht⟩ := h
  refine ⟨exists_in_of_rangesOk hR, fitsAllF_of_fitsOk R hfo, fun D hfit p hp => ?_⟩
  obtain ⟨IB, d, g, hc, hmem⟩ := GTree.cover _ t (ibox (7 + nx) (rootBox R))
    (checkGTree_allLeavesF fits N Sp G _ t _ ht (rootBox_length hR)) p.toVec
    (rootBox_mem hR p hp)
  have hp' : InBox (boxOf IB) p := by
    unfold InBox; rw [ibox_boxOf]; exact hmem
  exact checkGLeaf_soundF hfo hwin hfit hc p hp' hp

/-- **The fit gain certificate check is sound**: the gain template of `LocalFit.lean`. -/
theorem checkGCertF_sound (fits : FitTable) (N : Netlist n r nx) (R : Ranges nx)
    (Sp : Spec n) (G : GainSpec n) (s : String)
    (h : NetCheck.Dev.Fit.checkGCert fits N R Sp G s = true) :
    (∃ p : Params nx, p.In R) ∧ (∃ D, FitsAllF R fits D) ∧
      ∀ D : DevFam, FitsAllF R fits D → ∀ p : Params nx, p.In R →
        ∃ v, IsDCSolutionF N D p v ∧ MeetsWindowsF N Sp fits p v ∧
          (∀ v', IsDCSolutionF N D p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
          MeetsGainF N G D p v := by
  unfold NetCheck.Dev.Fit.checkGCert at h
  split at h
  · exact checkCoverGain_soundF fits N R Sp G _ h
  · exact absurd h (by simp)

end NetSound.Fit
