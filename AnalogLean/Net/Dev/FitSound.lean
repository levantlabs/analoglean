import AnalogLean.Net.Dev.FitPass
import AnalogLean.Net.Dev.Leaf

/-!
# The fit check is sound (DC)

`checkCertF_sound`: a passing `NetCheck.Dev.Fit.checkCertF fits N R Sp s` proves the fitted DC
statement of `LocalFit.lean`'s template: the ranges are non-empty, the fit hypothesis is
satisfiable (`fitsAllF_poly`), and for every device family meeting it, at every parameter point
of the ranges, a DC solution under the family exists, meets the windows (nodes and device
biases) and is the only one within `Sp.rad` of it.

Proof: `Dev/Leaf.lean`'s with the family's residual. The window guards put every bias of the
tube strictly inside its card's window (`guards_window`), where `LocalFit` gives the bands
(`BandAt`) and differentiability (`DiffAtAll`); the residual and tube passes are `FitPass.lean`;
the matrix stages, windows, radius, contraction (`LeafCore`) and cover are the original lemmas.
-/

namespace NetSound.Fit

open NetCheck Net NetCheck.Dev.Fit Matrix

variable {n r nx : ℕ}

/-! ## The fit table -/

theorem distinct_spec : ∀ (l : List String) (s : String), distinct l = true →
    (l.filter (fun x => x == s)).length ≤ 1
  | [], _, _ => by simp
  | a :: l, s, h => by
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_any_beq] at h
    have ih := distinct_spec l s h.2
    by_cases has : a = s
    · subst has
      have : l.filter (fun x => x == a) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx hxa
        simp only [beq_iff_eq] at hxa
        subst hxa
        have := h.1
        simp only [List.any_eq_false, beq_iff_eq] at this
        exact this x hx rfl
      simp [this]
    · simp [has, ih]

theorem fitsOf_length {fits : FitTable} (h : fitsOk fits = true) (nm : String) :
    (fitsOf fits nm).length ≤ 1 := by
  simp only [fitsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hd, hall⟩ := h
  have h1 := distinct_spec _ nm hd
  rw [List.filter_map, List.length_map] at h1
  unfold fitsOf
  have key : ∀ l : FitTable, (∀ q ∈ l, q.2.length ≤ 1) →
      ((l.filter (fun q => q.1 == nm)).flatMap (·.2)).length ≤
        (l.filter (fun q => q.1 == nm)).length := by
    intro l hl
    induction l with
    | nil => simp
    | cons q l ih =>
      have hq := hl q (by simp)
      have ih' := ih (fun q' h' => hl q' (by simp [h']))
      by_cases hn : q.1 == nm
      · simp only [List.filter_cons, hn, ↓reduceIte, List.flatMap_cons, List.length_append,
          List.length_cons]
        omega
      · simp only [List.filter_cons, hn, Bool.false_eq_true, ↓reduceIte]
        exact ih'
  have := key fits (fun q hq => (hall q hq).1)
  have h1' : (fits.filter (fun q => q.1 == nm)).length ≤ 1 := h1
  omega

theorem winOk_of_mem {fits : FitTable} (h : fitsOk fits = true) {nm : String} {w : FitData}
    (hw : w ∈ fitsOf fits nm) : winOk w = true := by
  simp only [fitsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  simp only [fitsOf, List.mem_flatMap, List.mem_filter] at hw
  obtain ⟨q, ⟨hq, -⟩, hwq⟩ := hw
  exact (h.2 q hq).2 w hwq

theorem win_mem {fits : FitTable} {nm : String} {w : FitData} (h : win fits nm = some w) :
    w ∈ fitsOf fits nm := by
  unfold win at h
  split at h
  · rename_i heq; simp only [Option.some.injEq] at h; subst h; rw [heq]; simp
  · simp at h

theorem winD_of_win {fits : FitTable} {nm : String} {w : FitData} (h : win fits nm = some w) :
    winD fits nm = w := by simp [winD, h]

/-- Non-vacuity of the fit hypothesis from the table check. -/
theorem fitsAllF_of_fitsOk (R : Ranges nx) {fits : FitTable} (h : fitsOk fits = true) :
    ∃ D, FitsAllF R fits D :=
  ⟨polyFam fits, fitsAllF_poly R fits (fitsOf_length h) fun nm w hw => by
    obtain ⟨-, a, b, c, d⟩ := winOk_spec (winOk_of_mem h hw)
    exact ⟨a, b, c, d⟩⟩

/-! ## Guards put the biases inside the windows -/

theorem windowGuards_mem (fits : FitTable) (f : Mos n r → NetCheck.Form × NetCheck.Form × NetCheck.Form) :
    ∀ (ms : List (Mos n r)) (M : Mos n r), M ∈ ms →
      ∀ x ∈ Dev.Fit.guardLos (winD fits M.name) (f M), x ∈ Dev.Fit.windowGuards fits ms (ms.map f)
  | [], _, h => by simp at h
  | M' :: ms, M, h => by
    intro x hx
    simp only [List.map_cons, Dev.Fit.windowGuards, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl hx
    · exact Or.inr (windowGuards_mem fits f ms M h x hx)

theorem abs_lt_of_guards {A : NetCheck.Form} {σ : ℕ → ℝ} {a : ℝ} {h : ℚ} (hσ : Val σ)
    (hA : Form.Encl A σ a) (he : exactD h = true)
    (g1 : 0 < (A.addConst (fx h)).lo) (g2 : 0 < (A.neg.addConst (fx h)).lo) : |a| < h := by
  have l1 := Form.lo_le hσ (Form.addConst_encl (fx h) hA)
  have l2 := Form.lo_le hσ (Form.addConst_encl (fx h) (Form.neg_encl hA))
  rw [fx_cast he] at l1 l2
  have p1 : (0 : ℝ) < ofFx (A.addConst (fx h)).lo := by
    unfold ofFx; exact div_pos (by exact_mod_cast g1) (by norm_num)
  have p2 : (0 : ℝ) < ofFx (A.neg.addConst (fx h)).lo := by
    unfold ofFx; exact div_pos (by exact_mod_cast g2) (by norm_num)
  rw [abs_lt]; constructor <;> linarith

/-- Passing window guards on a tube pass: every MOS's bias is strictly inside its window. -/
theorem guards_window {fits : FitTable} {N₀ : Netlist n r nx} {p₀ : Params nx}
    {v : Fin n → ℝ} {I : Inputs NetCheck.Form} {σ : ℕ → ℝ} {L0 Lt : ℕ} (hσ : Val σ)
    (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N₀ p₀ v)
    (hok : ∀ M ∈ N₀.mosList, winOk (winD fits M.name) = true)
    (hg : ∀ x ∈ Dev.Fit.windowGuards fits N₀.mosList
      (N₀.mosList.map fun M => coords (tubeAr L0 Lt) N₀ I M (winD fits M.name)), 0 < x)
    (M : Mos n r) (hM : M ∈ N₀.mosList) :
    let w := winD fits M.name
    let u := mosU (volt N₀ p₀ v) M
    |u.1 - w.g0| < w.hg ∧ |u.2.1 - w.d0| < w.hd ∧ |u.2.2 - w.b0| < w.hb := by
  intro w u
  have hw := hok M hM
  obtain ⟨ha, hb, hc⟩ := coords_ok (tubeAr_ok hσ L0 Lt) hI M hw
  have hm := windowGuards_mem fits (fun M => coords (tubeAr L0 Lt) N₀ I M (winD fits M.name))
    N₀.mosList M hM
  have gx : ∀ x ∈ Dev.Fit.guardLos w (coords (tubeAr L0 Lt) N₀ I M w), 0 < x := fun x hx => hg x (hm x hx)
  have e := (winOk_spec hw).1
  simp only [Dev.Fit.guardLos, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at gx
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := gx
  exact ⟨abs_lt_of_guards hσ ha.1 (e _ (by simp [w, fitVals])) g1 g2,
    abs_lt_of_guards hσ hb.1 (e _ (by simp [w, fitVals])) g3 g4,
    abs_lt_of_guards hσ hc.1 (e _ (by simp [w, fitVals])) g5 g6⟩

/-- Inside a window that `LocalFit` covers: the bands hold and the function is differentiable. -/
theorem band_of_window {fits : FitTable} {D : DevFam} {p : Params nx} {V : Node n r → ℝ}
    {M : Mos n r} {w : FitData} (hwd : winD fits M.name = w) (hok : winOk w = true)
    (hfit : LocalFit (D M.name p.T) w) (hin : mosU V M ∈ w.window) :
    BandAt fits D p V M ∧ DifferentiableAt ℝ (D M.name p.T) (mosU V M) := by
  obtain ⟨⟨U, hU, hWU, hdiff⟩, hb⟩ := hfit
  obtain ⟨b1, b2, b3, b4⟩ := hb _ hin
  refine ⟨?_, (hdiff _ (hWU hin)).differentiableAt (hU.mem_nhds (hWU hin))⟩
  simp only [BandAt, hwd]
  exact ⟨hok, b1, b2, b3, b4⟩

/-! ## What a passing fit leaf means -/

/-- What a passing fit leaf means for a device family `D` (`LeafSemM` with `residualF`, the
window spec, and the hypothesis that the parameter point is in the ranges). -/
def LeafSemF (fits : FitTable) (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (D : DevFam)
    (B : Box (7 + nx)) (L : LeafCert n nx) : Prop :=
  (∀ i, 0 < L.w i) ∧ L.q < 1 ∧ 0 ≤ L.η ∧
  (∀ i, 0 ≤ ((Sp.rad i : ℚ) : ℝ)) ∧ (∀ i, ((Sp.rad i : ℚ) : ℝ) ≤ L.η * L.w i) ∧
  ∃ (Bm : Matrix (Fin n) (Fin n) ℝ) (ρ : Fin n → ℝ),
    (∀ i, (Bm *ᵥ L.w) i ≤ L.q * L.w i) ∧
    (∀ i, ρ i + (Bm *ᵥ L.w) i ≤ (1 - L.η) * L.w i) ∧
    ∀ p : Params nx, B.Mem p.toVec → p.In R →
      (∀ i, |(L.C *ᵥ residualF N D p (L.centre N.T0 p)) i| ≤ ρ i) ∧
      ∀ y ∈ tube L.w,
        DiffAtAll N D p (L.centre N.T0 p + y) ∧
        MeetsWindowsF N Sp fits p (L.centre N.T0 p + y) ∧
        ∀ i k, |(if i = k then 1 else 0) -
          (L.C *ᵥ fderiv ℝ (residualF N D p) (L.centre N.T0 p + y) (Pi.single k 1)) i| ≤ Bm i k

theorem isDCSolutionF_iff (N : Netlist n r nx) (D : DevFam) (p : Params nx) (v : Fin n → ℝ) :
    IsDCSolutionF N D p v ↔ residualF N D p v = 0 := by
  constructor
  · intro h; funext i; exact h i
  · intro h i; exact congrFun h i

theorem leaf_soundF {fits : FitTable} {N : Netlist n r nx} {R : Ranges nx} {Sp : Spec n}
    {D : DevFam} {B : Box (7 + nx)} {L : LeafCert n nx} (h : LeafSemF fits N R Sp D B L)
    (p : Params nx) (hp : B.Mem p.toVec) (hR : p.In R) :
    ∃ v, IsDCSolutionF N D p v ∧ MeetsWindowsF N Sp fits p v ∧
      ∀ v', IsDCSolutionF N D p v' → (∀ i, |v' i - v i| ≤ ((Sp.rad i : ℚ) : ℝ)) → v' = v := by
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
  refine ⟨c + y, (isDCSolutionF_iff _ _ _ _).mpr hG, (htube y hy).2.1, fun v' hv' hnear => ?_⟩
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

/-- The matrix `B = B2 / D²` of a fit leaf. -/
noncomputable def leafBmF (fits : FitTable) (N : Netlist n r nx) (B : NetCheck.Box)
    (L : LeafData) : Matrix (Fin n) (Fin n) ℝ := fun i k =>
  ((((boundBOf n (tubeLt N) L.C (Dev.Fit.circuitForms fits N B L).jac).getD i.val []).getD k.val 0 :
    ℤ) : ℝ) / 10 ^ 24

/-- The residual bound `ρ = ρ2 / D²` of a fit leaf. -/
noncomputable def leafRhoF (fits : FitTable) (N : Netlist n r nx) (B : NetCheck.Box)
    (L : LeafData) : Fin n → ℝ :=
  fun i => (((Dev.Fit.residualRho fits N B L).getD i.val 0 : ℤ) : ℝ) / 10 ^ 24

/-- **Fit leaf soundness.** -/
theorem checkLeaf_soundF {fits : FitTable} {N : Netlist n r nx} {R : Ranges nx} {D : DevFam}
    (hfo : fitsOk fits = true) (hwin : ∀ M ∈ N.mosList, (win fits M.name).isSome = true)
    (hfit : FitsAllF R fits D)
    {B : NetCheck.Box} {L : LeafData} {Sp : Spec n} (h : Dev.Fit.checkLeaf fits N B L Sp = true) :
    LeafSemF fits N R Sp D (ibox (7 + nx) B).toBox (leafCert N B L) := by
  simp only [Dev.Fit.checkLeaf, Bool.and_eq_true] at h
  obtain ⟨hst, hstg⟩ := h
  have hL := LeafOK.of_structureOk hst
  have hcs : claimShapeOk Sp = true := by
    simp only [structureOk, Bool.and_eq_true] at hst; exact hst.2
  simp only [Dev.Fit.leafStagesOk, Bool.and_eq_true] at hstg
  obtain ⟨⟨⟨hg, hc⟩, hsm⟩, hcl⟩ := hstg
  simp only [contractionOk, selfMapOk, claimOk, List.all_eq_true, List.mem_range,
    Bool.and_eq_true] at hc hsm hcl
  have hwpos : ∀ i, 0 < (leafCert N B L).w i := fun i =>
    div_pos (by exact_mod_cast hL.w_pos i i.isLt) (by norm_num)
  have hrow : ∀ i : Fin n, ((boundBOf n (tubeLt N) L.C (Dev.Fit.circuitForms fits N B L).jac).getD
      i.val []).length = n := fun i => boundBOf_row_length _ _ _ i.isLt
  have hmos : ∀ M ∈ N.mosList, mosOk M = true := fun M hM => hL.mosOk hM
  have hX : (Dev.Fit.circuitForms fits N B L).X = (tubeInputs N B L (tubeLt N)).X := rfl
  -- the window of each MOS
  have hwM : ∀ M ∈ N.mosList, ∃ w, win fits M.name = some w := fun M hM =>
    Option.isSome_iff_exists.mp (hwin M hM)
  have hokM : ∀ M ∈ N.mosList, winOk (winD fits M.name) = true := fun M hM => by
    obtain ⟨w, hw⟩ := hwM M hM
    rw [winD_of_win hw]; exact winOk_of_mem hfo (win_mem hw)
  refine ⟨hwpos, by show (9 / 10 : ℝ) < 1; norm_num, by show (0 : ℝ) ≤ 1 / 10; norm_num,
    claimShapeOk_rad hcs, fun i => ?_, leafBmF fits N B L, leafRhoF fits N B L, fun i => ?_,
    fun i => ?_, fun p hp hR => ?_⟩
  · rw [Spec.rad_eq]
    exact radiusAt_sound (hcl i i.isLt).2
  · simp only [Matrix.mulVec, dotProduct, leafBmF]
    exact contractionAt_sound (hrow i) hL.w_length (hc i i.isLt)
  · simp only [Matrix.mulVec, dotProduct, leafBmF, leafRhoF]
    exact selfMapAt_sound (hrow i) hL.w_length (hsm i i.isLt)
  · have hp' : InBox B p := hp
    -- at every tube point: windows, bands, differentiability
    have hin : ∀ y ∈ tube (leafCert N B L).w, ∀ M ∈ N.mosList,
        mosU (volt N p (ctr N B L p + y)) M ∈ (winD fits M.name).window := by
      intro y hy M hM
      simp only [Dev.Fit.guardsOk, List.all_eq_true, decide_eq_true_eq] at hg
      obtain ⟨a, b, c⟩ := guards_window (tubeVal_val hL hp' hy)
        (tubeInputs_ok hL hp' hy (tubeLt N)) hokM hg M hM
      exact ⟨a.le, b.le, c.le⟩
    have hbd : ∀ y ∈ tube (leafCert N B L).w, ∀ M ∈ N.mosList,
        BandAt fits D p (volt N p (ctr N B L p + y)) M ∧
          DifferentiableAt ℝ (D M.name p.T) (mosU (volt N p (ctr N B L p + y)) M) := by
      intro y hy M hM
      obtain ⟨w, hw⟩ := hwM M hM
      have hwd := winD_of_win hw
      exact band_of_window hwd (hwd ▸ hokM M hM) (hfit p hR M.name w (win_mem hw))
        (hwd ▸ hin y hy M hM)
    have h0 : (0 : Fin n → ℝ) ∈ tube (leafCert N B L).w := fun i => by
      simpa using (hwpos i).le
    refine ⟨fun i => ?_, fun y hy => ⟨fun M hM => (hbd y hy M hM).2, ⟨fun i => ?_, ?_⟩,
      fun i k => ?_⟩⟩
    · -- residual at the centre
      have hb0 := hbd 0 h0
      simp only [add_zero] at hb0
      obtain ⟨σ, hσ, -, ent, hmap, hent, hsum⟩ := resPass_encl_F (resVal_val hL hp')
        (resInputs_ok hL hp' (resK nx + N.mosList.length)) (by omega)
        (fun M hM => (hb0 M hM).1)
      have hmap' : ent.map (fun e => (e.1, e.2.1)) = Dev.Fit.residualForms fits N B L := hmap
      show |(Matrix.mulVec (leafCert N B L).C (residualF N D p (ctr N B L p))) i| ≤ _
      simp only [Matrix.mulVec, dotProduct, leafRhoF, Dev.Fit.residualRho, ← hmap', ← hsum]
      exact residualRhoOf_sound hσ L.C _ _ ent hent i
    · -- node windows
      have hXi := (tubeInputs_ok hL hp' hy (tubeLt N)).X i
      have hw := (hcl i i.isLt).1
      rw [hX, getD_eq_of_lt _ (tubeAr (tubeL0 n nx) (tubeLt N)).zero
        (by rw [tubeX_length hL]; exact i.isLt)] at hw
      have := windowAt_sound (tubeVal_val hL hp' hy) hXi.1 hw
      rw [Spec.lo_eq, Spec.hi_eq]
      exact this
    · -- device windows
      intro e he
      rcases e with ⟨name, model, pol, d, g, s, b, wl, l⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩
      all_goals try trivial
      set M : Mos n r := ⟨name, pol, d, g, s, b, wl, l⟩
      have hM : M ∈ N.mosList := List.mem_filterMap.mpr ⟨_, he, rfl⟩
      obtain ⟨w, hw⟩ := hwM M hM
      refine ⟨w, win_mem hw, ?_⟩
      have := hin y hy M hM
      rw [winD_of_win hw] at this
      exact this
    · -- the Jacobian bound
      obtain ⟨σ, hσ, -, ⟨ent, hmap, hent, hsum⟩, -⟩ := jacOf_encl_F
        (tubeVal_val hL hp' hy) (tubeInputs_ok hL hp' hy (tubeLt N)) (by simp [tubeLt]) hmos
        (fun M hM => (hbd y hy M hM).1) (fun M hM => (hbd y hy M hM).2)
      have hmap' : ent.map (fun e => (e.1, e.2.1, e.2.2.1)) = (Dev.Fit.circuitForms fits N B L).jac :=
        hmap
      show |(if i = k then (1 : ℝ) else 0) - (Matrix.mulVec (leafCert N B L).C _) i| ≤
        leafBmF fits N B L i k
      simp only [Matrix.mulVec, dotProduct, leafBmF, ← hmap']
      refine le_of_eq_of_le ?_
        (boundBOf_sound hσ L.C _ ent (fun e he => ⟨(hent e he).1, (hent e he).2.2⟩) i k)
      congr 2
      exact Finset.sum_congr rfl fun l _ => congrArg _ (hsum l k).symm

/-! ## Cover and certificate -/

theorem checkTree_allLeavesF (fits : FitTable) (N : Netlist n r nx) (Sp : Spec n) :
    ∀ (k : ℕ) (t : Tree) (B : NetCheck.Box), Dev.Fit.checkTree fits N Sp k t B = true →
      B.length = 7 + nx →
      Tree.AllLeaves (fun IB d => Dev.Fit.checkLeaf fits N (boxOf IB) d Sp = true) t (ibox (7 + nx) B)
  | _, .leaf d, B, h, hl => by
    simp only [Tree.AllLeaves, boxOf_ibox hl]
    simpa [Dev.Fit.checkTree] using h
  | 0, .split _ _ _ _, _, h, _ => by simp [Dev.Fit.checkTree] at h
  | k + 1, .split dim cut lo hi, B, h, hl => by
    simp only [Dev.Fit.checkTree, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    refine ⟨hl ▸ hd, ?_, ?_⟩
    · rw [← ibox_lowerBox B dim cut hd]
      exact checkTree_allLeavesF fits N Sp k lo _ hlo (by rw [lowerBox_length, hl])
    · rw [← ibox_upperBox B dim cut hd]
      exact checkTree_allLeavesF fits N Sp k hi _ hhi (by rw [upperBox_length, hl])

/-- **The fit cover check is sound.** -/
theorem checkCover_soundF (fits : FitTable) (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (t : Tree) (h : Dev.Fit.checkCover fits N R Sp t = true) :
    (∃ p : Params nx, p.In R) ∧ (∃ D, FitsAllF R fits D) ∧
      ∀ D : DevFam, FitsAllF R fits D → ∀ p : Params nx, p.In R →
        ∃ v, IsDCSolutionF N D p v ∧ MeetsWindowsF N Sp fits p v ∧
          ∀ v', IsDCSolutionF N D p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v := by
  simp only [Dev.Fit.checkCover, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hR⟩, hfo⟩, hwin⟩, -⟩, ht⟩ := h
  refine ⟨exists_in_of_rangesOk hR, fitsAllF_of_fitsOk R hfo, fun D hfit p hp => ?_⟩
  obtain ⟨IB, d, hL, hmem⟩ := Tree.cover _ t (ibox (7 + nx) (rootBox R))
    (checkTree_allLeavesF fits N Sp _ t _ ht (rootBox_length hR)) p.toVec (rootBox_mem hR p hp)
  have := checkLeaf_soundF hfo hwin hfit hL
  rw [ibox_boxOf] at this
  exact leaf_soundF this p hmem hp

/-- **The fit certificate check is sound**: the template of `LocalFit.lean`. -/
theorem checkCertF_sound (fits : FitTable) (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (s : String) (h : checkCertF fits N R Sp s = true) :
    (∃ p : Params nx, p.In R) ∧ (∃ D, FitsAllF R fits D) ∧
      ∀ D : DevFam, FitsAllF R fits D → ∀ p : Params nx, p.In R →
        ∃ v, IsDCSolutionF N D p v ∧ MeetsWindowsF N Sp fits p v ∧
          ∀ v', IsDCSolutionF N D p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v := by
  unfold checkCertF at h
  split at h
  · exact checkCover_soundF fits N R Sp _ h
  · exact absurd h (by simp)

end NetSound.Fit
