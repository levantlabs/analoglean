import AnalogLean.Net.Dev.FitPVTPass
import AnalogLean.Net.Dev.FitSound

/-!
# The coordinate-fit check is sound (DC)

`checkCertC_sound`: a passing `NetCheck.Dev.FitPVT.checkCertC fits N R Sp s` proves the PVT-box
DC statement: the ranges are non-empty, the hypothesis `FitsAllFP` is satisfiable
(`fitsAllFP_poly`), and for every `D : DevFamP` meeting it, at every parameter point of the
ranges, a DC solution under `D` exists, meets the windows on the moving window and is the only
one within `Sp.rad` of it.

Proof: at each point `p` the PVT-box semantics is the fitted kind's with the point family
`Dp N D p` (`FitPVTReduce.lean`); the window guards put every bias of the tube strictly inside
its card's window at `p`, where `FitsAllFP` gives the bands and differentiability; the passes
are `FitPVTPass.lean`; the matrix stages, windows, radius, contraction and cover are the
original lemmas (`FitSound.lean`, `Dev/Leaf.lean`).
-/

namespace NetSound.FitPVT

open NetCheck Net NetCheck.Dev.FitPVT NetSound.Fit Matrix
open NetCheck.Dev.Fit (exactD fx distinct)

variable {n r nx : ℕ}

/-! ## The table -/

theorem fitsOfC_length {fits : FitTableC nx} (h : fitsOkC fits = true) (nm : String) :
    (fitsOfC fits nm).length ≤ 1 := by
  simp only [fitsOkC, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hd, hall⟩ := h
  have h1 := distinct_spec _ nm hd
  rw [List.filter_map, List.length_map] at h1
  unfold fitsOfC
  have key : ∀ l : FitTableC nx, (∀ q ∈ l, q.2.length ≤ 1) →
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

theorem winOkC_of_mem {fits : FitTableC nx} (h : fitsOkC fits = true) {nm : String}
    {w : FitDataC nx} (hw : w ∈ fitsOfC fits nm) : winOkC w = true := by
  simp only [fitsOkC, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  simp only [fitsOfC, List.mem_flatMap, List.mem_filter] at hw
  obtain ⟨q, ⟨hq, -⟩, hwq⟩ := hw
  exact (h.2 q hq).2 w hwq

theorem winC_mem {fits : FitTableC nx} {nm : String} {w : FitDataC nx}
    (h : winC fits nm = some w) : w ∈ fitsOfC fits nm := by
  unfold winC at h
  split at h
  · rename_i heq; simp only [Option.some.injEq] at h; subst h; rw [heq]; simp
  · simp at h

theorem winDC_of_winC {fits : FitTableC nx} {nm : String} {w : FitDataC nx}
    (h : winC fits nm = some w) : winDC fits nm = w := by simp [winDC, h]

/-- The checker's `ownOk` gives the non-vacuity lemma's `OwnOk` and `PolCons`. -/
theorem ownOk_spec {N : Netlist n r nx} {fits : FitTableC nx} (h : ownOk N fits = true) :
    OwnOk N fits ∧ PolCons N := by
  simp only [ownOk, List.all_eq_true] at h
  refine ⟨fun e he => ?_, fun e he => ?_⟩ <;> have := h e he
  · cases e with
    | mos nm m pol d g s b wl l =>
        simp only [Bool.and_eq_true, List.all_eq_true] at this
        intro w hw c hc k hk
        have := this.2 w hw c hc
        rw [hk] at this
        simpa [List.contains_iff_mem] using this
    | res => trivial
    | isrc => trivial
    | cap => trivial
  · cases e with
    | mos nm m pol d g s b wl l =>
        simp only [Bool.and_eq_true, beq_iff_eq] at this
        exact this.1
    | res => trivial
    | isrc => trivial
    | cap => trivial

/-- Non-vacuity of the PVT-box hypothesis from the table check. -/
theorem fitsAllFP_of_ok (R : Ranges nx) {N : Netlist n r nx} {fits : FitTableC nx}
    (h : fitsOkC fits = true) (ho : ownOk N fits = true) : ∃ D, FitsAllFP R N fits D :=
  ⟨polyFamC N fits, fitsAllFP_poly R N fits (fitsOfC_length h) (fun nm w hw => by
    have s := winOkC_spec (winOkC_of_mem h hw)
    exact ⟨s.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.1,
      s.2.2.2.2.2.2.2.2.2.2.2⟩) (ownOk_spec ho).1 (ownOk_spec ho).2⟩

/-! ## Guards put the biases inside the moving windows -/

theorem windowGuardsC_mem (fits : FitTableC nx)
    (f : Mos n r → NetCheck.Form × NetCheck.Form × NetCheck.Form) :
    ∀ (ms : List (Mos n r)) (M : Mos n r), M ∈ ms →
      ∀ x ∈ Dev.FitPVT.guardLos (winDC fits M.name) (f M), x ∈ Dev.FitPVT.windowGuards fits ms (ms.map f)
  | [], _, h => by simp at h
  | M' :: ms, M, h => by
    intro x hx
    simp only [List.map_cons, Dev.FitPVT.windowGuards, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl hx
    · exact Or.inr (windowGuardsC_mem fits f ms M h x hx)

/-- Passing window guards on a tube pass: every MOS's bias is strictly inside its window at
the point. -/
theorem guards_windowC {fits : FitTableC nx} {N₀ : Netlist n r nx} {p₀ : Params nx}
    {v : Fin n → ℝ} {I : Inputs NetCheck.Form} {σ : ℕ → ℝ} {L0 Lt : ℕ} (hσ : Val σ)
    (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N₀ p₀ v)
    (hok : ∀ M ∈ N₀.mosList, winOkC (winDC fits M.name) = true)
    (hg : ∀ x ∈ Dev.FitPVT.windowGuards fits N₀.mosList
      (N₀.mosList.map fun M => coordsC (tubeAr L0 Lt) N₀ I M (winDC fits M.name)), 0 < x)
    (M : Mos n r) (hM : M ∈ N₀.mosList) :
    let W := (winDC fits M.name).atPt p₀
    let u := mosU (volt N₀ p₀ v) M
    |u.1 - W.g0| < W.hg ∧ |u.2.1 - W.d0| < W.hd ∧ |u.2.2 - W.b0| < W.hb := by
  intro W u
  have hw := winOkC_spec (hok M hM)
  obtain ⟨ha, hb, hc⟩ := coordsC_ok (tubeAr_ok hσ L0 Lt) hI M (winDC fits M.name) hw.1
  have hm := windowGuardsC_mem fits
    (fun M => coordsC (tubeAr L0 Lt) N₀ I M (winDC fits M.name)) N₀.mosList M hM
  have gx : ∀ x ∈ Dev.FitPVT.guardLos (winDC fits M.name)
      (coordsC (tubeAr L0 Lt) N₀ I M (winDC fits M.name)), 0 < x :=
    fun x hx => hg x (hm x hx)
  simp only [Dev.FitPVT.guardLos, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at gx
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := gx
  exact ⟨abs_lt_of_guards hσ ha.1 hw.2.1 g1 g2, abs_lt_of_guards hσ hb.1 hw.2.2.1 g3 g4,
    abs_lt_of_guards hσ hc.1 hw.2.2.2.1 g5 g6⟩

/-- Inside a window that `LocalFitR` covers: the bands hold and the function is
differentiable. -/
theorem band_of_windowC {fits : FitTableC nx} {F : DevFam} {p : Params nx}
    {V : Node n r → ℝ} {M : Mos n r} (hok : winOkC (winDC fits M.name) = true)
    (hfit : LocalFitR (F M.name p.T) ((winDC fits M.name).atPt p))
    (hin : mosU V M ∈ ((winDC fits M.name).atPt p).window) :
    BandAtC fits F p V M ∧ DifferentiableAt ℝ (F M.name p.T) (mosU V M) := by
  obtain ⟨⟨U, hU, hWU, hdiff⟩, hb⟩ := hfit
  obtain ⟨b1, b2, b3, b4⟩ := hb _ hin
  exact ⟨⟨hok, b1, b2, b3, b4⟩, (hdiff _ (hWU hin)).differentiableAt (hU.mem_nhds (hWU hin))⟩

/-! ## What a passing coordinate-fit leaf means -/

/-- What a passing coordinate-fit leaf means for a `DevFamP` `D`: `LeafSemF` with the point
family `Dp N D p` at each point and the moving-window spec. -/
def LeafSemC (fits : FitTableC nx) (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (D : DevFamP) (B : Box (7 + nx)) (L : LeafCert n nx) : Prop :=
  (∀ i, 0 < L.w i) ∧ L.q < 1 ∧ 0 ≤ L.η ∧
  (∀ i, 0 ≤ ((Sp.rad i : ℚ) : ℝ)) ∧ (∀ i, ((Sp.rad i : ℚ) : ℝ) ≤ L.η * L.w i) ∧
  ∃ (Bm : Matrix (Fin n) (Fin n) ℝ) (ρ : Fin n → ℝ),
    (∀ i, (Bm *ᵥ L.w) i ≤ L.q * L.w i) ∧
    (∀ i, ρ i + (Bm *ᵥ L.w) i ≤ (1 - L.η) * L.w i) ∧
    ∀ p : Params nx, B.Mem p.toVec → p.In R →
      (∀ i, |(L.C *ᵥ residualF N (Dp N D p) p (L.centre N.T0 p)) i| ≤ ρ i) ∧
      ∀ y ∈ tube L.w,
        DiffAtAll N (Dp N D p) p (L.centre N.T0 p + y) ∧
        MeetsWindowsFC N Sp fits p (L.centre N.T0 p + y) ∧
        ∀ i k, |(if i = k then 1 else 0) -
          (L.C *ᵥ fderiv ℝ (residualF N (Dp N D p) p) (L.centre N.T0 p + y)
            (Pi.single k 1)) i| ≤ Bm i k

theorem leaf_soundC {fits : FitTableC nx} {N : Netlist n r nx} {R : Ranges nx} {Sp : Spec n}
    {D : DevFamP} {B : Box (7 + nx)} {L : LeafCert n nx} (hP : PolCons N)
    (h : LeafSemC fits N R Sp D B L)
    (p : Params nx) (hp : B.Mem p.toVec) (hR : p.In R) :
    ∃ v, IsDCSolutionFP N D p v ∧ MeetsWindowsFC N Sp fits p v ∧
      ∀ v', IsDCSolutionFP N D p v' → (∀ i, |v' i - v i| ≤ ((Sp.rad i : ℚ) : ℝ)) → v' = v := by
  obtain ⟨hw, hq, hη, -, hrad, Bm, ρ, hBq, hself, hall⟩ := h
  obtain ⟨hres, htube⟩ := hall p hp hR
  set F := Dp N D p
  set c := L.centre N.T0 p
  have hJ : ∀ y ∈ tube L.w, HasFDerivAt (fun y => residualF N F p (c + y))
      (fderiv ℝ (residualF N F p) (c + y)) y := by
    intro y hy
    have h1 := (residualF_differentiableAt N F p (c + y) (htube y hy).1).hasFDerivAt
    have h2 := h1.comp y ((hasFDerivAt_id y).const_add c)
    simpa using h2
  obtain ⟨y, hy, hG, hin, huniq⟩ := leaf_core (fun y => residualF N F p (c + y)) L.C Bm L.w ρ
    hw L.q L.η hq hη _ hJ (fun y hy => (htube y hy).2.2) (by simpa using hres) hBq hself
  refine ⟨c + y, (isDCSolutionFP_iff_Dp N hP D p _).2 ((isDCSolutionF_iff _ _ _ _).mpr hG),
    (htube y hy).2.1, fun v' hv' hnear => ?_⟩
  have hv'' := (isDCSolutionF_iff _ _ _ _).mp ((isDCSolutionFP_iff_Dp N hP D p _).1 hv')
  have hy' : v' - c ∈ tube L.w := by
    refine mem_tube_of_near L.w y (v' - c) L.η hin fun i => ?_
    have := hnear i
    simp only [Pi.add_apply] at this
    simp only [Pi.sub_apply]
    calc |v' i - c i - y i| = |v' i - (c i + y i)| := by ring_nf
      _ ≤ ((Sp.rad i : ℚ) : ℝ) := this
      _ ≤ L.η * L.w i := hrad i
  have := huniq _ hy' (by simpa using hv'')
  rw [← this]; simp

/-- The matrix `B = B2 / D²` of a coordinate-fit leaf. -/
noncomputable def leafBmC (fits : FitTableC nx) (N : Netlist n r nx) (B : NetCheck.Box)
    (L : LeafData) : Matrix (Fin n) (Fin n) ℝ := fun i k =>
  ((((boundBOf n (tubeLt N) L.C (Dev.FitPVT.circuitForms fits N B L).jac).getD i.val []).getD k.val 0 :
    ℤ) : ℝ) / 10 ^ 24

/-- The residual bound `ρ = ρ2 / D²` of a coordinate-fit leaf. -/
noncomputable def leafRhoC (fits : FitTableC nx) (N : Netlist n r nx) (B : NetCheck.Box)
    (L : LeafData) : Fin n → ℝ :=
  fun i => (((Dev.FitPVT.residualRho fits N B L).getD i.val 0 : ℤ) : ℝ) / 10 ^ 24

/-- The point family meets each MOS's window at `p` (from `FitsAllFP` and `PolCons`). -/
theorem localFit_at {R : Ranges nx} {N : Netlist n r nx} {fits : FitTableC nx} {D : DevFamP}
    (hP : PolCons N) (hfit : FitsAllFP R N fits D) {p : Params nx} (hR : p.In R)
    {M : Mos n r} (hM : M ∈ N.mosList) {w : FitDataC nx} (hw : w ∈ fitsOfC fits M.name) :
    LocalFitR (Dp N D p M.name p.T) (w.atPt p) := by
  obtain ⟨e, he, hme⟩ := List.mem_filterMap.mp hM
  have h1 := hfit p hR e he
  have h2 := hP e he
  cases e with
  | mos nm m pol d g s b wl l =>
      simp only [mosOf, Option.some.injEq] at hme
      subst hme
      simp only at h1 h2
      show LocalFitR (D nm p.T (procVals N (polOf N nm) p)) _
      rw [h2]
      exact h1 w hw
  | res => simp [mosOf] at hme
  | isrc => simp [mosOf] at hme
  | cap => simp [mosOf] at hme

/-- **Coordinate-fit leaf soundness.** -/
theorem checkLeaf_soundC {fits : FitTableC nx} {N : Netlist n r nx} {R : Ranges nx}
    {D : DevFamP} (hfo : fitsOkC fits = true) (hP : PolCons N)
    (hwin : ∀ M ∈ N.mosList, (winC fits M.name).isSome = true)
    (hfit : FitsAllFP R N fits D)
    {B : NetCheck.Box} {L : LeafData} {Sp : Spec n} (h : Dev.FitPVT.checkLeaf fits N B L Sp = true) :
    LeafSemC fits N R Sp D (ibox (7 + nx) B).toBox (leafCert N B L) := by
  simp only [Dev.FitPVT.checkLeaf, Bool.and_eq_true] at h
  obtain ⟨hst, hstg⟩ := h
  have hL := LeafOK.of_structureOk hst
  have hcs : claimShapeOk Sp = true := by
    simp only [structureOk, Bool.and_eq_true] at hst; exact hst.2
  simp only [Dev.FitPVT.leafStagesOk, Bool.and_eq_true] at hstg
  obtain ⟨⟨⟨hg, hc⟩, hsm⟩, hcl⟩ := hstg
  simp only [contractionOk, selfMapOk, claimOk, List.all_eq_true, List.mem_range,
    Bool.and_eq_true] at hc hsm hcl
  have hwpos : ∀ i, 0 < (leafCert N B L).w i := fun i =>
    div_pos (by exact_mod_cast hL.w_pos i i.isLt) (by norm_num)
  have hrow : ∀ i : Fin n, ((boundBOf n (tubeLt N) L.C (Dev.FitPVT.circuitForms fits N B L).jac).getD
      i.val []).length = n := fun i => boundBOf_row_length _ _ _ i.isLt
  have hmos : ∀ M ∈ N.mosList, mosOk M = true := fun M hM => hL.mosOk hM
  have hX : (Dev.FitPVT.circuitForms fits N B L).X = (tubeInputs N B L (tubeLt N)).X := rfl
  have hwM : ∀ M ∈ N.mosList, ∃ w, winC fits M.name = some w := fun M hM =>
    Option.isSome_iff_exists.mp (hwin M hM)
  have hokM : ∀ M ∈ N.mosList, winOkC (winDC fits M.name) = true := fun M hM => by
    obtain ⟨w, hw⟩ := hwM M hM
    rw [winDC_of_winC hw]; exact winOkC_of_mem hfo (winC_mem hw)
  refine ⟨hwpos, by show (9 / 10 : ℝ) < 1; norm_num, by show (0 : ℝ) ≤ 1 / 10; norm_num,
    claimShapeOk_rad hcs, fun i => ?_, leafBmC fits N B L, leafRhoC fits N B L, fun i => ?_,
    fun i => ?_, fun p hp hR => ?_⟩
  · rw [Spec.rad_eq]
    exact radiusAt_sound (hcl i i.isLt).2
  · simp only [Matrix.mulVec, dotProduct, leafBmC]
    exact contractionAt_sound (hrow i) hL.w_length (hc i i.isLt)
  · simp only [Matrix.mulVec, dotProduct, leafBmC, leafRhoC]
    exact selfMapAt_sound (hrow i) hL.w_length (hsm i i.isLt)
  · have hp' : InBox B p := hp
    set F := Dp N D p
    have hin : ∀ y ∈ tube (leafCert N B L).w, ∀ M ∈ N.mosList,
        mosU (volt N p (ctr N B L p + y)) M ∈ ((winDC fits M.name).atPt p).window := by
      intro y hy M hM
      simp only [Dev.FitPVT.guardsOk, List.all_eq_true, decide_eq_true_eq] at hg
      obtain ⟨a, b, c⟩ := guards_windowC (tubeVal_val hL hp' hy)
        (tubeInputs_ok hL hp' hy (tubeLt N)) hokM hg M hM
      exact ⟨a.le, b.le, c.le⟩
    have hbd : ∀ y ∈ tube (leafCert N B L).w, ∀ M ∈ N.mosList,
        BandAtC fits F p (volt N p (ctr N B L p + y)) M ∧
          DifferentiableAt ℝ (F M.name p.T) (mosU (volt N p (ctr N B L p + y)) M) := by
      intro y hy M hM
      obtain ⟨w, hw⟩ := hwM M hM
      have hwd := winDC_of_winC hw
      exact band_of_windowC (hokM M hM)
        (hwd ▸ localFit_at hP hfit hR hM (winC_mem hw)) (hin y hy M hM)
    have h0 : (0 : Fin n → ℝ) ∈ tube (leafCert N B L).w := fun i => by
      simpa using (hwpos i).le
    refine ⟨fun i => ?_, fun y hy => ⟨fun M hM => (hbd y hy M hM).2, ⟨fun i => ?_, ?_⟩,
      fun i k => ?_⟩⟩
    · have hb0 := hbd 0 h0
      simp only [add_zero] at hb0
      obtain ⟨σ, hσ, -, ent, hmap, hent, hsum⟩ := resPass_encl_C (resVal_val hL hp')
        (resInputs_ok hL hp' (resK nx + N.mosList.length)) (by omega)
        (fun M hM => (hb0 M hM).1)
      have hmap' : ent.map (fun e => (e.1, e.2.1)) = Dev.FitPVT.residualForms fits N B L := hmap
      show |(Matrix.mulVec (leafCert N B L).C (residualF N F p (ctr N B L p))) i| ≤ _
      simp only [Matrix.mulVec, dotProduct, leafRhoC, Dev.FitPVT.residualRho, ← hmap', ← hsum]
      exact residualRhoOf_sound hσ L.C _ _ ent hent i
    · have hXi := (tubeInputs_ok hL hp' hy (tubeLt N)).X i
      have hw := (hcl i i.isLt).1
      rw [hX, getD_eq_of_lt _ (tubeAr (tubeL0 n nx) (tubeLt N)).zero
        (by rw [tubeX_length hL]; exact i.isLt)] at hw
      have := windowAt_sound (tubeVal_val hL hp' hy) hXi.1 hw
      rw [Spec.lo_eq, Spec.hi_eq]
      exact this
    · intro e he
      rcases e with ⟨name, model, pol, d, g, s, b, wl, l⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩
      all_goals try trivial
      set M : Mos n r := ⟨name, pol, d, g, s, b, wl, l⟩
      have hM : M ∈ N.mosList := List.mem_filterMap.mpr ⟨_, he, rfl⟩
      obtain ⟨w, hw⟩ := hwM M hM
      refine ⟨w, winC_mem hw, ?_⟩
      have := hin y hy M hM
      rw [winDC_of_winC hw] at this
      exact this
    · obtain ⟨σ, hσ, -, ⟨ent, hmap, hent, hsum⟩, -⟩ := jacOf_encl_C
        (tubeVal_val hL hp' hy) (tubeInputs_ok hL hp' hy (tubeLt N)) (by simp [tubeLt]) hmos
        (fun M hM => (hbd y hy M hM).1) (fun M hM => (hbd y hy M hM).2)
      have hmap' : ent.map (fun e => (e.1, e.2.1, e.2.2.1)) = (Dev.FitPVT.circuitForms fits N B L).jac :=
        hmap
      show |(if i = k then (1 : ℝ) else 0) - (Matrix.mulVec (leafCert N B L).C _) i| ≤
        leafBmC fits N B L i k
      simp only [Matrix.mulVec, dotProduct, leafBmC, ← hmap']
      refine le_of_eq_of_le ?_
        (boundBOf_sound hσ L.C _ ent (fun e he => ⟨(hent e he).1, (hent e he).2.2⟩) i k)
      congr 2
      exact Finset.sum_congr rfl fun l _ => congrArg _ (hsum l k).symm

/-! ## Cover and certificate -/

theorem checkTree_allLeavesC (fits : FitTableC nx) (N : Netlist n r nx) (Sp : Spec n) :
    ∀ (k : ℕ) (t : Tree) (B : NetCheck.Box), Dev.FitPVT.checkTree fits N Sp k t B = true →
      B.length = 7 + nx →
      Tree.AllLeaves (fun IB d => Dev.FitPVT.checkLeaf fits N (boxOf IB) d Sp = true) t (ibox (7 + nx) B)
  | _, .leaf d, B, h, hl => by
    simp only [Tree.AllLeaves, boxOf_ibox hl]
    simpa [Dev.FitPVT.checkTree] using h
  | 0, .split _ _ _ _, _, h, _ => by simp [Dev.FitPVT.checkTree] at h
  | k + 1, .split dim cut lo hi, B, h, hl => by
    simp only [Dev.FitPVT.checkTree, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    refine ⟨hl ▸ hd, ?_, ?_⟩
    · rw [← ibox_lowerBox B dim cut hd]
      exact checkTree_allLeavesC fits N Sp k lo _ hlo (by rw [lowerBox_length, hl])
    · rw [← ibox_upperBox B dim cut hd]
      exact checkTree_allLeavesC fits N Sp k hi _ hhi (by rw [upperBox_length, hl])

/-- **The coordinate-fit cover check is sound.** -/
theorem checkCover_soundC (fits : FitTableC nx) (N : Netlist n r nx) (R : Ranges nx)
    (Sp : Spec n) (t : Tree) (h : Dev.FitPVT.checkCover fits N R Sp t = true) :
    (∃ p : Params nx, p.In R) ∧ (∃ D, FitsAllFP R N fits D) ∧
      ∀ D : DevFamP, FitsAllFP R N fits D → ∀ p : Params nx, p.In R →
        ∃ v, IsDCSolutionFP N D p v ∧ MeetsWindowsFC N Sp fits p v ∧
          ∀ v', IsDCSolutionFP N D p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v := by
  simp only [Dev.FitPVT.checkCover, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hR⟩, hfo⟩, ho⟩, hwin⟩, -⟩, ht⟩ := h
  have hP := (ownOk_spec ho).2
  refine ⟨exists_in_of_rangesOk hR, fitsAllFP_of_ok R hfo ho, fun D hfit p hp => ?_⟩
  obtain ⟨IB, d, hL, hmem⟩ := Tree.cover _ t (ibox (7 + nx) (rootBox R))
    (checkTree_allLeavesC fits N Sp _ t _ ht (rootBox_length hR)) p.toVec (rootBox_mem hR p hp)
  have := checkLeaf_soundC hfo hP hwin hfit hL
  rw [ibox_boxOf] at this
  exact leaf_soundC hP this p hmem hp

/-- **The coordinate-fit certificate check is sound** (DC template of the PVT-box kind). -/
theorem checkCertC_sound (fits : FitTableC nx) (N : Netlist n r nx) (R : Ranges nx)
    (Sp : Spec n) (s : String) (h : Dev.FitPVT.checkCertC fits N R Sp s = true) :
    (∃ p : Params nx, p.In R) ∧ (∃ D, FitsAllFP R N fits D) ∧
      ∀ D : DevFamP, FitsAllFP R N fits D → ∀ p : Params nx, p.In R →
        ∃ v, IsDCSolutionFP N D p v ∧ MeetsWindowsFC N Sp fits p v ∧
          ∀ v', IsDCSolutionFP N D p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v := by
  unfold Dev.FitPVT.checkCertC at h
  split at h
  · exact checkCover_soundC fits N R Sp _ h
  · exact absurd h (by simp)

end NetSound.FitPVT
