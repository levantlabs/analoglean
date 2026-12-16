import AnalogLean.Net.Dev.Theorems
import AnalogLean.Net.Dev.Assembly
import AnalogLean.Net.Sound.Matrix
import AnalogLean.Net.Sound.GainRHS
import AnalogLean.Net.Dev.LeafX
import NetCheck.StatesV3

/-!
# States v3 (spec §14.15): soundness pieces over a device contract

1. **Uniqueness region.** `TubeSemM`: what a passing §6 tube check means without the spec
   (the region tags' guards on the whole tube, the residual bound at the centre, the Jacobian
   bound, contraction and self-map). `tube_unique_M`: at every parameter point of the box there is
   exactly one DC solution in the whole tube `c(p) + tube w` (not only within an isolation
   radius), and it lies in the inner tube; the centre `c(p)` is the leaf certificate's
   parameter-affine centre. `tubeSemM_of_leafSemM`: a passing DC leaf gives it; `tubeLeafOk_soundM`: so does a passing
   `tubeLeafOk` (§14.15.2 item 1, no spec stages).
2. **Box pass in the tube arithmetic.** `fPass_encl_genT`: the affine `F` pass (`tubeAr`,
   one aux symbol per MOS) on inputs enclosing `v` encloses the tagged residual (the affine
   analogue of `resPass_encl_genM`).
3. **Exclusion.** `rowRangeF_sound`: an accumulated affine row form's range contains its value;
   `rowF_sound`: if the range of `Σ_l u_l·F_l` excludes `0`, the row functions do not all vanish
   (any row `u`: `D·e_j` for tag `F j`, `C_i` for tag `K`).
4. `no_solution_of_row`: a passing row test on inputs enclosing `v` (guards holding at `v`) means
   `v` is not a DC solution. `fexclOk_sound` (§14.15.9 `fexcl_sound`): a passing `fexclOk` on box
   leaf data `Lb` excludes every point `c_B(p) + y`, `|y_i| ≤ rB_i`, for every `p` in the box.
-/

namespace NetSound

open NetCheck NetCheck.Dev Net Matrix

variable {n r nx : ℕ} {Md : DevModel} {Cd : NetCheck.Dev.DevCheck}

/-! ## 1. The tube as the uniqueness region -/

/-- A passing §6 tube check without the spec, under the contract. -/
def TubeSemM (Kt : Contract Md Cd) (N : Netlist n r nx) (B : Box (7 + nx))
    (L : LeafCert n nx) : Prop :=
  (∀ i, 0 < L.w i) ∧ L.q < 1 ∧ 0 ≤ L.η ∧
  ∃ (Bm : Matrix (Fin n) (Fin n) ℝ) (ρ : Fin n → ℝ),
    (∀ i, (Bm *ᵥ L.w) i ≤ L.q * L.w i) ∧
    (∀ i, ρ i + (Bm *ᵥ L.w) i ≤ (1 - L.η) * L.w i) ∧
    ∀ p : Params nx, B.Mem p.toVec →
      (∀ i, |(L.C *ᵥ residualM Md N p (L.centre N.T0 p)) i| ≤ ρ i) ∧
      ∀ y ∈ tube L.w,
        GuardsM Kt N p L.regs (L.centre N.T0 p + y) ∧
        ∀ i k, |(if i = k then 1 else 0) -
          (L.C *ᵥ fderiv ℝ (residualTagM Kt N p L.regs) (L.centre N.T0 p + y)
            (Pi.single k 1)) i| ≤ Bm i k

theorem tubeSemM_of_leafSemM {Kt : Contract Md Cd} {N : Netlist n r nx} {Sp : Spec n}
    {B : Box (7 + nx)} {L : LeafCert n nx} (h : LeafSemM Kt N Sp B L) : TubeSemM Kt N B L := by
  obtain ⟨hw, hq, hη, -, -, Bm, ρ, hBq, hself, hall⟩ := h
  exact ⟨hw, hq, hη, Bm, ρ, hBq, hself, fun p hp =>
    ⟨(hall p hp).1, fun y hy => ⟨((hall p hp).2 y hy).1, ((hall p hp).2 y hy).2.2⟩⟩⟩

/-- **Exactly one DC solution in the whole tube** around the parameter-affine centre, at every
parameter point of the box; it lies in the inner tube `(1 − η)·w`. -/
theorem tube_unique_M (Kt : Contract Md Cd) (N : Netlist n r nx) (B : Box (7 + nx))
    (L : LeafCert n nx) (h : TubeSemM Kt N B L) (p : Params nx) (hp : B.Mem p.toVec) :
    ∃ y ∈ tube L.w, IsDCSolutionM Md N p (L.centre N.T0 p + y) ∧
      (∀ i, |y i| ≤ (1 - L.η) * L.w i) ∧
      ∀ y' ∈ tube L.w, IsDCSolutionM Md N p (L.centre N.T0 p + y') → y' = y := by
  obtain ⟨hw, hq, hη, Bm, ρ, hBq, hself, hall⟩ := h
  obtain ⟨hres, htube⟩ := hall p hp
  set c := L.centre N.T0 p
  have hJ : ∀ y ∈ tube L.w, HasFDerivAt (fun y => residualM Md N p (c + y))
      (fderiv ℝ (residualTagM Kt N p L.regs) (c + y)) y := by
    intro y hy
    have h1 := residualM_hasFDerivAt Kt N p L.regs (c + y) (htube y hy).1
    have h2 := h1.comp y ((hasFDerivAt_id y).const_add c)
    simpa using h2
  obtain ⟨y, hy, hG, hin, huniq⟩ := leaf_core (fun y => residualM Md N p (c + y)) L.C Bm L.w ρ
    hw L.q L.η hq hη _ hJ (fun y hy => (htube y hy).2) (by simpa using hres) hBq hself
  exact ⟨y, hy, (isDCSolutionM_iff _ _ _ _).mpr hG, hin,
    fun y' hy' hs => huniq y' hy' ((isDCSolutionM_iff _ _ _ _).mp hs)⟩

/-- The same in absolute voltages: every DC solution `v` with `v − c(p)` in the tube is the one. -/
theorem tube_unique_abs_M (Kt : Contract Md Cd) (N : Netlist n r nx) (B : Box (7 + nx))
    (L : LeafCert n nx) (h : TubeSemM Kt N B L) (p : Params nx) (hp : B.Mem p.toVec) :
    ∃ v, IsDCSolutionM Md N p v ∧ v - L.centre N.T0 p ∈ tube L.w ∧
      ∀ v', IsDCSolutionM Md N p v' → v' - L.centre N.T0 p ∈ tube L.w → v' = v := by
  obtain ⟨y, hy, hs, -, hu⟩ := tube_unique_M Kt N B L h p hp
  refine ⟨L.centre N.T0 p + y, hs, by simpa using hy, fun v' hv' ht => ?_⟩
  have := hu (v' - L.centre N.T0 p) ht (by simpa using hv')
  rw [← this]; simp

/-! ## 2. Exclusion by a row of `C·F` -/

/-- **§14.15.2 item 1 is sound**: a passing `tubeLeafOk` gives `TubeSemM` for the leaf's
certificate (`checkLeaf_soundM` without the spec, claim and radius stages). -/
theorem tubeLeafOk_soundM (Kt : Contract Md Cd) {N : Netlist n r nx} {B : NetCheck.Box}
    {L : LeafData} (h : Dev.tubeLeafOk Cd N B L = true) :
    TubeSemM Kt N (ibox (7 + nx) B).toBox (leafCert N B L) := by
  simp only [Dev.tubeLeafOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hsh, hwp⟩, -⟩, hth⟩, hnet⟩, ⟨hg, hc⟩, hsm⟩ := h
  have hL : LeafOK N B L := ⟨hsh, hwp, hth, hnet⟩
  simp only [contractionOk, selfMapOk, List.all_eq_true, List.mem_range] at hc hsm
  have hwpos : ∀ i, 0 < (leafCert N B L).w i := fun i =>
    div_pos (by exact_mod_cast hL.w_pos i i.isLt) (by norm_num)
  have hrow : ∀ i : Fin n, ((boundBOf n (tubeLt N) L.C (Dev.circuitForms Cd N B L).jac).getD
      i.val []).length = n := fun i => boundBOf_row_length _ _ _ i.isLt
  have hmos : ∀ M ∈ N.mosList, mosOk M = true := fun M hM => hL.mosOk hM
  refine ⟨hwpos, by show (9 / 10 : ℝ) < 1; norm_num, by show (0 : ℝ) ≤ 1 / 10; norm_num,
    leafBmD Cd N B L, leafRhoD Cd N B L, fun i => ?_, fun i => ?_, fun p hp => ?_⟩
  · -- contraction
    simp only [Matrix.mulVec, dotProduct, leafBmD]
    exact contractionAt_sound (hrow i) hL.w_length (hc i i.isLt)
  · -- self-map
    simp only [Matrix.mulVec, dotProduct, leafBmD, leafRhoD]
    exact selfMapAt_sound (hrow i) hL.w_length (hsm i i.isLt)
  · have hp' : InBox B p := hp
    have hG : ∀ y ∈ tube (leafCert N B L).w, GuardsM Kt N p L.regions (ctr N B L p + y) := by
      intro y hy
      simp only [Dev.guardsOk, List.all_eq_true, decide_eq_true_eq] at hg
      exact guards_of_inputsM Kt (tubeVal_val hL hp' hy)
        (tubeInputs_ok hL hp' hy (tubeLt N)) hmos hL.regions_length hg
    have h0 : (0 : Fin n → ℝ) ∈ tube (leafCert N B L).w := fun i => by
      simpa using (hwpos i).le
    refine ⟨fun i => ?_, fun y hy => ⟨hG y hy, fun i k => ?_⟩⟩
    · -- residual at the centre
      have hG0 := hG 0 h0
      rw [add_zero] at hG0
      have hres : residualM Md N p (ctr N B L p) =
          residualTagM Kt N p L.regions (ctr N B L p) :=
        (residualM_eventuallyEq Kt N p L.regions _ hG0).eq_of_nhds
      obtain ⟨σ, hσ, -, ent, hmap, hent, hsum⟩ := resPass_encl_genM Kt (resVal_val hL hp')
        (resInputs_ok hL hp' (resK nx + N.mosList.length)) (by omega) hmos L.regions
      have hmap' : ent.map (fun e => (e.1, e.2.1)) = Dev.residualForms Cd N B L := hmap
      show |(Matrix.mulVec (leafCert N B L).C (residualM Md N p (ctr N B L p))) i| ≤ _
      rw [hres]
      simp only [Matrix.mulVec, dotProduct, leafRhoD, Dev.residualRho, ← hmap', ← hsum]
      exact residualRhoOf_sound hσ L.C _ _ ent hent i
    · -- the Jacobian bound
      obtain ⟨σ, hσ, -, ⟨ent, hmap, hent, hsum⟩, -⟩ := jacOf_encl_genM Kt
        (tubeVal_val hL hp' hy) (tubeInputs_ok hL hp' hy (tubeLt N)) (by simp [tubeLt]) hmos
        L.regions
      have hmap' : ent.map (fun e => (e.1, e.2.1, e.2.2.1)) = (Dev.circuitForms Cd N B L).jac :=
        hmap
      show |(if i = k then (1 : ℝ) else 0) - (Matrix.mulVec (leafCert N B L).C _) i| ≤
        leafBmD Cd N B L i k
      simp only [Matrix.mulVec, dotProduct, leafBmD, ← hmap']
      refine le_of_eq_of_le ?_
        (boundBOf_sound hσ L.C _ ent (fun e he => ⟨(hent e he).1, (hent e he).2.2⟩) i k)
      congr 2
      exact Finset.sum_congr rfl fun l _ => congrArg _ (hsum l k).symm

/-! ## 2. The box pass in the tube arithmetic (§14.15.3)

`FOKT`: the affine analogue of `FOK` (entries are `Form`s of length `Lt`). The `F` pass
(`Dev.mosFs` and `elemF`) at `tubeAr L0 Lt` on inputs enclosing `v` (`TubeG σ L0`), one aux
symbol `L0 + j` per MOS, encloses the tagged residual (`fPass_encl_genT`). -/

/-- `F` entries (affine) enclose the row function `f`. -/
def FOKT (Lt : ℕ) (σ : ℕ → ℝ) (F : List (ℕ × NetCheck.Form)) (f : Fin n → ℝ) : Prop :=
  ∃ ent : List (ℕ × NetCheck.Form × ℝ), ent.map (fun e => (e.1, e.2.1)) = F ∧
    (∀ e ∈ ent, e.1 < n ∧ Form.Encl e.2.1 σ e.2.2 ∧ Form.WF Lt e.2.1) ∧
    ∀ i : Fin n, (ent.map (fun e => if e.1 = i.val then e.2.2 else 0)).sum = f i

section FOKT

variable {Lt : ℕ} {σ : ℕ → ℝ}

theorem FOKT.nil : FOKT (n := n) Lt σ [] 0 :=
  ⟨[], rfl, by simp, fun i => by simp⟩

theorem FOKT.append {F1 F2 : List (ℕ × NetCheck.Form)} {f1 f2 : Fin n → ℝ}
    (h1 : FOKT Lt σ F1 f1) (h2 : FOKT Lt σ F2 f2) : FOKT Lt σ (F1 ++ F2) (f1 + f2) := by
  obtain ⟨e1, m1, p1, s1⟩ := h1
  obtain ⟨e2, m2, p2, s2⟩ := h2
  refine ⟨e1 ++ e2, by simp [m1, m2], fun e he => ?_, fun i => ?_⟩
  · rcases List.mem_append.mp he with h | h
    · exact p1 e h
    · exact p2 e h
  · simp [s1 i, s2 i]

theorem FOKT.congr {F : List (ℕ × NetCheck.Form)} {f g : Fin n → ℝ}
    (h : FOKT Lt σ F f) (e : f = g) : FOKT Lt σ F g := e ▸ h

theorem FOKT.opt {o : Option ℕ} (ho : ∀ i, o = some i → i < n) {A : NetCheck.Form} {x : ℝ}
    (hA : Form.Encl A σ x) (hw : Form.WF Lt A) :
    FOKT (n := n) Lt σ (optEnt o A) (fun i => (if o = some i.val then 1 else 0) * x) := by
  unfold optEnt
  cases o with
  | none => exact ⟨[], rfl, by simp, fun i => by simp⟩
  | some i0 =>
    refine ⟨[(i0, A, x)], rfl, by simp [hA, hw, ho i0 rfl], fun i => ?_⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Option.some.injEq]
    split_ifs <;> simp_all [eq_comm]

theorem pairF_okT {L0 : ℕ} {a b : Node n r} {A : NetCheck.Form} {x : ℝ}
    (hA : Form.Encl A σ x) (hw : Form.WF Lt A) :
    FOKT (n := n) Lt σ (pairF (tubeAr L0 Lt) a b A)
      (fun i => (ind a i.val - ind b i.val) * x) := by
  rw [pairF_eq]
  refine (FOKT.append (FOKT.opt (fun i h => idx_lt h) hA hw)
    (FOKT.opt (fun i h => idx_lt h) (Form.neg_encl hA) (Form.neg_wf hw))).congr ?_
  funext i; simp only [Pi.add_apply, ind]; ring

end FOKT

section GenericT

variable (Kt : Contract Md Cd)
  {N₀ : Netlist n r nx} {p₀ : Params nx} {v : Fin n → ℝ} {I : Inputs NetCheck.Form}
  {σ : ℕ → ℝ} {L0 Lt : ℕ}

/-- One MOS's `F` entries in the tube arithmetic. -/
theorem mosF_ok_genT (hσ : Val σ) (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N₀ p₀ v)
    (hLt : L0 ≤ Lt) {M : Mos n r} (hM : mosOk M = true) (tag : Region) (j : ℕ) :
    ∃ t : ℝ, |t| ≤ 1 ∧ ∀ σ' : ℕ → ℝ, (∀ s < L0, σ' s = σ s) → σ' (L0 + j) = t →
      FOKT Lt σ' (Dev.mosF Cd (tubeAr L0 Lt) N₀ I L0 j M
          (Cd.dv (tubeAr L0 Lt) (devIn Cd (tubeAr L0 Lt) N₀ I M)) tag)
        (mosOutM Kt N₀ p₀ (volt N₀ p₀ v) M tag) := by
  by_cases htag : tag = .cutoff
  · subst htag
    refine ⟨0, by simp, fun σ' _ _ => ?_⟩
    exact FOKT.nil.congr (funext fun i => (mosOutM_cutoff Kt N₀ p₀ _ M i).symm)
  have hcur := ((Kt.forms_ok (tubeAr_ok hσ L0 Lt)
    (devInOK_of_inputsOK Kt (tubeAr_ok hσ L0 Lt) hI hM)).2.2 tag htag).1
  obtain ⟨t, ht, hf⟩ := Form.lift_some_encl Lt (L0 + j) (by rw [hcur.2]; omega) hcur.1
  refine ⟨t, ht, fun σ' hag hj => ?_⟩
  have h1 := hf σ' (fun i hi => hag i (hcur.2 ▸ hi)) hj
  have hw := Form.lift_wf (Lt := Lt) (some (L0 + j)) hcur.2 hLt
  rw [mosF_eqD _ _ _ _ _ _ _ htag]
  have hs : ∀ pol : Pol, ∀ {A : NetCheck.Form} {x : ℝ}, Form.Encl A σ' x →
      Form.WF Lt A → Form.Encl (sIof (tubeAr L0 Lt) pol A) σ' (sgn pol * x) ∧
        Form.WF Lt (sIof (tubeAr L0 Lt) pol A) := by
    intro pol A x hA hwA
    cases pol
    · exact ⟨by simpa [sgn, sIof] using hA, hwA⟩
    · exact ⟨by simpa [sgn, sIof, tubeAr] using Form.neg_encl hA, Form.neg_wf hwA⟩
  obtain ⟨hs1, hs2⟩ := hs M.pol h1 hw
  exact (pairF_okT hs1 hs2).congr rfl

/-- The MOS part of `F` in the tube arithmetic: aux symbol `L0 + j` for device `j`. -/
theorem mosFs_ok_genT (hσ : Val σ) (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N₀ p₀ v)
    (hLt : L0 ≤ Lt) :
    ∀ (ms : List (Mos n r)), (∀ M ∈ ms, mosOk M = true) → ∀ (ts : List Region) (j : ℕ),
      ∃ τ : ℕ → ℝ, (∀ s, |τ s| ≤ 1) ∧ ∀ σ' : ℕ → ℝ, (∀ s < L0, σ' s = σ s) →
        (∀ s, L0 + j ≤ s → σ' s = τ s) →
        FOKT Lt σ' (Dev.mosFs Cd (tubeAr L0 Lt) N₀ I L0 j ms
            (ms.map fun M => Cd.dv (tubeAr L0 Lt) (devIn Cd (tubeAr L0 Lt) N₀ I M)) ts)
          (fun i => ((ms.zip ts).map
            (fun Mt => mosOutM Kt N₀ p₀ (volt N₀ p₀ v) Mt.1 Mt.2 i)).sum)
  | [], _, ts, j => ⟨fun _ => 0, by simp, fun σ' _ _ =>
      FOKT.nil.congr (funext fun i => by simp)⟩
  | M :: ms, hms, [], j => ⟨fun _ => 0, by simp, fun σ' _ _ =>
      FOKT.nil.congr (funext fun i => by simp)⟩
  | M :: ms, hms, t :: ts, j => by
    obtain ⟨t0, ht0, h0⟩ := mosF_ok_genT Kt hσ hI hLt (hms M (by simp)) t j
    obtain ⟨τ, hτ, hrest⟩ := mosFs_ok_genT hσ hI hLt ms (fun M' h => hms M' (by simp [h])) ts
      (j + 1)
    refine ⟨fun s => if s = L0 + j then t0 else τ s, fun s => by
      dsimp only; split_ifs <;> simp_all,
      fun σ' hag hτ' => ?_⟩
    have e0 : σ' (L0 + j) = t0 := by rw [hτ' _ le_rfl]; simp
    have e1 : ∀ s, L0 + (j + 1) ≤ s → σ' s = τ s := fun s hs => by
      rw [hτ' s (by omega)]; simp [show s ≠ L0 + j by omega]
    refine (FOKT.append (h0 σ' hag e0) (hrest σ' hag e1)).congr (funext fun i => ?_)
    simp [List.map_cons]

/-- The linear elements' `F` entries in the tube arithmetic. -/
theorem elemFs_ok_genT (hσ : Val σ) (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N₀ p₀ v)
    (hLt : L0 ≤ Lt) :
    ∀ es : List (Elem n r nx),
      FOKT Lt σ (es.flatMap (elemF (tubeAr L0 Lt) N₀ I))
        (fun i => (es.map (linOut N₀ p₀ (volt N₀ p₀ v) i)).sum)
  | [] => FOKT.nil.congr (funext fun i => by simp)
  | e :: es => by
    have hok := tubeAr_ok hσ L0 Lt
    have hx := nodeForm_ok hok hI
    have h1 : FOKT Lt σ (elemF (tubeAr L0 Lt) N₀ I e)
        (fun i => linOut N₀ p₀ (volt N₀ p₀ v) i e) := by
      cases e with
      | mos => exact FOKT.nil.congr (funext fun i => by simp [linOut])
      | cap => exact FOKT.nil.congr (funext fun i => by simp [linOut, elemOutTag])
      | res name a b g =>
        have h := hok.scale g.num (show (0 : ℤ) < (g.den : ℤ) by exact_mod_cast g.den_pos)
          (hok.sub (hx a) (hx b))
        refine (pairF_okT (Form.lift_none_encl Lt h.1) (Form.lift_wf none h.2 hLt)).congr
          (funext fun i => ?_)
        simp only [linOut, elemOutTag, ite_free, ind]
        rw [Rat.cast_def g]
        push_cast
        split_ifs <;> ring
      | isrc name a b val =>
        have h : TubeG σ L0 (srcForm (tubeAr L0 Lt) I.P val) (srcVal p₀ val) := by
          cases val with
          | const c => exact hok.constQ c
          | ext k =>
            refine G_congr (hI.P (7 + k.val)) ?_
            simp only [pvec, show 7 + k.val < 7 + nx by omega, ↓reduceDIte, srcVal]
            show p₀.toVec (Fin.natAdd 7 k) = _
            simp [Params.toVec]
        refine (pairF_okT (Form.lift_none_encl Lt h.1) (Form.lift_wf none h.2 hLt)).congr
          (funext fun i => ?_)
        simp only [linOut, elemOutTag, ite_free, ind]
        split_ifs <;> ring
    exact (FOKT.append h1 (elemFs_ok_genT hσ hI hLt es)).congr
      (funext fun i => by simp [List.map_cons])

/-- **The `F` pass in the tube arithmetic**, on any netlist and inputs: a valuation extending
`σ` (below `L0`) by one aux symbol per MOS under which the affine `F` entries enclose, row by
row, the tagged residual. -/
theorem fPass_encl_genT (hσ : Val σ) (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N₀ p₀ v)
    (hLt : L0 ≤ Lt) (hmos : ∀ M ∈ N₀.mosList, mosOk M = true) (regs : List Region) :
    ∃ σ' : ℕ → ℝ, Val σ' ∧ (∀ s < L0, σ' s = σ s) ∧
      FOKT Lt σ' (Dev.mosFs Cd (tubeAr L0 Lt) N₀ I L0 0 N₀.mosList
          (Dev.devForms Cd (tubeAr L0 Lt) N₀ I) regs ++
          N₀.elems.flatMap (elemF (tubeAr L0 Lt) N₀ I))
        (residualTagM Kt N₀ p₀ regs v) := by
  obtain ⟨τ, hτ, hm⟩ := mosFs_ok_genT Kt hσ hI hLt N₀.mosList hmos regs 0
  set σ' : ℕ → ℝ := fun s => if s < L0 then σ s else τ s
  have hval : Val σ' := fun s => by
    simp only [σ']; split_ifs
    · exact hσ s
    · exact hτ s
  have hag : ∀ s < L0, σ' s = σ s := fun s hs => by simp [σ', hs]
  refine ⟨σ', hval, hag, ?_⟩
  have h1 := hm σ' hag (fun s hs => by simp [σ', show ¬ s < L0 by omega])
  have h2 := elemFs_ok_genT hval (hI.tubeCongr hag) hLt N₀.elems
  exact (FOKT.append h1 h2).congr (funext fun i => (residualTagM_split Kt N₀ p₀ _ _ i).symm)

end GenericT

/-! ## 3. Exclusion by a row (§14.15.3 step 4) -/

section Excl

variable {σ : ℕ → ℝ}

/-- The range `[rowLoF, rowHiF] / D²` of an accumulated affine row form contains the value `S`
it encloses at scale `D²`. -/
theorem rowRangeF_sound (hσ : Val σ) (acc : NetCheck.Form) {S : ℝ}
    (h : |10 ^ 24 * S - ((acc.c : ℝ) + lin acc.a σ)| ≤ (acc.r : ℝ)) :
    (rowLoF acc : ℝ) / 10 ^ 24 ≤ S ∧ S ≤ (rowHiF acc : ℝ) / 10 ^ 24 := by
  have hl := abs_le.mp (abs_lin_le hσ acc.a)
  have h' := abs_le.mp h
  constructor
  · rw [div_le_iff₀ (by norm_num)]
    simp only [rowLoF]
    push_cast
    linarith [hl.1, h'.2]
  · rw [le_div_iff₀ (by norm_num)]
    simp only [rowHiF]
    push_cast
    linarith [hl.2, h'.1]

/-- A row whose range excludes `0` has a non-zero value. -/
theorem rowExclF_ne (hσ : Val σ) (acc : NetCheck.Form) {S : ℝ}
    (h : |10 ^ 24 * S - ((acc.c : ℝ) + lin acc.a σ)| ≤ (acc.r : ℝ))
    (hx : rowExclF acc = true) : S ≠ 0 := by
  obtain ⟨hlo, hhi⟩ := rowRangeF_sound hσ acc h
  simp only [rowExclF, Bool.or_eq_true, decide_eq_true_eq] at hx
  rcases hx with hx | hx
  · have : (0 : ℝ) < (rowLoF acc : ℝ) / 10 ^ 24 := div_pos (by exact_mod_cast hx) (by norm_num)
    intro h0; rw [h0] at hlo; linarith
  · have : (rowHiF acc : ℝ) / 10 ^ 24 < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hx)
      (by norm_num)
    intro h0; rw [h0] at hhi; linarith

/-- **Exclusion by a row** `u` (tags `F j`: `u = D·e_j`; `K`: `u = C_i`): entries enclosing their
values (rows nodes); if the range of `Σ_l u_l·F_l` excludes `0` then the row functions do not all
vanish on the rows where `u` is not `0`. No condition on `u`. -/
theorem rowF_sound (hσ : Val σ) (u : List ℤ) (Lt : ℕ) (ent : List (ℕ × NetCheck.Form × ℝ))
    (h : ∀ e ∈ ent, e.1 < n ∧ Form.Encl e.2.1 σ e.2.2 ∧ Form.WF Lt e.2.1)
    (hx : rowExclF (rowSumF u (NetCheck.Form.const 0 Lt) (ent.map fun e => (e.1, e.2.1))) = true) :
    ¬ ∀ l : Fin n, ofFx (u.getD l.val 0) ≠ 0 →
      (ent.map fun e => if e.1 = l.val then e.2.2 else 0).sum = 0 := by
  intro hF
  have henc := (rowSumF_encl (σ := σ) u Lt ent (fun e he => (h e he).2)).2
  have hne := rowExclF_ne hσ _ henc hx
  apply hne
  have hs := sum_fin_entries (n := n) (fun e : ℕ × NetCheck.Form × ℝ => e.1) (fun e => e.2.2)
    (fun l => ofFx (u.getD l 0)) ent (fun e he => (h e he).1)
  rw [← hs]
  refine Finset.sum_eq_zero fun l _ => ?_
  show ofFx (u.getD l.val 0) * _ = 0
  by_cases h0 : ofFx (u.getD l.val 0) = 0
  · rw [h0, zero_mul]
  · rw [hF l h0, mul_zero]

theorem ofFx_ne_zero {k : ℤ} (h : ofFx k ≠ 0) : k ≠ 0 := by
  rintro rfl; exact h (by simp [ofFx_def])

end Excl

/-! ## 4. Union tags (§14.15.3): the model fact and its consequence -/

/-- The region of a bias from its real `(d, vds)`: cutoff if `d ≤ 0`, triode if `0 < d` and
`vds < d`, sat otherwise. -/
noncomputable def actualTag (dv : ℝ × ℝ) : Region :=
  if dv.1 ≤ 0 then .cutoff else if dv.2 < dv.1 then .triode else .sat

/-- **Union tags over a contract.** Where `vds > 0` (the contract's real `(d, vds)`), the model's
drain current is the region current of the bias's region (`actualTag`), pointwise. A model fact,
proven per model (`unionOK_level1t`); a checker run with `allowU = false` refuses union tags and
needs no such fact. -/
def UnionOK (Kt : Contract Md Cd) : Prop :=
  ∀ (P : Md.P) (pol : Pol) (T vd vg vs vb : ℝ),
    0 < (Kt.rv P T (orientedBias pol vd vg vs vb)).2 →
    mosDrainCurM Md P pol T vd vg vs vb =
      sgn pol * Kt.br P T (orientedBias pol vd vg vs vb)
        (actualTag (Kt.rv P T (orientedBias pol vd vg vs vb)))

/-- What a union tag's guards say about the real `(d, vds)`. -/
def UCond : UTag → ℝ × ℝ → Prop
  | .one _, _ => True
  | .u3, dv => 0 < dv.1 ∧ 0 < dv.2
  | .u4, dv => 0 < dv.2 ∧ 0 < dv.2 - dv.1
  | .u5, dv => 0 < dv.2
  | .rowLocal, _ => True

theorem UCond.vds_pos {u : UTag} (hu : u.isUnion = true) {dv : ℝ × ℝ} (h : UCond u dv) :
    0 < dv.2 := by
  cases u with
  | one => simp [UTag.isUnion] at hu
  | u3 => exact h.2
  | u4 => exact h.1
  | u5 => exact h
  | rowLocal => simp [UTag.isUnion] at hu

theorem actualTag_mem {u : UTag} (hu : u.isUnion = true) {dv : ℝ × ℝ} (h : UCond u dv) :
    actualTag dv ∈ u.regions := by
  unfold actualTag
  cases u with
  | one => simp [UTag.isUnion] at hu
  | u3 =>
    obtain ⟨h1, -⟩ := h
    simp only [show ¬ dv.1 ≤ 0 from not_le.mpr h1, ↓reduceIte]
    split_ifs <;> simp [UTag.regions]
  | u4 =>
    obtain ⟨-, h2⟩ := h
    split_ifs with h3 h4
    · simp [UTag.regions]
    · exfalso; linarith
    · simp [UTag.regions]
  | u5 => split_ifs <;> simp [UTag.regions]
  | rowLocal => simp [UTag.isUnion] at hu

theorem ofFx_pos {k : ℤ} (h : 0 < k) : 0 < ofFx k := by
  rw [ofFx_def]; exact div_pos (by exact_mod_cast h) (by norm_num)

/-- A union tag's guards on forms enclosing `(d, vds)` give `UCond`. -/
theorem uCond_of_guards {σ : ℕ → ℝ} (hσ : Val σ) {L0 : ℕ} {dv : NetCheck.Form × NetCheck.Form}
    {x : ℝ × ℝ} (hd : TubeG σ L0 dv.1 x.1) (hv : TubeG σ L0 dv.2 x.2) (u : UTag)
    (hg : ∀ z ∈ Dev.uGuards Cd u dv, 0 < z) : UCond u x := by
  have hdl := Form.lo_le hσ hd.1
  have hvl := Form.lo_le hσ hv.1
  have hsl := Form.lo_le hσ (Form.sub_encl (hv.2.trans hd.2.symm) hv.1 hd.1)
  cases u with
  | one => trivial
  | u3 =>
    exact ⟨(ofFx_pos (hg _ (by simp [Dev.uGuards]))).trans_le hdl,
      (ofFx_pos (hg _ (by simp [Dev.uGuards]))).trans_le hvl⟩
  | u4 =>
    exact ⟨(ofFx_pos (hg _ (by simp [Dev.uGuards]))).trans_le hvl,
      (ofFx_pos (hg _ (by simp [Dev.uGuards]))).trans_le hsl⟩
  | u5 => exact (ofFx_pos (hg _ (by simp [Dev.uGuards]))).trans_le hvl
  | rowLocal => trivial

theorem xGuards_memD (f : Mos n r → NetCheck.Form × NetCheck.Form) :
    ∀ (ms : List (Mos n r)) (ts : List UTag) (M : Mos n r) (t : UTag), (M, t) ∈ ms.zip ts →
      ∀ x ∈ Dev.uGuards Cd t (f M), x ∈ Dev.xGuards Cd ts (ms.map f)
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | M' :: ms, t' :: ts, M, t, h => by
    intro x hx
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    simp only [List.map_cons, Dev.xGuards, List.mem_append]
    rcases h with ⟨rfl, rfl⟩ | h
    · exact Or.inl hx
    · exact Or.inr (xGuards_memD f ms ts M t h x hx)

theorem zip_map_self {α β γ : Type} (f : α × β → γ) :
    ∀ (l : List α) (xs : List β), l.zip ((l.zip xs).map f) = (l.zip xs).map fun q => (q.1, f q)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: l, x :: xs => by simp [zip_map_self f l xs]

theorem map_mem_combos {α : Type} (pick : α × UTag → Region) :
    ∀ (l : List α) (xs : List UTag), xs.length = l.length →
      (∀ q ∈ l.zip xs, pick q ∈ q.2.regions) → (l.zip xs).map pick ∈ combos xs
  | [], [], _, _ => by simp [combos]
  | a :: l, x :: xs, hl, h => by
    simp only [List.zip_cons_cons, List.map_cons, combos, List.mem_flatMap, List.mem_map]
    exact ⟨pick (a, x), h (a, x) (by simp), _,
      map_mem_combos pick l xs (by simpa using hl) (fun q hq => h q (by simp [hq])), rfl⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem sum_zip_congr {α β : Type} (f : α → ℝ) (g : α → β → ℝ) :
    ∀ (l : List α) (ts : List β), ts.length = l.length → (∀ et ∈ l.zip ts, f et.1 = g et.1 et.2) →
      (l.map f).sum = ((l.zip ts).map fun et => g et.1 et.2).sum
  | [], _, _, _ => by simp
  | _ :: _, [], hl, _ => by simp at hl
  | a :: l, t :: ts, hl, h => by
    simp only [List.map_cons, List.sum_cons, List.zip_cons_cons]
    rw [h (a, t) (by simp), sum_zip_congr f g l ts (by simpa using hl)
      (fun et het => h et (by simp [het]))]

theorem freeRowOk_mem (u : List ℤ) :
    ∀ (ms : List (Mos n r)) (ts : List UTag) (M : Mos n r), (M, UTag.rowLocal) ∈ ms.zip ts →
      Dev.freeRowOk u ms ts = true → Dev.nodeZero u M.d = true ∧ Dev.nodeZero u M.s = true
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | M' :: ms, t :: ts, M, h, hf => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp only [Dev.freeRowOk, Bool.and_eq_true] at hf
      exact ⟨hf.1.1, hf.1.2⟩
    · have hr : Dev.freeRowOk u ms ts = true := by
        cases t <;> simp_all [Dev.freeRowOk]
      exact freeRowOk_mem u ms ts M h hr

theorem ne_free_of_nodeZero {u : List ℤ} {x : Node n r} (h : Dev.nodeZero u x = true) {i : Fin n}
    (hu : u.getD i.val 0 ≠ 0) : x ≠ .free i := by
  rintro rfl
  simp [Dev.nodeZero] at h
  exact hu h

/-- **The residual is a tagged residual of some combination.** On inputs enclosing `v`, if every
MOS's exclusion tag has its guards on the device forms (union tags only under `UnionOK`), then for
the combination `regs` that gives each union device its actual region, `regs ∈ combos xt` and the
true residual at `v` equals the tagged residual at every row where `u` is not `0` (tag `7`
devices, cutoff in the combination, touch no such row by `freeRowOk`). -/
theorem residual_eq_combo (Kt : Contract Md Cd) {L0 Lt : ℕ} {σ : ℕ → ℝ}
    {I : Inputs NetCheck.Form} {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ}
    (hσ : Val σ) (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N p v)
    (hmos : ∀ M ∈ N.mosList, mosOk M = true) {xt : List UTag} (hlen : xt.length = N.mosList.length)
    (hU : xt.any UTag.isUnion = true → UnionOK Kt)
    (hg : ∀ x ∈ Dev.xGuards Cd xt (Dev.devForms Cd (tubeAr L0 Lt) N I), 0 < x)
    {u : List ℤ} (hfr : Dev.freeRowOk u N.mosList xt = true) :
    ∃ regs ∈ combos xt, ∀ i : Fin n, u.getD i.val 0 ≠ 0 →
      residualM Md N p v i = residualTagM Kt N p regs v i := by
  have hok := tubeAr_ok hσ L0 Lt
  -- the real (d, vds) of each MOS
  let rvM : Mos n r → ℝ × ℝ := fun M =>
    Kt.rv (devP Md N p M.pol M.wl M.l) p.T (mosBias M (volt N p v))
  let pick : Mos n r × UTag → Region := fun q =>
    match q.2 with
    | .one r => r
    | .rowLocal => .cutoff
    | _ => actualTag (rvM q.1)
  have hcond : ∀ q ∈ N.mosList.zip xt, UCond q.2 (rvM q.1) := by
    intro q hq
    have hM : q.1 ∈ N.mosList := (List.of_mem_zip hq).1
    obtain ⟨hd, hv, -⟩ := Kt.forms_ok hok (devInOK_of_inputsOK Kt hok hI (hmos q.1 hM))
    exact uCond_of_guards hσ hd hv q.2 fun x hx =>
      hg x (xGuards_memD _ N.mosList xt q.1 q.2 hq x hx)
  have hpick : ∀ q ∈ N.mosList.zip xt, pick q ∈ q.2.regions := by
    intro q hq
    rcases q with ⟨M, u⟩
    cases u with
    | one r => simp [pick, UTag.regions]
    | u3 => exact actualTag_mem rfl (hcond _ hq)
    | u4 => exact actualTag_mem rfl (hcond _ hq)
    | u5 => exact actualTag_mem rfl (hcond _ hq)
    | rowLocal => simp [pick, UTag.regions]
  set regs := (N.mosList.zip xt).map pick with hregs
  have hrl : regs.length = N.mosList.length := by simp [regs, hlen]
  refine ⟨regs, map_mem_combos pick _ _ hlen hpick, ?_⟩
  intro i hui
  refine sum_zip_congr (fun e => elemOutM Md N p (volt N p v) i e)
    (fun e t => elemOutTagM Kt N p (volt N p v) i t e) N.elems _
    (length_expandTags N.elems regs) fun et het => ?_
  rcases het' : et.1 with ⟨name, model, pol, d, g, s, b, wl, l⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩
  · set M : Mos n r := ⟨name, pol, d, g, s, b, wl, l⟩
    have hMt := mem_zip_expandTags N.elems regs hrl et het M (by rw [het']; rfl)
    rw [hregs, show List.filterMap mosOf N.elems = N.mosList from rfl, zip_map_self] at hMt
    obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hMt
    simp only [Prod.mk.injEq] at hqe
    obtain ⟨hq1, hq2⟩ := hqe
    rcases q with ⟨M', u⟩
    simp only at hq1 hq2
    subst hq1
    have hM : M ∈ N.mosList := (List.of_mem_zip hq).1
    obtain ⟨hd, hv, -⟩ := Kt.forms_ok hok (devInOK_of_inputsOK Kt hok hI (hmos M hM))
    have hgu : ∀ x ∈ Dev.uGuards Cd u (Cd.dv (tubeAr L0 Lt) (devIn Cd (tubeAr L0 Lt) N I M)),
        0 < x := fun x hx => hg x (xGuards_memD _ N.mosList xt M u hq x hx)
    rw [← hq2]
    cases u with
    | one r =>
      have hgr := Kt.guards_ok hσ hd hv hgu
      have := (elem_out_eventuallyEqM Kt N p r (.mos name model pol d g s b wl l) v hgr).self_of_nhds
      exact congrFun this i
    | u3 | u4 | u5 =>
      have hU' := hU (List.any_eq_true.2 ⟨_, (List.of_mem_zip hq).2, rfl⟩)
      have hc := hcond _ hq
      have hvds := UCond.vds_pos rfl hc
      have hI' := hU' (devP Md N p pol wl l) pol p.T (volt N p v d) (volt N p v g)
        (volt N p v s) (volt N p v b) hvds
      simp only [elemOutM, elemOutTagM, pick, rvM, mosBias]
      rw [hI']
    | rowLocal =>
      obtain ⟨hzd, hzs⟩ := freeRowOk_mem u N.mosList xt M hq hfr
      have hd' : d ≠ .free i := ne_free_of_nodeZero hzd hui
      have hs' : s ≠ .free i := ne_free_of_nodeZero hzs hui
      simp only [elemOutM, elemOutTagM, hd', hs', ↓reduceIte, sub_self]
  all_goals rfl

/-! ## 5. No DC solution in a box -/

/-- The affine `F` entries of the box pass. -/
def boxFT (N : Netlist n r nx) (I : Inputs NetCheck.Form) (L0 Lt : ℕ) (regs : List Region) :
    List (ℕ × NetCheck.Form) :=
  Dev.mosFs Cd (tubeAr L0 Lt) N I L0 0 N.mosList (Dev.devForms Cd (tubeAr L0 Lt) N I) regs ++
    N.elems.flatMap (elemF (tubeAr L0 Lt) N I)

/-- **No DC solution at `v`** when the true residual at `v` is the tagged residual for `regs` and
the box pass with tags `regs` on inputs enclosing `v` passes the row test for a row `u`. -/
theorem no_solution_of_row (Kt : Contract Md Cd) {L0 Lt : ℕ} {σ : ℕ → ℝ}
    {I : Inputs NetCheck.Form} {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ}
    (hσ : Val σ) (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N p v) (hLt : L0 ≤ Lt)
    (hmos : ∀ M ∈ N.mosList, mosOk M = true) (regs : List Region)
    (u : List ℤ)
    (hres : ∀ i : Fin n, u.getD i.val 0 ≠ 0 → residualM Md N p v i = residualTagM Kt N p regs v i)
    (hx : rowExclF (rowSumF u (NetCheck.Form.const 0 Lt) (boxFT (Cd := Cd) N I L0 Lt regs)) = true) :
    ¬ IsDCSolutionM Md N p v := by
  obtain ⟨σ', hσ', -, ent, hmap, hent, hsum⟩ := fPass_encl_genT Kt hσ hI hLt hmos regs
  rw [boxFT, ← hmap] at hx
  have hne := rowF_sound hσ' u Lt ent hent hx
  intro hs
  apply hne
  intro l hl
  rw [hsum l, ← hres l (ofFx_ne_zero hl)]
  exact congrFun ((isDCSolutionM_iff _ _ _ _).mp hs) l

/-- **§14.15.3 is sound** (`fexcl_sound`): a passing `fexclOk` on box leaf data `Lb` (centre
`Lb.c0`, slope `Lb.S`, radii `Lb.w`) with exclusion tags `xt` excludes every point `c_B(p) + y`,
`|y_i| ≤ rB_i`, at every parameter point of the leaf box. Union tags need `UnionOK` when allowed. -/
theorem fexclOk_sound (Kt : Contract Md Cd) {allowU : Bool} (hU : allowU = true → UnionOK Kt)
    {N : Netlist n r nx} {B : NetCheck.Box} {Lb : LeafData} {xt : List UTag} {u : List ℤ}
    (hfx : Dev.fexclOk Cd allowU N B Lb xt u = true)
    {p : Params nx} (hp : InBox B p) {y : Fin n → ℝ} (hy : y ∈ tube (leafCert N B Lb).w) :
    ¬ IsDCSolutionM Md N p ((leafCert N B Lb).centre ((N.T0 : ℚ) : ℝ) p + y) := by
  simp only [Dev.fexclOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true'] at hfx
  obtain ⟨⟨⟨⟨⟨⟨⟨hal, hlen⟩, hfr⟩, hsh⟩, hwp⟩, hth⟩, hnet⟩, hg, hx⟩ := hfx
  have hU' : xt.any UTag.isUnion = true → UnionOK Kt := fun ha => by
    rcases hal with h | h
    · exact hU h
    · rw [ha] at h; exact absurd h (by simp)
  have hL : LeafOK N B Lb := ⟨hsh, hwp, hth, hnet⟩
  have hmos : ∀ M ∈ N.mosList, mosOk M = true := fun M hM => hL.mosOk hM
  have hσ := tubeVal_val hL hp hy
  have hI := tubeInputs_ok hL hp hy (tubeL0 n nx + N.mosList.length)
  obtain ⟨regs, hrc, hres⟩ := residual_eq_combo Kt hσ hI hmos hlen hU' hg hfr
  exact no_solution_of_row Kt hσ hI (by omega) hmos regs u hres (hx regs hrc)

end NetSound
