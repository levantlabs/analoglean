import AnalogLean.Net.Dev.ForcedSem
import AnalogLean.Net.Dev.GainNet
import AnalogLean.Net.ForcedLeaf

/-!
# Output-forced solve over a device contract: the swapped residual and the leaf contract

`ForcedLeaf.lean` with the contract's region currents. The solved source `k` is no ranged `λ0`
(`ExtFree`: no ranged `λ0` and no model parameter the model reads; the forced checker requires
it), so moving it changes no model record.
-/

namespace NetSound

open NetCheck Net Matrix Filter Topology NetCheck.Dev

variable {n r nx : ℕ} {Md : DevModel} {Cd : DevCheck}

section Swap

variable (Kt : Contract Md Cd)

/-- The swapped Jacobian under the contract. -/
noncomputable def jacSwM {r' nx' : ℕ} (N : Netlist n r' nx') (P : Params nx')
    (regs : List Region) (x : Fin n → ℝ) (k : Fin nx') (o : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k' => if k' = o then extDerM Kt N P regs x k i else jacMM Kt N P regs x i k'

theorem elem_out_family_eventuallyEqM {Z : Type} [TopologicalSpace Z] (N : Netlist n r nx)
    (p : Params nx) (k : Fin nx) (hk : ExtFree Md N k.val) (f : Z → ℝ)
    (X : Z → Fin n → ℝ) (hf : Continuous f) (hX : Continuous X) (reg : Region)
    (e : Elem n r nx) (z0 : Z)
    (hg : elemGuardM Kt N (p.setExt k (f z0)) (volt N (p.setExt k (f z0)) (X z0)) reg e) :
    (fun z => fun i => elemOutM Md N (p.setExt k (f z)) (volt N (p.setExt k (f z)) (X z)) i e)
      =ᶠ[𝓝 z0] fun z => fun i =>
        elemOutTagM Kt N (p.setExt k (f z)) (volt N (p.setExt k (f z)) (X z)) i reg e := by
  have hc := volt_family_continuous N p k f X hf hX
  cases e with
  | mos name model pol d g s b wl l =>
    have hI := Kt.cur_eventuallyEq (devP Md N p pol wl l) pol reg p.T
      (fun z => volt N (p.setExt k (f z)) (X z) d) (fun z => volt N (p.setExt k (f z)) (X z) g)
      (fun z => volt N (p.setExt k (f z)) (X z) s) (fun z => volt N (p.setExt k (f z)) (X z) b)
      (hc d) (hc g) (hc s) (hc b) z0
      (by simpa [elemGuardM, devP_setExt hk] using hg)
    filter_upwards [hI] with z hz
    funext i
    simp only [elemOutM, elemOutTagM, Params.setExt_T, devP_setExt hk]
    rw [hz]
  | res => exact Eventually.of_forall fun _ => rfl
  | isrc => exact Eventually.of_forall fun _ => rfl
  | cap => exact Eventually.of_forall fun _ => rfl

theorem list_out_family_eventuallyEqM {Z : Type} [TopologicalSpace Z] (N : Netlist n r nx)
    (p : Params nx) (k : Fin nx) (hk : ExtFree Md N k.val) (f : Z → ℝ)
    (X : Z → Fin n → ℝ) (hf : Continuous f) (hX : Continuous X) (z0 : Z) :
    ∀ (l : List (Elem n r nx)) (tags : List Region), tags.length = l.length →
      (∀ et ∈ l.zip tags,
        elemGuardM Kt N (p.setExt k (f z0)) (volt N (p.setExt k (f z0)) (X z0)) et.2 et.1) →
      (fun z => fun i => (l.map (fun e =>
          elemOutM Md N (p.setExt k (f z)) (volt N (p.setExt k (f z)) (X z)) i e)).sum)
        =ᶠ[𝓝 z0] fun z => fun i => ((l.zip tags).map (fun et =>
          elemOutTagM Kt N (p.setExt k (f z)) (volt N (p.setExt k (f z)) (X z)) i et.2 et.1)).sum
  | [], _, _, _ => Eventually.of_forall fun _ => by funext i; simp
  | _ :: _, [], hlen, _ => by simp at hlen
  | e :: l, t :: ts, hlen, hg => by
    have h1 := elem_out_family_eventuallyEqM Kt N p k hk f X hf hX t e z0 (hg (e, t) (by simp))
    have h2 := list_out_family_eventuallyEqM N p k hk f X hf hX z0 l ts (by simpa using hlen)
      (fun et het => hg et (by simp [het]))
    filter_upwards [h1, h2] with z hx1 hx2
    funext i
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [congrFun hx1 i, congrFun hx2 i]

/-- **The swapped residual's derivative** under the contract. -/
theorem forcedM_hasFDerivAt (N : Netlist n r nx) (p : Params nx) (regs : List Region)
    (k : Fin nx) (hk : ExtFree Md N k.val) (o : Fin n) (x0 : Fin n → ℝ)
    (hg : GuardsM Kt N (forcedP k o p x0) regs (forcedV k o p x0)) :
    ∃ L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ),
      HasFDerivAt (fun x => residualM Md N (forcedP k o p x) (forcedV k o p x)) L x0 ∧
      ∀ i k', L (Pi.single k' 1) i =
        jacSwM Kt N (forcedP k o p x0) regs (forcedV k o p x0) k o i k' := by
  set X : (Fin n → ℝ) → Fin n → ℝ := fun x i => if i = o then p.ext k else x i with hX
  have hXd : Differentiable ℝ X := by
    rw [differentiable_pi]; intro i
    by_cases h : i = o
    · simp only [hX, h, ↓reduceIte]; exact differentiable_const _
    · simp only [hX, h, ↓reduceIte]; exact differentiable_apply i
  have hVe : ∀ x, forcedV k o p x = X x := fun x => by
    funext i; by_cases h : i = o
    · subst h; simp [forcedV, hX]
    · simp [forcedV, hX, h]
  have hπe : Differentiable ℝ (fun x : Fin n → ℝ => (forcedP k o p x).ext) := by
    rw [differentiable_pi]; intro j
    by_cases h : j = k
    · subst h; simp only [forcedP, Params.setExt_ext_self]; exact differentiable_apply o
    · simp only [forcedP, Params.setExt_ext_ne p h]; exact differentiable_const _
  have hπP : ∀ (x : Fin n → ℝ) (pol : Pol) (wl l : ℚ),
      devP Md N (forcedP k o p x) pol wl l = devP Md N p pol wl l :=
    fun x pol wl l => devP_setExt hk p (x o) pol wl l
  have hπT : ∀ x : Fin n → ℝ, (forcedP k o p x).T = p.T := fun x => rfl
  set Ft : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun x => residualTagM Kt N (forcedP k o p x) regs (forcedV k o p x) with hFt
  have hFd : Differentiable ℝ Ft := by
    have h := residualTagM_family_differentiable Kt N (fun x => forcedP k o p x) regs X
      (fun pol wl l => devP Md N p pol wl l) p.T hπP hπT hπe hXd
    have e : Ft = fun x => residualTagM Kt N (forcedP k o p x) regs (X x) := by
      funext x; simp only [hFt, hVe]
    rw [e]; exact h
  refine ⟨fderiv ℝ Ft x0, ?_, fun i k' => ?_⟩
  · refine (hFd x0).hasFDerivAt.congr_of_eventuallyEq ?_
    have h := list_out_family_eventuallyEqM Kt N p k hk (fun x : Fin n → ℝ => x o)
      (fun x => forcedV k o p x) (continuous_apply o) (by simpa [hVe] using hXd.continuous) x0
      N.elems (expandTags N.elems regs) (length_expandTags N.elems regs) hg
    filter_upwards [h] with x hx
    exact hx
  · have hl : HasDerivAt (fun t : ℝ => x0 + t • (Pi.single k' (1 : ℝ) : Fin n → ℝ))
        (Pi.single k' 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k' (1 : ℝ) : Fin n → ℝ)).const_add x0
    have hline : HasDerivAt (fun t : ℝ => Ft (x0 + t • Pi.single k' 1))
        (fderiv ℝ Ft x0 (Pi.single k' 1)) 0 :=
      (hFd x0).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    set P0 := forcedP k o p x0
    set V0 := forcedV k o p x0
    have hk0 : ExtFree Md N k.val := hk
    by_cases hk' : k' = o
    · subst hk'
      simp only [jacSwM, ↓reduceIte, extDerM]
      have hg' : HasDerivAt (fun t : ℝ => Ft (x0 + t • Pi.single k' 1))
          (deriv (fun u => residualTagM Kt N (P0.setExt k u) regs V0) (P0.ext k)) 0 := by
        have hd := (residualTagM_ext_hasDerivAt Kt N P0 regs V0 k hk0).differentiableAt.hasDerivAt
        have hd' : HasDerivAt (fun u => residualTagM Kt N (P0.setExt k u) regs V0)
            (deriv (fun u => residualTagM Kt N (P0.setExt k u) regs V0) (P0.ext k))
            (P0.ext k + (0 : ℝ)) := by rw [add_zero]; exact hd
        have hc := hd'.scomp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add (P0.ext k))
        simp only [one_smul] at hc
        refine hc.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
        simp only [hFt, Function.comp, forcedV_line_o, forcedP_line_o]
        congr 2
        simp [P0, forcedP]
      exact congrFun (hline.unique hg') i
    · simp only [jacSwM, hk', ↓reduceIte, jacMM]
      have hg' : HasDerivAt (fun t : ℝ => Ft (x0 + t • Pi.single k' 1))
          (fderiv ℝ (residualTagM Kt N P0 regs) V0 (Pi.single k' 1)) 0 := by
        have hlV : HasDerivAt (fun t : ℝ => V0 + t • (Pi.single k' (1 : ℝ) : Fin n → ℝ))
            (Pi.single k' 1) 0 := by
          simpa using
            ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k' (1 : ℝ) : Fin n → ℝ)).const_add V0
        have hd := ((residualTagM_differentiable Kt N P0 regs V0).hasFDerivAt).comp_hasDerivAt_of_eq
          (0 : ℝ) hlV (by simp)
        refine hd.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
        simp only [hFt, Function.comp, forcedV_line_ne k o p x0 hk', forcedP_line_ne k o p x0 hk']
        rfl
      exact congrFun (hline.unique hg') i

end Swap

section Leaf

variable (Kt : Contract Md Cd)

/-- What a passing form-3 leaf means under the contract (`ForcedLeafSem`). -/
def ForcedLeafSemM (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n) (k j : Fin nx)
    (o : Fin n) (Y : ℝ) (B : Box (7 + nx)) (L : LeafCert n nx) (Gc : GainCert n) : Prop :=
  (∀ i, 0 < L.w i) ∧ L.q < 1 ∧ 0 ≤ L.η ∧
  (∀ i, 0 ≤ ((Sp.rad i : ℚ) : ℝ)) ∧ (∀ i, ((Sp.rad i : ℚ) : ℝ) ≤ L.η * L.w i) ∧
  (∀ i, 0 < Gc.w i) ∧ Gc.q < 1 ∧
  ((G.min : ℚ) : ℝ) ≤ Net.gainSign G * Gc.xt o - Gc.w o ∧
  ∃ (Bm : Matrix (Fin n) (Fin n) ℝ) (ρ : Fin n → ℝ) (Bg : Matrix (Fin n) (Fin n) ℝ)
    (Rg : Fin n → ℝ),
    (∀ i, (Bm *ᵥ L.w) i ≤ L.q * L.w i) ∧
    (∀ i, ρ i + (Bm *ᵥ L.w) i ≤ (1 - L.η) * L.w i) ∧
    (∀ i, (Bg *ᵥ Gc.w) i ≤ Gc.q * Gc.w i) ∧ (∀ i, Rg i + (Bg *ᵥ Gc.w) i ≤ Gc.w i) ∧
    ∀ p : Params nx, B.Mem p.toVec →
      (∀ i, |(L.C *ᵥ residualM Md N (forcedP k o p (L.centre N.T0 p))
          (forcedV k o p (L.centre N.T0 p))) i| ≤ ρ i) ∧
      ∀ y ∈ tube L.w,
        GuardsM Kt N (forcedP k o p (L.centre N.T0 p + y)) L.regs
          (forcedV k o p (L.centre N.T0 p + y)) ∧
        MeetsSpecM Md N Sp (forcedP k o p (L.centre N.T0 p + y))
          (forcedV k o p (L.centre N.T0 p + y)) ∧
        |(L.centre N.T0 p + y) o - p.ext j| ≤ Y ∧
        (∀ i k', |(1 - L.C * jacSwM Kt N (forcedP k o p (L.centre N.T0 p + y)) L.regs
          (forcedV k o p (L.centre N.T0 p + y)) k o) i k'| ≤ Bm i k') ∧
        GainBoundsM Kt N (forcedP k o p (L.centre N.T0 p + y)) L.regs k
          (forcedV k o p (L.centre N.T0 p + y)) Gc Bg Rg

theorem forcedM_of_leaf (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n) (k j : Fin nx)
    (hk : ExtFree Md N k.val) (o : Fin n) (Y : ℝ) (hG : G.kind = .transfer k.val o)
    (B : Box (7 + nx)) (L : LeafCert n nx) (Gc : GainCert n)
    (h : ForcedLeafSemM Kt N Sp G k j o Y B L Gc) (p : Params nx) (hp : B.Mem p.toVec) :
    ∃ u : ℝ, |u - p.ext j| ≤ Y ∧ ∃ v : Fin n → ℝ, v o = p.ext k ∧
      IsDCSolutionM Md N (p.setExt k u) v ∧ MeetsSpecM Md N Sp (p.setExt k u) v ∧
      MeetsGainM Md N G (p.setExt k u) v ∧
      ∀ (u' : ℝ) (v' : Fin n → ℝ), v' o = p.ext k → IsDCSolutionM Md N (p.setExt k u') v' →
        |u' - u| ≤ ((Sp.rad o : ℚ) : ℝ) →
        (∀ i, i ≠ o → |v' i - v i| ≤ ((Sp.rad i : ℚ) : ℝ)) → u' = u ∧ v' = v := by
  obtain ⟨hw, hq, hη, -, hrad, hgw, hgq, hmin, Bm, ρ, Bg, Rg, hBq, hself, hgBq, hgself, hall⟩ := h
  obtain ⟨hres, htube⟩ := hall p hp
  set c := L.centre N.T0 p
  set F : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun y => residualM Md N (forcedP k o p (c + y)) (forcedV k o p (c + y)) with hF
  have hJex : ∀ y ∈ tube L.w, ∃ J : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ), HasFDerivAt F J y ∧
      ∀ i k', J (Pi.single k' 1) i =
        jacSwM Kt N (forcedP k o p (c + y)) L.regs (forcedV k o p (c + y)) k o i k' := by
    intro y hy
    obtain ⟨J, hJ, hcol⟩ := forcedM_hasFDerivAt Kt N p L.regs k hk o (c + y) (htube y hy).1
    exact ⟨J, hJ.comp y ((hasFDerivAt_id y).const_add c), hcol⟩
  choose! Jf hJf hcol using hJex
  have hB : ∀ y ∈ tube L.w, ∀ i k',
      |(if i = k' then 1 else 0) - (L.C *ᵥ Jf y (Pi.single k' 1)) i| ≤ Bm i k' := by
    intro y hy i k'
    have h := (htube y hy).2.2.2.1 i k'
    have e : (L.C *ᵥ Jf y (Pi.single k' 1)) i =
        (L.C * jacSwM Kt N (forcedP k o p (c + y)) L.regs (forcedV k o p (c + y)) k o) i k' := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ => by rw [hcol y hy l k']
    rw [e]
    simpa [Matrix.sub_apply, Matrix.one_apply] using h
  obtain ⟨y, hy, hFy, hin, huniq⟩ := leaf_core F L.C Bm L.w ρ hw L.q L.η hq hη Jf hJf hB
    (by simpa [hF] using hres) hBq hself
  obtain ⟨hGd, hspec, hoff, -, hgb⟩ := htube y hy
  set x := c + y
  refine ⟨x o, hoff, forcedV k o p x, by simp [forcedV], ?_, hspec, ?_, ?_⟩
  · exact (isDCSolutionM_iff _ _ _ _).mpr hFy
  · unfold MeetsGainM
    rw [hG]
    obtain ⟨hgB, hgR⟩ := hgb
    have hk' : ExtFree Md N k.val := hk
    obtain ⟨a, ha, hab⟩ := transferGainM_of_bounds Kt N (forcedP k o p x) L.regs k hk'
      (forcedV k o p x) hGd Gc.C Bg Gc.xt Gc.w Rg Gc.q hgw hgq hgBq hgself hgB hgR o
    exact ⟨k.isLt, a, ha, hmin.trans (Net.gainSign_le G hab)⟩
  · intro u' v' hvo hsol hu hv
    set y' : Fin n → ℝ := fun i => (if i = o then u' else v' i) - c i with hy'
    have hx' : c + y' = fun i => if i = o then u' else v' i := by
      funext i; simp [hy']
    have hnear : ∀ i, |y' i - y i| ≤ L.η * L.w i := by
      intro i
      by_cases hi : i = o
      · subst hi
        have : y' i - y i = u' - x i := by simp only [hy', x, ↓reduceIte, Pi.add_apply]; ring
        rw [this]; exact hu.trans (hrad i)
      · have : y' i - y i = v' i - forcedV k o p x i := by
          simp only [hy', x, forcedV, Function.update_of_ne hi, hi, ↓reduceIte, Pi.add_apply]
          ring
        rw [this]; exact (hv i hi).trans (hrad i)
    have hy'm := mem_tube_of_near L.w y y' L.η hin hnear
    have hP' : forcedP k o p (c + y') = p.setExt k u' := by
      show p.setExt k ((c + y') o) = _
      rw [hx']; simp
    have hV' : forcedV k o p (c + y') = v' := by
      funext i; by_cases hi : i = o
      · subst hi; simp [forcedV, hvo]
      · simp [forcedV, hx', hi]
    have hF' : F y' = 0 := by
      simp only [hF, hP', hV']; exact (isDCSolutionM_iff _ _ _ _).mp hsol
    have he := huniq y' hy'm hF'
    have hxo : c + y' = c + y := by rw [he]
    constructor
    · have := congrFun hxo o
      rw [hx'] at this; simpa [x] using this
    · rw [← hV', hxo]

theorem forced_gain_of_checkM (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (S : SolveSpec n) (hk : S.free < nx) (hj : S.ref < nx)
    (hne : S.free ≠ S.ref) (hG : G.kind = .transfer S.free S.node) (hsw : S.lo ≤ S.hi)
    (hlf : ExtFree Md N S.free) (hne_R : ∃ p : Params nx, p.In R)
    (check : IBox (7 + nx) → LeafData → GainData → Bool)
    (check_sound : ∀ B d g, check B d g = true → ∃ (L : LeafCert n nx) (Gc : GainCert n),
      ForcedLeafSemM Kt N Sp G ⟨S.free, hk⟩ ⟨S.ref, hj⟩ S.node ((S.offsetMax : ℚ) : ℝ)
        B.toBox L Gc)
    (B0 : IBox (7 + nx))
    (hroot : ∀ p : Params nx, p.In R → ∀ Vo : ℝ, ((S.lo : ℚ) : ℝ) ≤ Vo → Vo ≤ ((S.hi : ℚ) : ℝ) →
      B0.toBox.Mem (p.setExt ⟨S.free, hk⟩ Vo).toVec)
    (cov : GTree) (hcov : GTree.AllLeaves (fun B d g => check B d g = true) cov B0) :
    MeetsForcedM Md N R Sp G S := by
  refine ⟨hk, hj, hne, hG, hsw, hne_R, fun p hp Vo h1 h2 => ?_⟩
  set k : Fin nx := ⟨S.free, hk⟩
  set j : Fin nx := ⟨S.ref, hj⟩
  have hjk : j ≠ k := fun h => hne (congrArg Fin.val h).symm
  obtain ⟨B, d, g, hc, hmem⟩ := GTree.cover _ cov B0 hcov _ (hroot p hp Vo h1 h2)
  obtain ⟨L, Gc, hL⟩ := check_sound B d g hc
  obtain ⟨u, hu, v, hvo, hsol, hspec, hgain, hiso⟩ :=
    forcedM_of_leaf Kt N Sp G k j hlf S.node _ hG B.toBox L Gc hL (p.setExt k Vo) hmem
  simp only [Params.setExt_setExt, Params.setExt_ext_self, Params.setExt_ext_ne p hjk] at *
  exact ⟨u, hu, v, hvo, hsol, hspec, hgain, hiso⟩

end Leaf

end NetSound
