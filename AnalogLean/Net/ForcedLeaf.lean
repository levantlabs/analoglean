import AnalogLean.Net.Forced
import NetCheck.Cover

/-!
# Output-forced solve: the leaf contract and the cover theorem (gain form 3)

The swapped problem of a leaf: the box point `p` carries the output voltage `Vo` in the slot of
the solved source `k` (`p.ext k = Vo`); the unknown vector `x = c(p) + y` (`y` in the tube) has
the solved input `u = x o` in the coordinate of the output node `o`. The forced point is
`forcedP k o p x = p.setExt k (x o)` (parameters) and `forcedV k o p x = x` with entry `o`
replaced by `p.ext k` (node voltages). The map `x ↦ residual N (forcedP …) (forcedV …)` is the
swapped residual; where the region guards hold, its Jacobian is the tagged Jacobian with column
`o` replaced by the derivative in source `k` (`jacSw`, `forced_hasFDerivAt`). The abstract
Newton lemma `leaf_core` runs on it unchanged.

* `ForcedLeafSem`: what a passing form-3 leaf means (DC part on the swapped problem, offset
  bound, gain bounds of form 2 at the forced point with the original unknowns).
* `forced_of_leaf`: a leaf meeting `ForcedLeafSem` gives the body of `MeetsForced` at every box
  point (with `Vo = p.ext k`), including isolation.
* `forced_gain_of_check`: the cover theorem, conclusion `MeetsForced` (certificate-free).
-/

namespace Net

open NetCheck Matrix Filter Topology

variable {n r nx : ℕ}

/-! ## The forced point -/

/-- Parameters at the forced point: source `k` set to the solved input `x o`. -/
def forcedP (k : Fin nx) (o : Fin n) (p : Params nx) (x : Fin n → ℝ) : Params nx :=
  p.setExt k (x o)

/-- Node voltages at the forced point: entry `o` is the output voltage `p.ext k`. -/
def forcedV (k : Fin nx) (o : Fin n) (p : Params nx) (x : Fin n → ℝ) : Fin n → ℝ :=
  Function.update x o (p.ext k)

/-- The swapped Jacobian: the tagged Jacobian at `x` with column `o` replaced by the derivative
in external parameter `k`. -/
noncomputable def jacSw {r' nx' : ℕ} (N : Netlist n r' nx') (P : Params nx') (regs : List Region)
    (x : Fin n → ℝ) (k : Fin nx') (o : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k' => if k' = o then extDer N P regs x k i else jacM N P regs x i k'

@[simp] theorem Params.setExt_setExt (p : Params nx) (k : Fin nx) (u u' : ℝ) :
    (p.setExt k u).setExt k u' = p.setExt k u' := by
  simp [Params.setExt]

theorem Params.setExt_ext_ne (p : Params nx) {k j : Fin nx} (h : j ≠ k) (u : ℝ) :
    (p.setExt k u).ext j = p.ext j := by
  simp [Params.setExt, Function.update_of_ne h]

/-! ## The true residual equals the tagged one along a family -/

theorem volt_family_continuous {Z : Type*} [TopologicalSpace Z] (N : Netlist n r nx)
    (p : Params nx) (k : Fin nx) (f : Z → ℝ) (X : Z → Fin n → ℝ) (hf : Continuous f)
    (hX : Continuous X) (a : Node n r) :
    Continuous (fun z => volt N (p.setExt k (f z)) (X z) a) := by
  cases a with
  | gnd => exact continuous_const
  | free i => exact (continuous_apply i).comp hX
  | rail j =>
    simp only [volt]
    cases N.railVal j with
    | const c => exact continuous_const
    | ext k' =>
      simp only [srcVal, Params.setExt]
      by_cases h : k' = k
      · subst h; simpa using hf
      · simpa [Function.update_of_ne h] using continuous_const

theorem elem_out_family_eventuallyEq {Z : Type*} [TopologicalSpace Z] (N : Netlist n r nx)
    (p : Params nx) (k : Fin nx) (f : Z → ℝ) (X : Z → Fin n → ℝ) (hf : Continuous f)
    (hX : Continuous X) (reg : Region) (e : Elem n r nx) (z0 : Z)
    (hg : elemGuard N (p.setExt k (f z0)) (volt N (p.setExt k (f z0)) (X z0)) reg e) :
    (fun z => fun i => elemOut N (p.setExt k (f z)) (volt N (p.setExt k (f z)) (X z)) i e)
      =ᶠ[𝓝 z0] fun z => fun i =>
        elemOutTag N (p.setExt k (f z)) (volt N (p.setExt k (f z)) (X z)) i reg e := by
  have hc := volt_family_continuous N p k f X hf hX
  cases e with
  | mos name model pol d g s b wl l =>
    have hI := mosDrainCur_family_eventuallyEq
      (fun z => devParams N (p.setExt k (f z)) pol wl l) pol reg p.T
      (fun z => volt N (p.setExt k (f z)) (X z) d) (fun z => volt N (p.setExt k (f z)) (X z) g)
      (fun z => volt N (p.setExt k (f z)) (X z) s) (fun z => volt N (p.setExt k (f z)) (X z) b)
      (hc d) (hc g) (hc s) (hc b) z0
      (fun z => by simp only [devParams_vt_setExt])
      (by simpa [elemGuard] using hg)
    filter_upwards [hI] with z hz
    funext i
    simp only [elemOut, elemOutTag, Params.setExt_T]
    rw [hz]
  | res => exact Eventually.of_forall fun _ => rfl
  | isrc => exact Eventually.of_forall fun _ => rfl
  | cap => exact Eventually.of_forall fun _ => rfl

theorem list_out_family_eventuallyEq {Z : Type*} [TopologicalSpace Z] (N : Netlist n r nx)
    (p : Params nx) (k : Fin nx) (f : Z → ℝ) (X : Z → Fin n → ℝ) (hf : Continuous f)
    (hX : Continuous X) (z0 : Z) :
    ∀ (l : List (Elem n r nx)) (tags : List Region), tags.length = l.length →
      (∀ et ∈ l.zip tags,
        elemGuard N (p.setExt k (f z0)) (volt N (p.setExt k (f z0)) (X z0)) et.2 et.1) →
      (fun z => fun i => (l.map (fun e =>
          elemOut N (p.setExt k (f z)) (volt N (p.setExt k (f z)) (X z)) i e)).sum)
        =ᶠ[𝓝 z0] fun z => fun i => ((l.zip tags).map (fun et =>
          elemOutTag N (p.setExt k (f z)) (volt N (p.setExt k (f z)) (X z)) i et.2 et.1)).sum
  | [], _, _, _ => Eventually.of_forall fun _ => by funext i; simp
  | _ :: _, [], hlen, _ => by simp at hlen
  | e :: l, t :: ts, hlen, hg => by
    have h1 := elem_out_family_eventuallyEq N p k f X hf hX t e z0 (hg (e, t) (by simp))
    have h2 := list_out_family_eventuallyEq N p k f X hf hX z0 l ts (by simpa using hlen)
      (fun et het => hg et (by simp [het]))
    filter_upwards [h1, h2] with z hx1 hx2
    funext i
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [congrFun hx1 i, congrFun hx2 i]

/-! ## The derivative of the swapped residual -/

theorem forcedV_line_ne (k : Fin nx) (o : Fin n) (p : Params nx) (x : Fin n → ℝ) {k' : Fin n}
    (h : k' ≠ o) (t : ℝ) :
    forcedV k o p (x + t • Pi.single k' 1) = forcedV k o p x + t • Pi.single k' 1 := by
  funext i
  by_cases hi : i = o
  · subst hi; simp [forcedV, Ne.symm h]
  · simp [forcedV, Function.update_of_ne hi]

theorem forcedP_line_ne (k : Fin nx) (o : Fin n) (p : Params nx) (x : Fin n → ℝ) {k' : Fin n}
    (h : k' ≠ o) (t : ℝ) :
    forcedP k o p (x + t • Pi.single k' 1) = forcedP k o p x := by
  simp [forcedP, Ne.symm h]

theorem forcedV_line_o (k : Fin nx) (o : Fin n) (p : Params nx) (x : Fin n → ℝ) (t : ℝ) :
    forcedV k o p (x + t • Pi.single o 1) = forcedV k o p x := by
  funext i
  by_cases hi : i = o
  · subst hi; simp [forcedV]
  · simp [forcedV, hi]

theorem forcedP_line_o (k : Fin nx) (o : Fin n) (p : Params nx) (x : Fin n → ℝ) (t : ℝ) :
    forcedP k o p (x + t • Pi.single o 1) = (forcedP k o p x).setExt k (x o + t) := by
  simp [forcedP]

/-- **The swapped residual's derivative.** Where the strict guards hold at the forced point,
`x ↦ residual N (forcedP k o p x) (forcedV k o p x)` has a derivative whose column `k'` is the
tagged Jacobian's column `k'` for `k' ≠ o` and the derivative in source `k` for `k' = o`
(`jacSw`), all at the forced point. -/
theorem forced_hasFDerivAt (N : Netlist n r nx) (p : Params nx) (regs : List Region)
    (k : Fin nx) (o : Fin n) (x0 : Fin n → ℝ)
    (hg : Guards N (forcedP k o p x0) regs (forcedV k o p x0)) :
    ∃ L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ),
      HasFDerivAt (fun x => residual N (forcedP k o p x) (forcedV k o p x)) L x0 ∧
      ∀ i k', L (Pi.single k' 1) i =
        jacSw N (forcedP k o p x0) regs (forcedV k o p x0) k o i k' := by
  set ε : (Fin n → ℝ) → Fin nx → ℝ := fun x j => if j = k then x o else p.ext j with hε
  set X : (Fin n → ℝ) → Fin n → ℝ := fun x i => if i = o then p.ext k else x i with hX
  have hεd : Differentiable ℝ ε := by
    rw [differentiable_pi]; intro j
    by_cases h : j = k
    · simp only [hε, h, ↓reduceIte]; exact differentiable_apply o
    · simp only [hε, h, ↓reduceIte]; exact differentiable_const _
  have hXd : Differentiable ℝ X := by
    rw [differentiable_pi]; intro i
    by_cases h : i = o
    · simp only [hX, h, ↓reduceIte]; exact differentiable_const _
    · simp only [hX, h, ↓reduceIte]; exact differentiable_apply i
  have hPe : ∀ x, forcedP k o p x = { p with ext := ε x } := fun x => by
    simp only [forcedP, Params.setExt, hε]
    congr 1; funext j; by_cases h : j = k
    · subst h; simp
    · simp [h]
  have hVe : ∀ x, forcedV k o p x = X x := fun x => by
    funext i; by_cases h : i = o
    · subst h; simp [forcedV, hX]
    · simp [forcedV, hX, h]
  set Ft : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun x => residualTag N (forcedP k o p x) regs (forcedV k o p x) with hFt
  have hFd : Differentiable ℝ Ft := by
    have := residualTag_family_differentiable N p regs ε X hεd hXd
    simpa [hFt, hPe, hVe] using this
  refine ⟨fderiv ℝ Ft x0, ?_, fun i k' => ?_⟩
  · refine (hFd x0).hasFDerivAt.congr_of_eventuallyEq ?_
    have h := list_out_family_eventuallyEq N p k (fun x : Fin n → ℝ => x o)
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
    by_cases hk' : k' = o
    · subst hk'
      simp only [jacSw, ↓reduceIte, extDer]
      have hg' : HasDerivAt (fun t : ℝ => Ft (x0 + t • Pi.single k' 1))
          (deriv (fun u => residualTag N (P0.setExt k u) regs V0) (P0.ext k)) 0 := by
        have hd := ((residualTag_ext_differentiable N P0 regs k V0) (P0.ext k)).hasDerivAt
        have hd' : HasDerivAt (fun u => residualTag N (P0.setExt k u) regs V0)
            (deriv (fun u => residualTag N (P0.setExt k u) regs V0) (P0.ext k))
            (P0.ext k + (0 : ℝ)) := by rw [add_zero]; exact hd
        have hc := hd'.scomp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add (P0.ext k))
        simp only [one_smul] at hc
        refine hc.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
        simp only [hFt, Function.comp, forcedV_line_o, forcedP_line_o]
        congr 2
        simp [P0, forcedP]
      exact congrFun (hline.unique hg') i
    · simp only [jacSw, hk', ↓reduceIte, jacM]
      have hg' : HasDerivAt (fun t : ℝ => Ft (x0 + t • Pi.single k' 1))
          (fderiv ℝ (residualTag N P0 regs) V0 (Pi.single k' 1)) 0 := by
        have hlV : HasDerivAt (fun t : ℝ => V0 + t • (Pi.single k' (1 : ℝ) : Fin n → ℝ))
            (Pi.single k' 1) 0 := by
          simpa using
            ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k' (1 : ℝ) : Fin n → ℝ)).const_add V0
        have hd := ((residualTag_differentiable N P0 regs V0).hasFDerivAt).comp_hasDerivAt_of_eq
          (0 : ℝ) hlV (by simp)
        refine hd.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
        simp only [hFt, Function.comp, forcedV_line_ne k o p x0 hk', forcedP_line_ne k o p x0 hk']
        rfl
      exact congrFun (hline.unique hg') i

/-! ## The leaf contract -/

/-- **What a passing form-3 leaf means**, in real numbers. With `c = c(p)`, `x = c + y`, the
forced point `P = forcedP k o p x`, `V = forcedV k o p x` (output `o` at `p.ext k`, source `k`
at `x o`):
* DC on the swapped problem: weights, `q < 1`, `0 ≤ η`, `0 ≤ rad ≤ η·w`, contraction and
  self-map constants; at every box point the residual bound at the centre's forced point, and
  for `y` in the tube the strict guards and the DC spec at the forced point and
  `|I − C·jacSw| ≤ Bm`;
* the offset bound `|x o − p.ext j| ≤ Y`;
* gain (form 2 at the forced point, original unknowns): `GainBounds N P regs k V Gc Bg Rg`,
  the constants of `GainLeafSem`, and `s·x̃_o − w_o ≥ min`. -/
def ForcedLeafSem (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n) (k j : Fin nx)
    (o : Fin n) (Y : ℝ) (B : Box (7 + nx)) (L : LeafCert n nx) (Gc : GainCert n) : Prop :=
  (∀ i, 0 < L.w i) ∧ L.q < 1 ∧ 0 ≤ L.η ∧
  (∀ i, 0 ≤ ((Sp.rad i : ℚ) : ℝ)) ∧ (∀ i, ((Sp.rad i : ℚ) : ℝ) ≤ L.η * L.w i) ∧
  (∀ i, 0 < Gc.w i) ∧ Gc.q < 1 ∧
  ((G.min : ℚ) : ℝ) ≤ gainSign G * Gc.xt o - Gc.w o ∧
  ∃ (Bm : Matrix (Fin n) (Fin n) ℝ) (ρ : Fin n → ℝ) (Bg : Matrix (Fin n) (Fin n) ℝ)
    (Rg : Fin n → ℝ),
    (∀ i, (Bm *ᵥ L.w) i ≤ L.q * L.w i) ∧
    (∀ i, ρ i + (Bm *ᵥ L.w) i ≤ (1 - L.η) * L.w i) ∧
    (∀ i, (Bg *ᵥ Gc.w) i ≤ Gc.q * Gc.w i) ∧ (∀ i, Rg i + (Bg *ᵥ Gc.w) i ≤ Gc.w i) ∧
    ∀ p : Params nx, B.Mem p.toVec →
      (∀ i, |(L.C *ᵥ residual N (forcedP k o p (L.centre N.T0 p))
          (forcedV k o p (L.centre N.T0 p))) i| ≤ ρ i) ∧
      ∀ y ∈ tube L.w,
        Guards N (forcedP k o p (L.centre N.T0 p + y)) L.regs
          (forcedV k o p (L.centre N.T0 p + y)) ∧
        MeetsSpec N Sp (forcedP k o p (L.centre N.T0 p + y))
          (forcedV k o p (L.centre N.T0 p + y)) ∧
        |(L.centre N.T0 p + y) o - p.ext j| ≤ Y ∧
        (∀ i k', |(1 - L.C * jacSw N (forcedP k o p (L.centre N.T0 p + y)) L.regs
          (forcedV k o p (L.centre N.T0 p + y)) k o) i k'| ≤ Bm i k') ∧
        GainBounds N (forcedP k o p (L.centre N.T0 p + y)) L.regs k
          (forcedV k o p (L.centre N.T0 p + y)) Gc Bg Rg

/-- **Leaf theorem (form 3).** For every box point `p` (output voltage `Vo = p.ext k`): an input
`u` within `Y` of `p.ext j` and node voltages `v` with `v o = Vo` that solve the circuit at
`p.setExt k u`, meet the DC spec and the transfer-gain bound from `k` to `o`, and are isolated
among solutions with the output at `Vo`. -/
theorem forced_of_leaf (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n) (k j : Fin nx)
    (o : Fin n) (Y : ℝ) (hG : G.kind = .transfer k.val o) (B : Box (7 + nx))
    (L : LeafCert n nx) (Gc : GainCert n) (h : ForcedLeafSem N Sp G k j o Y B L Gc)
    (p : Params nx) (hp : B.Mem p.toVec) :
    ∃ u : ℝ, |u - p.ext j| ≤ Y ∧ ∃ v : Fin n → ℝ, v o = p.ext k ∧
      IsDCSolution N (p.setExt k u) v ∧ MeetsSpec N Sp (p.setExt k u) v ∧
      MeetsGain N G (p.setExt k u) v ∧
      ∀ (u' : ℝ) (v' : Fin n → ℝ), v' o = p.ext k → IsDCSolution N (p.setExt k u') v' →
        |u' - u| ≤ ((Sp.rad o : ℚ) : ℝ) →
        (∀ i, i ≠ o → |v' i - v i| ≤ ((Sp.rad i : ℚ) : ℝ)) → u' = u ∧ v' = v := by
  obtain ⟨hw, hq, hη, -, hrad, hgw, hgq, hmin, Bm, ρ, Bg, Rg, hBq, hself, hgBq, hgself, hall⟩ := h
  obtain ⟨hres, htube⟩ := hall p hp
  set c := L.centre N.T0 p
  set F : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun y => residual N (forcedP k o p (c + y)) (forcedV k o p (c + y)) with hF
  have hJex : ∀ y ∈ tube L.w, ∃ J : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ), HasFDerivAt F J y ∧
      ∀ i k', J (Pi.single k' 1) i =
        jacSw N (forcedP k o p (c + y)) L.regs (forcedV k o p (c + y)) k o i k' := by
    intro y hy
    obtain ⟨J, hJ, hcol⟩ := forced_hasFDerivAt N p L.regs k o (c + y) (htube y hy).1
    exact ⟨J, hJ.comp y ((hasFDerivAt_id y).const_add c), hcol⟩
  choose! Jf hJf hcol using hJex
  have hB : ∀ y ∈ tube L.w, ∀ i k',
      |(if i = k' then 1 else 0) - (L.C *ᵥ Jf y (Pi.single k' 1)) i| ≤ Bm i k' := by
    intro y hy i k'
    have h := (htube y hy).2.2.2.1 i k'
    have e : (L.C *ᵥ Jf y (Pi.single k' 1)) i =
        (L.C * jacSw N (forcedP k o p (c + y)) L.regs (forcedV k o p (c + y)) k o) i k' := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ => by rw [hcol y hy l k']
    rw [e]
    simpa [Matrix.sub_apply, Matrix.one_apply] using h
  obtain ⟨y, hy, hFy, hin, huniq⟩ := leaf_core F L.C Bm L.w ρ hw L.q L.η hq hη Jf hJf hB
    (by simpa [hF] using hres) hBq hself
  obtain ⟨hGd, hspec, hoff, -, hgb⟩ := htube y hy
  set x := c + y
  refine ⟨x o, hoff, forcedV k o p x, by simp [forcedV], ?_, hspec, ?_, ?_⟩
  · exact (isDCSolution_iff _ _ _).mpr hFy
  · -- the gain at the forced point
    unfold MeetsGain
    rw [hG]
    obtain ⟨hgB, hgR⟩ := hgb
    obtain ⟨a, ha, hab⟩ := transferGain_of_bounds N (forcedP k o p x) L.regs k
      (forcedV k o p x) hGd Gc.C Bg Gc.xt Gc.w Rg Gc.q hgw hgq hgBq hgself hgB hgR o
    exact ⟨k.isLt, a, ha, hmin.trans (gainSign_le G hab)⟩
  · -- isolation
    intro u' v' hvo hsol hu hv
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
      simp only [hF, hP', hV']; exact (isDCSolution_iff _ _ _).mp hsol
    have he := huniq y' hy'm hF'
    have hxo : c + y' = c + y := by rw [he]
    constructor
    · have := congrFun hxo o
      rw [hx'] at this; simpa [x] using this
    · rw [← hV', hxo]

/-! ## Non-empty ranges -/

theorem intervalOk_le {I : Interval} (h : intervalOk I = true) :
    ((I.lo : ℚ) : ℝ) ≤ ((I.hi : ℚ) : ℝ) := by
  have h' := of_decide_eq_true h
  have : I.lo ≤ I.hi := by
    rw [Rat.le_iff]; exact h'
  exact_mod_cast this

/-- `rangesOk` (one interval per external parameter, every interval `lo ≤ hi`) gives a point
of the ranges: every value at its lower end. -/
theorem exists_in_of_rangesOk {R : Ranges nx} (h : rangesOk R = true) : ∃ p : Params nx, p.In R := by
  simp only [rangesOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  have hI : ∀ I ∈ R.params, InI I ((I.lo : ℚ) : ℝ) := fun I hI =>
    ⟨le_rfl, intervalOk_le (hall I hI)⟩
  have hext : ∀ k : Fin nx, extRange R k ∈ R.params := fun k => by
    have hk : k.val < R.ext.length := by rw [hlen]; exact k.isLt
    simp only [extRange, List.getElem?_eq_getElem hk, Ranges.params]
    exact List.mem_append_right _ (List.getElem_mem hk)
  refine ⟨⟨⟨R.nmos.mucox.lo, R.nmos.vt0.lo, R.nmos.eta.lo⟩,
    ⟨R.pmos.mucox.lo, R.pmos.vt0.lo, R.pmos.eta.lo⟩, R.T.lo,
    fun k => ((extRange R k).lo : ℝ)⟩, ?_⟩
  refine ⟨hI _ (by simp [Ranges.params]), hI _ (by simp [Ranges.params]),
    hI _ (by simp [Ranges.params]), hI _ (by simp [Ranges.params]),
    hI _ (by simp [Ranges.params]), hI _ (by simp [Ranges.params]),
    hI _ (by simp [Ranges.params]), fun k => hI _ (hext k)⟩

/-! ## The cover theorem -/

/-- **Final theorem, form 3, relative to the leaf contract.** For a leaf check whose `true`
implies `ForcedLeafSem` for one leaf certificate and one gain certificate, a spec that is
well-formed (in range, `free ≠ ref`, gain `transfer free node`, `lo ≤ hi`), non-empty ranges
(`exists_in_of_rangesOk` gives them from `rangesOk` on the original ranges), and a root box that contains
`p.setExt free Vo` for every `p` in the ranges and `Vo` in the swing: every leaf passing gives
`MeetsForced`. -/
theorem forced_gain_of_check (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (G : GainSpec n)
    (S : SolveSpec n) (hk : S.free < nx) (hj : S.ref < nx) (hne : S.free ≠ S.ref)
    (hG : G.kind = .transfer S.free S.node) (hsw : S.lo ≤ S.hi) (hne_R : ∃ p : Params nx, p.In R)
    (check : IBox (7 + nx) → LeafData → GainData → Bool)
    (check_sound : ∀ B d g, check B d g = true → ∃ (L : LeafCert n nx) (Gc : GainCert n),
      ForcedLeafSem N Sp G ⟨S.free, hk⟩ ⟨S.ref, hj⟩ S.node ((S.offsetMax : ℚ) : ℝ) B.toBox L Gc)
    (B0 : IBox (7 + nx))
    (hroot : ∀ p : Params nx, p.In R → ∀ Vo : ℝ, ((S.lo : ℚ) : ℝ) ≤ Vo → Vo ≤ ((S.hi : ℚ) : ℝ) →
      B0.toBox.Mem (p.setExt ⟨S.free, hk⟩ Vo).toVec)
    (cov : GTree) (hcov : GTree.AllLeaves (fun B d g => check B d g = true) cov B0) :
    MeetsForced N R Sp G S := by
  refine ⟨hk, hj, hne, hG, hsw, hne_R, fun p hp Vo h1 h2 => ?_⟩
  set k : Fin nx := ⟨S.free, hk⟩
  set j : Fin nx := ⟨S.ref, hj⟩
  have hjk : j ≠ k := fun h => hne (congrArg Fin.val h).symm
  obtain ⟨B, d, g, hc, hmem⟩ := GTree.cover _ cov B0 hcov _ (hroot p hp Vo h1 h2)
  obtain ⟨L, Gc, hL⟩ := check_sound B d g hc
  obtain ⟨u, hu, v, hvo, hsol, hspec, hgain, hiso⟩ :=
    forced_of_leaf N Sp G k j S.node _ hG B.toBox L Gc hL (p.setExt k Vo) hmem
  simp only [Params.setExt_setExt, Params.setExt_ext_self, Params.setExt_ext_ne p hjk] at *
  exact ⟨u, hu, v, hvo, hsol, hspec, hgain, hiso⟩

end Net
