import AnalogLean.Net.Semantics

/-!
# Regions: strict guards, tagged residual, neighbourhood and derivative lemmas

Where a MOS's strict region guard holds, its piecewise current equals the region polynomial on
an open neighbourhood. With every MOS tagged and every guard holding at `x`, the true residual
equals the tagged (polynomial) residual near `x`, so it has the polynomial's derivative there
(`residual_hasFDerivAt`). Also the `theta` bounds a leaf uses.

A leaf carries one region tag per MOS in netlist order (`LeafData.regions`),
not one per element; `expandTags` spreads them over the element list (non-MOS elements get a
placeholder tag that no definition reads).
-/

namespace Net

open Filter Topology NetCheck

variable {n r nx : ℕ}

/-- Strict region guard on a sign-normalised bias, `d = vgs − vt`. The cutoff guard also
requires `vds > 0` because the device is symmetric (see `IsDCSolution`). -/
def regionGuard (P : Level1T.Params) (T : ℝ) (b : Env.Bias) : Region → Prop
  | .cutoff => b.vgs - Level1T.vt P T b.vsb < 0 ∧ 0 < b.vds
  | .triode => 0 < b.vds ∧ b.vds < b.vgs - Level1T.vt P T b.vsb
  | .sat => 0 < b.vgs - Level1T.vt P T b.vsb ∧ b.vgs - Level1T.vt P T b.vsb < b.vds

/-- The region polynomial (a polynomial in the bias, `kT` and the parameters). -/
noncomputable def regionId (P : Level1T.Params) (T : ℝ) (b : Env.Bias) : Region → ℝ
  | .cutoff => 0
  | .triode =>
      Level1T.kT P T * ((b.vgs - Level1T.vt P T b.vsb) * b.vds - b.vds * b.vds / 2) *
        (1 + P.lam * b.vds)
  | .sat => Level1T.satId P T b

theorem regionGuard.vds_pos {P : Level1T.Params} {T : ℝ} {b : Env.Bias} {reg : Region}
    (h : regionGuard P T b reg) : 0 < b.vds := by
  cases reg with
  | cutoff => exact h.2
  | triode => exact h.1
  | sat => exact lt_trans h.1 h.2

/-- Strict guards ⇒ the piecewise current equals the region polynomial on a neighbourhood. -/
theorem device_id_eventuallyEq (P : Level1T.Params) (T : ℝ) (reg : Region) (b : Env.Bias)
    (h : regionGuard P T b reg) :
    (Level1T.device P T).id =ᶠ[𝓝 b] fun x => regionId P T x reg := by
  have hcd : Continuous (fun x : Env.Bias => x.vgs - Level1T.vt P T x.vsb) := by
    simp only [Env.Bias.vgs, Env.Bias.vsb, Level1T.vt]; fun_prop
  have hcv : Continuous (fun x : Env.Bias => x.vds) := by simp only [Env.Bias.vds]; fun_prop
  cases reg with
  | cutoff =>
    filter_upwards [(isOpen_lt hcd continuous_const).mem_nhds h.1] with x hx
    have hx' : x.vgs - Level1T.vt P T x.vsb < 0 := hx
    simp only [Level1T.device, regionId]
    rw [ite_eq_left hx'.le]
  | triode =>
    filter_upwards [(isOpen_lt hcv hcd).mem_nhds h.2,
      (isOpen_lt (continuous_const (y := (0 : ℝ))) hcv).mem_nhds h.1] with x hx hx'
    have hx : x.vds < x.vgs - Level1T.vt P T x.vsb := hx
    have hx' : 0 < x.vds := hx'
    simp only [Level1T.device, regionId]
    rw [ite_eq_right (by linarith), ite_eq_left hx]
  | sat =>
    filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) hcd).mem_nhds h.1,
      (isOpen_lt hcd hcv).mem_nhds h.2] with x hx hx'
    have hx : 0 < x.vgs - Level1T.vt P T x.vsb := hx
    have hx' : x.vgs - Level1T.vt P T x.vsb < x.vds := hx'
    simp only [Level1T.device, regionId]
    rw [ite_eq_right (not_le.mpr hx), ite_eq_right (not_lt.mpr hx'.le)]

/-- Region version of `mosDrainCur` (labelled orientation, no swap). -/
noncomputable def regionDrainCur (P : Level1T.Params) (pol : Pol) (reg : Region)
    (T vd vg vs vb : ℝ) : ℝ :=
  sgn pol * regionId P T (orientedBias pol vd vg vs vb) reg

/-- The guard of a region reads the parameters only through the threshold `vt`. -/
theorem regionGuard_congr_vt {P P' : Level1T.Params} {T : ℝ} {b : Env.Bias} {reg : Region}
    (hvt : Level1T.vt P' T = Level1T.vt P T) (h : regionGuard P T b reg) :
    regionGuard P' T b reg := by
  cases reg <;> simpa [regionGuard, hvt] using h

/-- Pointwise: where the guard holds, the piecewise current is the region polynomial. -/
theorem device_id_of_guard (P : Level1T.Params) (T : ℝ) (reg : Region) (b : Env.Bias)
    (h : regionGuard P T b reg) : (Level1T.device P T).id b = regionId P T b reg := by
  cases reg with
  | cutoff =>
    simp only [Level1T.device, regionId]
    rw [ite_eq_left h.1.le]
  | triode =>
    simp only [Level1T.device, regionId]
    rw [ite_eq_right (by linarith [h.1, h.2]), ite_eq_left h.2]
  | sat =>
    simp only [Level1T.device, regionId]
    rw [ite_eq_right (not_le.mpr h.1), ite_eq_right (not_lt.mpr h.2.le)]

/-- The guard at `β x0` holds at `β x` for `x` near `x0` (strict inequalities of continuous
functions). -/
theorem regionGuard_eventually {X : Type*} [TopologicalSpace X] (P : Level1T.Params) (T : ℝ)
    (reg : Region) (β : X → Env.Bias) (hβ : Continuous β) (x0 : X)
    (h : regionGuard P T (β x0) reg) : ∀ᶠ x in 𝓝 x0, regionGuard P T (β x) reg := by
  have hcd : Continuous (fun x => (β x).vgs - Level1T.vt P T (β x).vsb) := by
    simp only [Env.Bias.vgs, Env.Bias.vsb, Level1T.vt]; fun_prop
  have hcv : Continuous (fun x => (β x).vds) := by simp only [Env.Bias.vds]; fun_prop
  cases reg with
  | cutoff =>
    filter_upwards [(isOpen_lt hcd continuous_const).mem_nhds h.1,
      (isOpen_lt (continuous_const (y := (0 : ℝ))) hcv).mem_nhds h.2] with x hx hx'
    exact ⟨hx, hx'⟩
  | triode =>
    filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) hcv).mem_nhds h.1,
      (isOpen_lt hcv hcd).mem_nhds h.2] with x hx hx'
    exact ⟨hx, hx'⟩
  | sat =>
    filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) hcd).mem_nhds h.1,
      (isOpen_lt hcd hcv).mem_nhds h.2] with x hx hx'
    exact ⟨hx, hx'⟩

/-- The full (swapped, piecewise) drain current equals the region polynomial near any point
where the guard holds strictly, for terminal voltages and device parameters depending on `x`,
the voltages continuously and the parameters with a fixed threshold `vt` (they may vary in
`lam`, e.g. a ranged `lambda0`). -/
theorem mosDrainCur_family_eventuallyEq {X : Type*} [TopologicalSpace X]
    (P : X → Level1T.Params) (pol : Pol) (reg : Region) (T : ℝ) (fd fg fs fb : X → ℝ)
    (hd : Continuous fd) (hg : Continuous fg) (hs : Continuous fs) (hb : Continuous fb) (x0 : X)
    (hvt : ∀ x, Level1T.vt (P x) T = Level1T.vt (P x0) T)
    (h : regionGuard (P x0) T (orientedBias pol (fd x0) (fg x0) (fs x0) (fb x0)) reg) :
    (fun x => mosDrainCur (P x) pol T (fd x) (fg x) (fs x) (fb x)) =ᶠ[𝓝 x0]
      fun x => regionDrainCur (P x) pol reg T (fd x) (fg x) (fs x) (fb x) := by
  set β : X → Env.Bias := fun x => orientedBias pol (fd x) (fg x) (fs x) (fb x) with hβdef
  have hβ : Continuous β := by
    simp only [hβdef, orientedBias]; fun_prop
  filter_upwards [regionGuard_eventually (P x0) T reg β hβ x0 h] with x hx
  have hx' := regionGuard_congr_vt (hvt x) hx
  have hv := hx.vds_pos
  simp only [hβdef, orientedBias, Env.Bias.vds] at hv hx'
  simp only [mosDrainCur, regionDrainCur, chanCur, orientedBias]
  rw [ite_eq_left (by linarith), device_id_of_guard _ _ _ _ hx']

/-- The full (swapped, piecewise) drain current equals the region polynomial near any point
where the guard holds strictly, for terminal voltages depending continuously on `x` (the
instance of `mosDrainCur_family_eventuallyEq` with fixed parameters). -/
theorem mosDrainCur_eventuallyEq {X : Type*} [TopologicalSpace X] (P : Level1T.Params)
    (pol : Pol) (reg : Region) (T : ℝ) (fd fg fs fb : X → ℝ) (hd : Continuous fd)
    (hg : Continuous fg) (hs : Continuous fs) (hb : Continuous fb) (x0 : X)
    (h : regionGuard P T (orientedBias pol (fd x0) (fg x0) (fs x0) (fb x0)) reg) :
    (fun x => mosDrainCur P pol T (fd x) (fg x) (fs x) (fb x)) =ᶠ[𝓝 x0]
      fun x => regionDrainCur P pol reg T (fd x) (fg x) (fs x) (fb x) :=
  mosDrainCur_family_eventuallyEq (fun _ => P) pol reg T fd fg fs fb hd hg hs hb x0
    (fun _ => rfl) h

/-! ## Tags, tagged residual, guards -/

/-- Whether an element is a MOS. -/
def isMos : Elem n r nx → Bool
  | .mos .. => true
  | _ => false

/-- One tag per element from one tag per MOS (in netlist order, as `LeafData.regions`): each
MOS takes the next tag (`cutoff` if the list has run out; the checker rejects such a leaf);
every other element gets the placeholder `cutoff`, which no definition reads. -/
def expandTags : List (Elem n r nx) → List Region → List Region
  | [], _ => []
  | e :: es, ts =>
      if isMos e then ts.headD .cutoff :: expandTags es ts.tail
      else .cutoff :: expandTags es ts

theorem length_expandTags : ∀ (es : List (Elem n r nx)) (ts : List Region),
    (expandTags es ts).length = es.length
  | [], _ => rfl
  | e :: es, ts => by
    unfold expandTags
    split <;> simp [length_expandTags]

/-- Element current with each MOS replaced by its tagged region polynomial. -/
noncomputable def elemOutTag (N : Netlist n r nx) (p : Params nx) (V : Node n r → ℝ)
    (i : Fin n) (reg : Region) : Elem n r nx → ℝ
  | .mos _ _ pol d g s b wl l =>
      let I := regionDrainCur (devParams N p pol wl l) pol reg p.T (V d) (V g) (V s) (V b)
      (if d = .free i then I else 0) - (if s = .free i then I else 0)
  | .res _ a b g =>
      (if a = .free i then (g : ℝ) * (V a - V b) else 0) +
      (if b = .free i then (g : ℝ) * (V b - V a) else 0)
  | .isrc _ a b val =>
      (if a = .free i then srcVal p val else 0) - (if b = .free i then srcVal p val else 0)
  | .cap .. => 0

/-- Guard of one element (MOS: the tagged region's strict guard; otherwise `True`). -/
def elemGuard (N : Netlist n r nx) (p : Params nx) (V : Node n r → ℝ) (reg : Region) :
    Elem n r nx → Prop
  | .mos _ _ pol d g s b wl l =>
      regionGuard (devParams N p pol wl l) p.T (orientedBias pol (V d) (V g) (V s) (V b)) reg
  | _ => True

/-- Residual with region polynomials (a polynomial map in `v` for fixed `p`); `regs` has one
tag per MOS in netlist order. -/
noncomputable def residualTag (N : Netlist n r nx) (p : Params nx) (regs : List Region)
    (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ((N.elems.zip (expandTags N.elems regs)).map
    (fun et => elemOutTag N p (volt N p v) i et.2 et.1)).sum

/-- Every MOS satisfies the strict guard of its tag (one tag per MOS in netlist order). -/
def Guards (N : Netlist n r nx) (p : Params nx) (regs : List Region) (v : Fin n → ℝ) : Prop :=
  ∀ et ∈ N.elems.zip (expandTags N.elems regs), elemGuard N p (volt N p v) et.2 et.1

theorem volt_continuous (N : Netlist n r nx) (p : Params nx) (a : Node n r) :
    Continuous (fun v : Fin n → ℝ => volt N p v a) := by
  cases a with
  | gnd => exact continuous_const
  | rail j => exact continuous_const
  | free i => exact continuous_apply i

/-- One element: strict guard ⇒ its current vector equals the tagged one near `x0`. -/
theorem elem_out_eventuallyEq (N : Netlist n r nx) (p : Params nx) (reg : Region)
    (e : Elem n r nx) (x0 : Fin n → ℝ) (hg : elemGuard N p (volt N p x0) reg e) :
    (fun x : Fin n → ℝ => fun i => elemOut N p (volt N p x) i e) =ᶠ[𝓝 x0]
      fun x => fun i => elemOutTag N p (volt N p x) i reg e := by
  cases e with
  | mos name model pol d g s b wl l =>
    have hI := mosDrainCur_eventuallyEq (devParams N p pol wl l) pol reg p.T
      (fun x => volt N p x d) (fun x => volt N p x g) (fun x => volt N p x s)
      (fun x => volt N p x b) (volt_continuous N p d) (volt_continuous N p g)
      (volt_continuous N p s) (volt_continuous N p b) x0 hg
    filter_upwards [hI] with x hx
    funext i
    simp only [elemOut, elemOutTag]
    rw [hx]
  | res => exact Eventually.of_forall fun _ => rfl
  | isrc => exact Eventually.of_forall fun _ => rfl
  | cap => exact Eventually.of_forall fun _ => rfl

theorem list_out_eventuallyEq (N : Netlist n r nx) (p : Params nx) (x0 : Fin n → ℝ) :
    ∀ (l : List (Elem n r nx)) (tags : List Region), tags.length = l.length →
      (∀ et ∈ l.zip tags, elemGuard N p (volt N p x0) et.2 et.1) →
      (fun x : Fin n → ℝ => fun i => (l.map (fun e => elemOut N p (volt N p x) i e)).sum)
        =ᶠ[𝓝 x0] fun x => fun i =>
          ((l.zip tags).map (fun et => elemOutTag N p (volt N p x) i et.2 et.1)).sum
  | [], _, _, _ => Eventually.of_forall fun _ => by funext i; simp
  | _ :: _, [], hlen, _ => by simp at hlen
  | e :: l, t :: ts, hlen, hg => by
    have h1 := elem_out_eventuallyEq N p t e x0 (hg (e, t) (by simp))
    have h2 := list_out_eventuallyEq N p x0 l ts (by simpa using hlen)
      (fun et het => hg et (by simp [het]))
    filter_upwards [h1, h2] with x hx1 hx2
    funext i
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [congrFun hx1 i, congrFun hx2 i]

/-- Strict guards at `x` ⇒ the true residual equals the region-polynomial residual near `x`. -/
theorem residual_eventuallyEq (N : Netlist n r nx) (p : Params nx) (regs : List Region)
    (x : Fin n → ℝ) (hg : Guards N p regs x) :
    residual N p =ᶠ[𝓝 x] residualTag N p regs :=
  list_out_eventuallyEq N p x N.elems (expandTags N.elems regs)
    (length_expandTags N.elems regs) hg

/-- The region-polynomial residual is differentiable everywhere (it is a polynomial). -/
theorem residualTag_differentiable (N : Netlist n r nx) (p : Params nx) (regs : List Region) :
    Differentiable ℝ (residualTag N p regs) := by
  have hv : ∀ a : Node n r, Differentiable ℝ (fun x : Fin n → ℝ => volt N p x a) := fun a => by
    cases a with
    | gnd => exact differentiable_const _
    | rail j => exact differentiable_const _
    | free i => exact differentiable_apply i
  have he : ∀ (e : Elem n r nx) (reg : Region),
      Differentiable ℝ (fun x : Fin n → ℝ => fun i => elemOutTag N p (volt N p x) i reg e) := by
    intro e reg
    rw [differentiable_pi]
    intro i
    cases e with
    | mos name model pol d g s b wl l =>
      have hI : Differentiable ℝ (fun x : Fin n → ℝ => regionDrainCur (devParams N p pol wl l)
          pol reg p.T (volt N p x d) (volt N p x g) (volt N p x s) (volt N p x b)) := by
        have := hv d; have := hv g; have := hv s; have := hv b
        cases reg <;>
          simp only [regionDrainCur, regionId, orientedBias, Level1T.satId, Level1T.kT,
            Level1T.vt, Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb] <;> fun_prop
      simp only [elemOutTag]
      by_cases h1 : d = .free i <;> by_cases h2 : s = .free i <;>
        (try simp only [h1, h2] at hI) <;> simp only [h1, h2, ↓reduceIte] <;> fun_prop
    | res name a b g =>
      have ha := hv a; have hb := hv b
      simp only [elemOutTag]
      by_cases h1 : a = .free i <;> by_cases h2 : b = .free i <;>
        (try simp only [h1, h2] at ha hb) <;> simp only [h1, h2, ↓reduceIte] <;> fun_prop
    | isrc => exact differentiable_const _
    | cap => exact differentiable_const _
  have hl : ∀ lp : List (Elem n r nx × Region), Differentiable ℝ
      (fun x : Fin n → ℝ => fun i =>
        (lp.map (fun et => elemOutTag N p (volt N p x) i et.2 et.1)).sum) := by
    intro lp
    induction lp with
    | nil => simp
    | cons et lp ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (he et.1 et.2).add ih
  exact hl (N.elems.zip (expandTags N.elems regs))

/-- Consequence used by the leaf theorem: where the guards hold strictly the true residual has
the region polynomial's derivative. -/
theorem residual_hasFDerivAt (N : Netlist n r nx) (p : Params nx) (regs : List Region)
    (x : Fin n → ℝ) (hg : Guards N p regs x) :
    HasFDerivAt (residual N p) (fderiv ℝ (residualTag N p regs) x) x :=
  ((residualTag_differentiable N p regs x).hasFDerivAt).congr_of_eventuallyEq
    (residual_eventuallyEq N p regs x hg)

/-! ## Temperature: `theta` as a bounded symbol -/

/-- For `T` in the leaf's temperature interval, `theta T0 T` lies in the certified interval
`[thLo, thHi]` (side conditions are rational and checked by the checker). -/
theorem theta_mem_leaf {T0 Tlo Thi thLo thHi T : ℝ} (h0 : 0 < T0) (hlo : 0 < Tlo)
    (hT : Tlo ≤ T ∧ T ≤ Thi) (pLo : 0 ≤ thLo) (pHi : 0 ≤ thHi)
    (cLo : thLo * thLo * Thi ^ 3 ≤ T0 ^ 3) (cHi : T0 ^ 3 ≤ thHi * thHi * Tlo ^ 3) :
    thLo ≤ Temp.theta T0 T ∧ Temp.theta T0 T ≤ thHi :=
  Temp.theta_bounds h0 hlo hT pLo pHi cLo cHi

/-- The form the device contract consumes: `kT = k0·theta` lies in `[k0·thLo, k0·thHi]`. -/
theorem kT_mem_leaf (P : Level1T.Params) {Tlo Thi thLo thHi T : ℝ} (hk : 0 ≤ P.k0)
    (h0 : 0 < P.T0) (hlo : 0 < Tlo) (hT : Tlo ≤ T ∧ T ≤ Thi) (pLo : 0 ≤ thLo) (pHi : 0 ≤ thHi)
    (cLo : thLo * thLo * Thi ^ 3 ≤ P.T0 ^ 3) (cHi : P.T0 ^ 3 ≤ thHi * thHi * Tlo ^ 3) :
    P.k0 * thLo ≤ Level1T.kT P T ∧ Level1T.kT P T ≤ P.k0 * thHi := by
  obtain ⟨h1, h2⟩ := theta_mem_leaf h0 hlo hT pLo pHi cLo cHi
  exact ⟨mul_le_mul_of_nonneg_left h1 hk, mul_le_mul_of_nonneg_left h2 hk⟩

end Net
