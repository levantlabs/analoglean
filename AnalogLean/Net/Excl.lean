import Mathlib
import AnalogLean.Net.States
import AnalogLean.Net.LeafCore
import AnalogLean.Net.Theorems
import AnalogLean.Net.Mono
import AnalogLean.Net.Dev.Semantics

/-!
# Exclusion-tree contract for `AllStates`

Abstract, no checker:
1. `XTree`: a binary split tree over a box of offsets `y` (node voltages `c + y`); `XTree.cover`
   (every point of the root box lies in a leaf box) and `XTree.good` (if every leaf certifies
   "every solution in my box is good", every solution in the root box is good).
2. Leaf certificates: `not_sol_of_row` (a KCL row whose value is non-zero over the box excludes
   it; the checker shows this from device enclosures, `Mono.chanCur_le_corner`).
3. `allStates_of_regions`, `allStatesOff_of_regions`: `AllStates` from named regions (at most
   one solution each, existence, inside their window) and a cover of the search box.
4. Uniqueness in a wide region without a self-map: route A, `unique_of_contraction` (tagged
   derivative, as in `leaf_core`); route B, `unique_of_slope` (slope matrix, no derivative).
5. Glue to the existing DC leaves and to absolute voltages: `Reg` (a tube around a centre),
   `exists_in_reg_of_leaf` (existence from `leaf_unique_in_tube`), `inBox_of_reg`,
   `inR_of_inBox`, `reg_of_inR`, `one_in_reg`, `cover_of_tree`.
-/

namespace Net.Excl

open Net NetCheck Metric Matrix

variable {n r nx : ℕ}

/-! ## 1. Split trees over real boxes -/

/-- `y` lies in the real box `[lo, hi]`. -/
def InR (lo hi y : Fin n → ℝ) : Prop := ∀ i, lo i ≤ y i ∧ y i ≤ hi i

/-- A split tree: leaves carry a tag; a split at node `j`, value `c` gives the halves
`y j ≤ c` (left) and `c ≤ y j` (right). -/
inductive XTree (α : Type) (n : ℕ) where
  | leaf (a : α)
  | split (j : Fin n) (c : ℝ) (l r : XTree α n)

/-- Every leaf box `[lo', hi']` with tag `a` satisfies `P lo' hi' a`. -/
def XTree.Holds {α : Type} (P : (Fin n → ℝ) → (Fin n → ℝ) → α → Prop) :
    XTree α n → (Fin n → ℝ) → (Fin n → ℝ) → Prop
  | .leaf a, lo, hi => P lo hi a
  | .split j c l r, lo, hi =>
      lo j ≤ c ∧ c ≤ hi j ∧
        l.Holds P lo (Function.update hi j c) ∧ r.Holds P (Function.update lo j c) hi

theorem XTree.cover {α : Type} (P : (Fin n → ℝ) → (Fin n → ℝ) → α → Prop) :
    ∀ (t : XTree α n) (lo hi : Fin n → ℝ), t.Holds P lo hi → ∀ y, InR lo hi y →
      ∃ lo' hi' a, InR lo' hi' y ∧ P lo' hi' a
  | .leaf a, lo, hi, h, _, hy => ⟨lo, hi, a, hy, h⟩
  | .split j c l r, lo, hi, h, y, hy => by
      by_cases hc : y j ≤ c
      · refine XTree.cover P l lo _ h.2.2.1 y fun i => ?_
        by_cases hij : i = j
        · subst hij
          exact ⟨(hy i).1, by rw [Function.update_self]; exact hc⟩
        · exact ⟨(hy i).1, by rw [Function.update_of_ne hij]; exact (hy i).2⟩
      · rw [not_le] at hc
        refine XTree.cover P r _ hi h.2.2.2 y fun i => ?_
        by_cases hij : i = j
        · subst hij
          exact ⟨by rw [Function.update_self]; exact hc.le, (hy i).2⟩
        · exact ⟨by rw [Function.update_of_ne hij]; exact (hy i).1, (hy i).2⟩

/-- If every leaf certifies "every solution in my box is good", so does the root box. -/
theorem XTree.good {α : Type} {Sol Good : (Fin n → ℝ) → Prop}
    (P : (Fin n → ℝ) → (Fin n → ℝ) → α → Prop)
    (hP : ∀ lo hi a, P lo hi a → ∀ y, InR lo hi y → Sol y → Good y)
    (t : XTree α n) (lo hi : Fin n → ℝ) (ht : t.Holds P lo hi) :
    ∀ y, InR lo hi y → Sol y → Good y := by
  intro y hy hs
  obtain ⟨lo', hi', a, hy', ha⟩ := t.cover P lo hi ht y hy
  exact hP lo' hi' a ha y hy' hs

/-! ## 2. Exclusion leaves -/

/-- `not_sol_of_row` under a device model `Md`. -/
theorem not_sol_of_rowM {Md : DevModel} {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ}
    (i : Fin n) (h : 0 < residualM Md N p v i ∨ residualM Md N p v i < 0) :
    ¬ IsDCSolutionM Md N p v := by
  intro hs
  have := congrFun ((isDCSolutionM_iff Md N p v).1 hs) i
  simp only [Pi.zero_apply] at this
  rcases h with h | h <;> linarith

/-- A KCL row that is non-zero rules out a DC solution. -/
theorem not_sol_of_row {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ} (i : Fin n)
    (h : 0 < residual N p v i ∨ residual N p v i < 0) : ¬ IsDCSolution N p v :=
  not_sol_of_rowM (Md := level1tModel) i h

/-- `residual_le` under a device model `Md`. -/
theorem residual_leM {Md : DevModel} {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ}
    (i : Fin n) (hiE : Elem n r nx → ℝ)
    (h : ∀ e ∈ N.elems, elemOutM Md N p (volt N p v) i e ≤ hiE e) :
    residualM Md N p v i ≤ (N.elems.map hiE).sum :=
  List.sum_le_sum h

/-- `le_residual` under a device model `Md`. -/
theorem le_residualM {Md : DevModel} {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ}
    (i : Fin n) (loE : Elem n r nx → ℝ)
    (h : ∀ e ∈ N.elems, loE e ≤ elemOutM Md N p (volt N p v) i e) :
    (N.elems.map loE).sum ≤ residualM Md N p v i :=
  List.sum_le_sum h

/-- Row enclosure from element enclosures: if every element's outflow at node `i` is at most
`hiE e`, the residual row is at most their sum (similarly from below). -/
theorem residual_le {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ} (i : Fin n)
    (hiE : Elem n r nx → ℝ) (h : ∀ e ∈ N.elems, elemOut N p (volt N p v) i e ≤ hiE e) :
    residual N p v i ≤ (N.elems.map hiE).sum :=
  residual_leM (Md := level1tModel) i hiE h

theorem le_residual {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ} (i : Fin n)
    (loE : Elem n r nx → ℝ) (h : ∀ e ∈ N.elems, loE e ≤ elemOut N p (volt N p v) i e) :
    (N.elems.map loE).sum ≤ residual N p v i :=
  le_residualM (Md := level1tModel) i loE h

/-! ## 3. Assembly -/

/-- Two different windows of an apart list share no solution (index form). -/
theorem idx_eq {W : List (Fin n → Interval)} (hW : W.Pairwise BoxApart) {a b : Fin W.length}
    {v : Fin n → ℝ} (ha : InBox W[a] v) (hb : InBox W[b] v) : a = b :=
  Fin.ext (eq_of_inBox_getElem hW a.isLt b.isLt ha hb)

/-- `AllStates` from named regions. For each parameter point: region `k` lies in window `k`,
holds a solution, holds at most one, and every solution in the search box lies in some region
(the exclusion tree, `XTree.good`). -/
theorem allStates_of_regions (N : Netlist n r nx) (R : Ranges nx) (B : Fin n → Interval)
    (W : List (Fin n → Interval)) (hdisj : W.Pairwise BoxApart) (hsub : ∀ w ∈ W, BoxSub w B)
    (hne : ∃ p : Params nx, p.In R) (hBne : ∀ i, (B i).lo ≤ (B i).hi)
    (Reg : Params nx → Fin W.length → Set (Fin n → ℝ))
    (hreg : ∀ p, p.In R → ∀ k, ∀ v ∈ Reg p k, InBox W[k] v)
    (hex : ∀ p, p.In R → ∀ k, ∃ v ∈ Reg p k, IsDCSolution N p v)
    (hone : ∀ p, p.In R → ∀ k, ∀ v ∈ Reg p k, ∀ v' ∈ Reg p k,
      IsDCSolution N p v → IsDCSolution N p v' → v' = v)
    (hcov : ∀ p, p.In R → ∀ v, InBox B v → IsDCSolution N p v → ∃ k, v ∈ Reg p k) :
    AllStates N R B W := by
  refine ⟨hdisj, hsub, hne, hBne, fun p hp => ⟨fun v hvB hvs => ?_, fun w hw => ?_⟩⟩
  · obtain ⟨k, hk⟩ := hcov p hp v hvB hvs
    exact ⟨W[k], List.getElem_mem k.isLt, hreg p hp k v hk⟩
  · obtain ⟨k0, hk0, hwk⟩ := List.mem_iff_getElem.1 hw
    let k : Fin W.length := ⟨k0, hk0⟩
    have hwk' : W[k] = w := hwk
    subst hwk'
    obtain ⟨v, hv, hvs⟩ := hex p hp k
    refine ⟨v, ⟨hreg p hp k v hv, hvs⟩, ?_⟩
    rintro v' ⟨hv'w, hv's⟩
    obtain ⟨j, hj⟩ := hcov p hp v' (InBox.mono (hsub _ hw) hv'w) hv's
    have hjk : j = k := idx_eq hdisj (hreg p hp j v' hj) hv'w
    subst hjk
    exact hone p hp _ v hv v' hj hvs hv's

/-- `AllStatesOff` from named regions. The cover may also end in "off"; an off solution must lie
outside every window (the checker tags "off" only on boxes apart from every window), so each
window still holds exactly one solution. -/
theorem allStatesOff_of_regions (N : Netlist n r nx) (R : Ranges nx) (B : Fin n → Interval)
    (W : List (Fin n → Interval)) (ε : ℝ) (hε : 0 < ε) (hdisj : W.Pairwise BoxApart)
    (hsub : ∀ w ∈ W, BoxSub w B) (hne : ∃ p : Params nx, p.In R)
    (hBne : ∀ i, (B i).lo ≤ (B i).hi)
    (Reg : Params nx → Fin W.length → Set (Fin n → ℝ))
    (hreg : ∀ p, p.In R → ∀ k, ∀ v ∈ Reg p k, InBox W[k] v)
    (hex : ∀ p, p.In R → ∀ k, ∃ v ∈ Reg p k, IsDCSolution N p v)
    (hone : ∀ p, p.In R → ∀ k, ∀ v ∈ Reg p k, ∀ v' ∈ Reg p k,
      IsDCSolution N p v → IsDCSolution N p v' → v' = v)
    (hcov : ∀ p, p.In R → ∀ v, InBox B v → IsDCSolution N p v →
      (∃ k, v ∈ Reg p k) ∨ (OffAt N p ε v ∧ ∀ w ∈ W, ¬ InBox w v)) :
    AllStatesOff N R B W ε := by
  refine ⟨hε, hdisj, hsub, hne, hBne, fun p hp => ⟨fun v hvB hvs => ?_, fun w hw => ?_⟩⟩
  · rcases hcov p hp v hvB hvs with ⟨k, hk⟩ | ⟨hoff, _⟩
    · exact Or.inl ⟨W[k], List.getElem_mem k.isLt, hreg p hp k v hk⟩
    · exact Or.inr hoff
  · obtain ⟨k0, hk0, hwk⟩ := List.mem_iff_getElem.1 hw
    let k : Fin W.length := ⟨k0, hk0⟩
    have hwk' : W[k] = w := hwk
    subst hwk'
    obtain ⟨v, hv, hvs⟩ := hex p hp k
    refine ⟨v, ⟨hreg p hp k v hv, hvs⟩, ?_⟩
    rintro v' ⟨hv'w, hv's⟩
    rcases hcov p hp v' (InBox.mono (hsub _ hw) hv'w) hv's with ⟨j, hj⟩ | ⟨_, hout⟩
    · have hjk : j = k := idx_eq hdisj (hreg p hp j v' hj) hv'w
      subst hjk
      exact hone p hp _ v hv v' hj hvs hv's
    · exact absurd hv'w (hout _ hw)

/-! ## 4. At most one solution in a wide tube (no self-map) -/

/-- Route A: the tagged derivative `J` exists on the whole tube (region guards hold there) and
`|I − C·J| ≤ B` with `B·w ≤ q·w`, `q < 1`. Then the Newton map is a contraction on the tube, so
`G` has at most one zero there. Same hypotheses as `leaf_core` minus the self-map test. -/
theorem unique_of_contraction (G : (Fin n → ℝ) → (Fin n → ℝ)) (C B : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (q : ℝ) (hq : q < 1)
    (J : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (hJ : ∀ y ∈ tube w, HasFDerivAt G (J y) y)
    (hB : ∀ y ∈ tube w, ∀ i k,
      |(if i = k then 1 else 0) - (C *ᵥ J y (Pi.single k 1)) i| ≤ B i k)
    (hBq : ∀ i, (B *ᵥ w) i ≤ q * w i) :
    ∀ y ∈ tube w, ∀ y' ∈ tube w, G y = 0 → G y' = 0 → y' = y := by
  intro y hy y' hy' h0 h0'
  set q' := max q 0 with hq'def
  have hq'0 : 0 ≤ q' := le_max_right _ _
  have hq'1 : q' < 1 := max_lt hq zero_lt_one
  have hBq' : ∀ i, (B *ᵥ w) i ≤ q' * w i := fun i =>
    (hBq i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw i).le)
  set z : Fin n → ℝ := fun i => y i / w i with hzdef
  set z' : Fin n → ℝ := fun i => y' i / w i with hz'def
  have hz := (mem_tube_iff w hw y).1 hy
  have hz' := (mem_tube_iff w hw y').1 hy'
  have hwz : w * z = y := by
    funext i; simp only [Pi.mul_apply, hzdef]; field_simp [(hw i).ne']
  have hwz' : w * z' = y' := by
    funext i; simp only [Pi.mul_apply, hz'def]; field_simp [(hw i).ne']
  have hrow := newton_row_lipschitz G C B w hw J hJ hB
  have hn0 : 0 ≤ ‖z' - z‖ := norm_nonneg _
  have key : ‖z' - z‖ ≤ q' * ‖z' - z‖ := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hq'0 hn0)]
    intro i
    have h1 := hrow i z z' hz hz'
    simp only [hwz, hwz', h0, h0', Matrix.mulVec_zero, sub_zero] at h1
    have hzi : |z' i - z i| * w i = |y' i - y i| := by
      simp only [hzdef, hz'def]
      rw [← sub_div, abs_div, abs_of_pos (hw i), div_mul_cancel₀ _ (hw i).ne']
    have h2 : |z' i - z i| * w i ≤ (q' * ‖z' - z‖) * w i := by
      rw [hzi]
      refine h1.trans ?_
      calc (B *ᵥ w) i * ‖z' - z‖ ≤ (q' * w i) * ‖z' - z‖ :=
            mul_le_mul_of_nonneg_right (hBq' i) hn0
        _ = (q' * ‖z' - z‖) * w i := by ring
    rw [Real.norm_eq_abs, Pi.sub_apply]
    exact le_of_mul_le_mul_right h2 (hw i)
  have hn : ‖z' - z‖ ≤ 0 := by nlinarith
  have hzz : z' = z := sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hn hn0))
  rw [← hwz, ← hwz', hzz]

/-- Kernel lemma (the argument inside `C_injective`, for any matrix `A` in place of `C·J`):
`|I − A| ≤ B`, `B·w ≤ q·w`, `q < 1` ⇒ `A v = 0 → v = 0`. -/
theorem ker_trivial (A B : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (q : ℝ) (hq : q < 1) (hB : ∀ i k, |(1 - A) i k| ≤ B i k)
    (hBq : ∀ i, (B *ᵥ w) i ≤ q * w i) (v : Fin n → ℝ) (hv : A *ᵥ v = 0) : v = 0 := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · funext i; exact (IsEmpty.false i).elim
  obtain ⟨i0, hi0⟩ := Finite.exists_max (fun i => |v i| / w i)
  set μ := |v i0| / w i0
  have hμ0 : 0 ≤ μ := div_nonneg (abs_nonneg _) (hw i0).le
  have hvk : ∀ k, |v k| ≤ μ * w k := fun k => by
    have := hi0 k; rwa [div_le_iff₀ (hw k)] at this
  have hfix : v = (1 - A) *ᵥ v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_zero]
  have hrow : |v i0| ≤ q * μ * w i0 := by
    calc |v i0| = |∑ k, (1 - A) i0 k * v k| := by
            conv_lhs => rw [hfix]
            rfl
      _ ≤ ∑ k, |(1 - A) i0 k| * |v k| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            simp [abs_mul]
      _ ≤ ∑ k, B i0 k * (μ * w k) := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact mul_le_mul (hB i0 k) (hvk k) (abs_nonneg _)
              ((abs_nonneg _).trans (hB i0 k))
      _ = μ * (B *ᵥ w) i0 := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ μ * (q * w i0) := mul_le_mul_of_nonneg_left (hBq i0) hμ0
      _ = q * μ * w i0 := by ring
  have hμ : μ ≤ q * μ := by
    show |v i0| / w i0 ≤ q * μ
    rw [div_le_iff₀ (hw i0)]; exact hrow
  have hμz : μ = 0 := by nlinarith
  funext k
  have := hvk k
  rw [hμz, zero_mul] at this
  exact abs_nonpos_iff.mp this

/-- Route B: a slope matrix `S y y'` with `G y' − G y = S y y' · (y' − y)` on the tube (no
derivative, no region tags) and `|I − C·S| ≤ B`, `B·w ≤ q·w`, `q < 1`: at most one zero. The
slope matrix comes from one-terminal difference quotients of the device currents (`Slope.ChanSlope`)
by changing one node at a time along the box. -/
theorem unique_of_slope (G : (Fin n → ℝ) → (Fin n → ℝ)) (C B : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (q : ℝ) (hq : q < 1)
    (hBq : ∀ i, (B *ᵥ w) i ≤ q * w i)
    (S : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ y ∈ tube w, ∀ y' ∈ tube w, G y' - G y = S y y' *ᵥ (y' - y))
    (hSB : ∀ y ∈ tube w, ∀ y' ∈ tube w, ∀ i k, |(1 - C * S y y') i k| ≤ B i k) :
    ∀ y ∈ tube w, ∀ y' ∈ tube w, G y = 0 → G y' = 0 → y' = y := by
  intro y hy y' hy' h0 h0'
  have hv : (C * S y y') *ᵥ (y' - y) = 0 := by
    rw [← Matrix.mulVec_mulVec, ← hS y hy y' hy', h0, h0', sub_self, Matrix.mulVec_zero]
  exact sub_eq_zero.1 (ker_trivial _ B w hw q hq (hSB y hy y' hy') hBq _ hv)

/-! ## 5. Glue: tubes around centres, absolute voltages, existing DC leaves -/

/-- The region "within `w` of the centre `c`", node by node. -/
def Reg (c w : Fin n → ℝ) : Set (Fin n → ℝ) := {v | v - c ∈ tube w}

/-- Existence in a wide region from an existing DC leaf with the same centre and a smaller tube
(`leaf_unique_in_tube`). This discharges `hex` of `allStates_of_regions`. -/
theorem exists_in_reg_of_leaf (N : Netlist n r nx) (Sp : Spec n) (Bx : Box (7 + nx))
    (L : LeafCert n nx) (h : LeafSem N Sp Bx L) (w : Fin n → ℝ) (hw : ∀ i, L.w i ≤ w i)
    (p : Params nx) (hp : Bx.Mem p.toVec) :
    ∃ v ∈ Reg (L.centre N.T0 p) w, IsDCSolution N p v := by
  obtain ⟨y, hy, hsol, -, -⟩ := leaf_unique_in_tube N Sp Bx L h p hp
  refine ⟨L.centre N.T0 p + y, fun i => ?_, hsol⟩
  simp only [Pi.sub_apply, Pi.add_apply, add_sub_cancel_left]
  exact (hy i).trans (hw i)

/-- A region whose box lies in a window lies in it. This discharges `hreg`. -/
theorem inBox_of_reg {W : Fin n → Interval} {c w v : Fin n → ℝ}
    (hW : ∀ i, (((W i).lo : ℚ) : ℝ) ≤ c i - w i ∧ c i + w i ≤ (((W i).hi : ℚ) : ℝ))
    (hv : v ∈ Reg c w) : InBox W v := by
  intro i
  have h := hv i
  simp only [Pi.sub_apply, abs_le] at h
  obtain ⟨h1, h2⟩ := hW i
  unfold InI
  constructor <;> linarith [h.1, h.2]

/-- The search box as a real box. -/
theorem inR_of_inBox {B : Fin n → Interval} {v : Fin n → ℝ} (h : InBox B v) :
    InR (fun i => (((B i).lo : ℚ) : ℝ)) (fun i => (((B i).hi : ℚ) : ℝ)) v := by
  intro i
  obtain ⟨h1, h2⟩ := h i
  exact ⟨h1, h2⟩

/-- A node box inside the certain core `[c − w, c + w]` lies in the region. This is the leaf
predicate of the tag "inside k" (the checker shows the core bounds for every `p` of the leaf
from the hull of the centre). -/
theorem reg_of_inR {lo hi c w v : Fin n → ℝ} (hv : InR lo hi v)
    (hc : ∀ i, c i - w i ≤ lo i ∧ hi i ≤ c i + w i) : v ∈ Reg c w := fun i => by
  obtain ⟨h1, h2⟩ := hv i
  obtain ⟨c1, c2⟩ := hc i
  simp only [Pi.sub_apply, abs_le]
  constructor <;> linarith

/-- `one_in_reg` under a device model `Md`. -/
theorem one_in_regM (Md : DevModel) (N : Netlist n r nx) (p : Params nx) (c w : Fin n → ℝ)
    (h : ∀ y ∈ tube w, ∀ y' ∈ tube w, residualM Md N p (c + y) = 0 →
      residualM Md N p (c + y') = 0 → y' = y) :
    ∀ v ∈ Reg c w, ∀ v' ∈ Reg c w, IsDCSolutionM Md N p v → IsDCSolutionM Md N p v' →
      v' = v := by
  intro v hv v' hv' hs hs'
  have e : ∀ u, c + (u - c) = u := fun u => by abel
  have := h (v - c) hv (v' - c) hv' (by rw [e]; exact (isDCSolutionM_iff _ _ _ _).1 hs)
    (by rw [e]; exact (isDCSolutionM_iff _ _ _ _).1 hs')
  simpa using this

/-- At most one solution in a region, from a uniqueness statement in tube coordinates
(`unique_of_contraction` or `Slope.unique_of_slope_box` for `G y = residual (c + y)`). This
discharges `hone`. -/
theorem one_in_reg (N : Netlist n r nx) (p : Params nx) (c w : Fin n → ℝ)
    (h : ∀ y ∈ tube w, ∀ y' ∈ tube w, residual N p (c + y) = 0 → residual N p (c + y') = 0 →
      y' = y) :
    ∀ v ∈ Reg c w, ∀ v' ∈ Reg c w, IsDCSolution N p v → IsDCSolution N p v' → v' = v :=
  one_in_regM level1tModel N p c w h

/-- `cover_of_tree` under a device model `Md`. -/
theorem cover_of_treeM {α : Type} (Md : DevModel) (N : Netlist n r nx) (p : Params nx)
    (B : Fin n → Interval) (Good : (Fin n → ℝ) → Prop)
    (P : (Fin n → ℝ) → (Fin n → ℝ) → α → Prop)
    (hP : ∀ lo hi a, P lo hi a → ∀ v, InR lo hi v → IsDCSolutionM Md N p v → Good v)
    (t : XTree α n)
    (ht : t.Holds P (fun i => (((B i).lo : ℚ) : ℝ)) (fun i => (((B i).hi : ℚ) : ℝ))) :
    ∀ v, InBox B v → IsDCSolutionM Md N p v → Good v := fun v hv hs =>
  XTree.good P hP t _ _ ht v (inR_of_inBox hv) hs

/-- Cover of the search box from a node tree whose leaves certify "every solution here is
good". This discharges `hcov` (with `Good v := ∃ k, v ∈ Reg p k`, or the off variant). -/
theorem cover_of_tree {α : Type} (N : Netlist n r nx) (p : Params nx) (B : Fin n → Interval)
    (Good : (Fin n → ℝ) → Prop) (P : (Fin n → ℝ) → (Fin n → ℝ) → α → Prop)
    (hP : ∀ lo hi a, P lo hi a → ∀ v, InR lo hi v → IsDCSolution N p v → Good v)
    (t : XTree α n)
    (ht : t.Holds P (fun i => (((B i).lo : ℚ) : ℝ)) (fun i => (((B i).hi : ℚ) : ℝ))) :
    ∀ v, InBox B v → IsDCSolution N p v → Good v :=
  cover_of_treeM level1tModel N p B Good P hP t ht

end Net.Excl
