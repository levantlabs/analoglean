import Mathlib
import AnalogLean.Net.StatesLeaf
import AnalogLean.Net.Dev.StatesSem

/-!
# What a passing states leaf means, v2 (spec §14.14, slope existence)

Each state `k` of a parameter leaf has a constant centre `c k` and half-widths `w k`; for every
parameter point of the leaf the box `c k ± w k` holds exactly one DC solution (no DC leaf, no
`LeafSem`). Windows and the node tree are as in v1 (`StatesLeaf`).
-/

namespace Net.StatesLeaf

open Net Net.Excl NetCheck

variable {n r nx : ℕ}

/-- Certificate of one leaf, v2, in real numbers. -/
structure StatesCert2 (n m : ℕ) where
  /-- Centre of each state (constant over the leaf). -/
  c : Fin m → Fin n → ℝ
  /-- Half-widths of each state's box. -/
  w : Fin m → Fin n → ℝ
  /-- Node tree over the search box. -/
  tree : Excl.XTree (Tag n m) n

/-- What a tag says about the node box `[lo, hi]`, v2. -/
def TagOK2 (N : Netlist n r nx) (p : Params nx) {m : ℕ} (D : StatesCert2 n m)
    (lo hi : Fin n → ℝ) : Tag n m → Prop
  | .excl i => ∀ v, InR lo hi v → residual N p v i ≠ 0
  | .inside k => ∀ i, D.c k i - D.w k i ≤ lo i ∧ hi i ≤ D.c k i + D.w k i
  | .off => False

/-- `TagOK2` under a device model `Md`. -/
def TagOK2M (Md : DevModel) (N : Netlist n r nx) (p : Params nx) {m : ℕ} (D : StatesCert2 n m)
    (lo hi : Fin n → ℝ) : Tag n m → Prop
  | .excl i => ∀ v, InR lo hi v → residualM Md N p v i ≠ 0
  | .inside k => ∀ i, D.c k i - D.w k i ≤ lo i ∧ hi i ≤ D.c k i + D.w k i
  | .off => False

theorem tagOK2M_level1t (N : Netlist n r nx) (p : Params nx) {m : ℕ} (D : StatesCert2 n m)
    (lo hi : Fin n → ℝ) (t : Tag n m) : TagOK2M level1tModel N p D lo hi t ↔ TagOK2 N p D lo hi t := by
  cases t <;> exact Iff.rfl

/-- **What a passing v2 states leaf means.** For every `p` in the leaf's parameter box: each
state's box holds exactly one DC solution and lies in its window, and the node tree's leaves are
all excluded or inside a state's box. -/
def StatesLeafSem2 (N : Netlist n r nx) (Bx : Box (7 + nx)) (B : Fin n → Interval)
    (W : List (Fin n → Interval)) (D : StatesCert2 n W.length) : Prop :=
  ∀ p : Params nx, Bx.Mem p.toVec →
    (∀ k, ∃! y, y ∈ tube (D.w k) ∧ residual N p (D.c k + y) = 0) ∧
    (∀ k i, (((W[k] i).lo : ℚ) : ℝ) ≤ D.c k i - D.w k i ∧
      D.c k i + D.w k i ≤ (((W[k] i).hi : ℚ) : ℝ)) ∧
    D.tree.Holds (fun lo hi t => TagOK2 N p D lo hi t)
      (fun i => (((B i).lo : ℚ) : ℝ)) (fun i => (((B i).hi : ℚ) : ℝ))

/-- `StatesLeafSem2` under a device model `Md`. -/
def StatesLeafSem2M (Md : DevModel) (N : Netlist n r nx) (Bx : Box (7 + nx))
    (B : Fin n → Interval) (W : List (Fin n → Interval)) (D : StatesCert2 n W.length) : Prop :=
  ∀ p : Params nx, Bx.Mem p.toVec →
    (∀ k, ∃! y, y ∈ tube (D.w k) ∧ residualM Md N p (D.c k + y) = 0) ∧
    (∀ k i, (((W[k] i).lo : ℚ) : ℝ) ≤ D.c k i - D.w k i ∧
      D.c k i + D.w k i ≤ (((W[k] i).hi : ℚ) : ℝ)) ∧
    D.tree.Holds (fun lo hi t => TagOK2M Md N p D lo hi t)
      (fun i => (((B i).lo : ℚ) : ℝ)) (fun i => (((B i).hi : ℚ) : ℝ))

theorem statesLeafSem2M_level1t (N : Netlist n r nx) (Bx : Box (7 + nx))
    (B : Fin n → Interval) (W : List (Fin n → Interval)) (D : StatesCert2 n W.length) :
    StatesLeafSem2M level1tModel N Bx B W D ↔ StatesLeafSem2 N Bx B W D := Iff.rfl

/-- **One parameter point of a passing v2 leaf**, under a device model `Md`: the per-point part
of the all-states statement (every DC solution in the search box lies in a window, every window
holds exactly one). -/
theorem point_of_leaf2M (Md : DevModel) (N : Netlist n r nx) (Bx : Box (7 + nx))
    (B : Fin n → Interval) (W : List (Fin n → Interval)) (hdisj : W.Pairwise BoxApart)
    (hsub : ∀ w ∈ W, BoxSub w B) (D : StatesCert2 n W.length)
    (hL : StatesLeafSem2M Md N Bx B W D) (p : Params nx) (hpx : Bx.Mem p.toVec) :
    (∀ v, InBox B v → IsDCSolutionM Md N p v → ∃ w ∈ W, InBox w v) ∧
      (∀ w ∈ W, ∃! v, InBox w v ∧ IsDCSolutionM Md N p v) := by
  obtain ⟨hex1, hwin, htree⟩ := hL p hpx
  let Reg : Fin W.length → Set (Fin n → ℝ) := fun k => Excl.Reg (D.c k) (D.w k)
  have hP : ∀ lo hi t, TagOK2M Md N p D lo hi t → ∀ v, InR lo hi v → IsDCSolutionM Md N p v →
      ∃ k, v ∈ Reg k := by
    intro lo hi t ht v hv hs
    cases t with
    | excl i => exact absurd (congrFun ((isDCSolutionM_iff Md N p v).1 hs) i) (ht v hv)
    | inside k => exact ⟨k, reg_of_inR hv ht⟩
    | off => exact ht.elim
  refine point_of_regionsM Md N p B W hdisj hsub Reg (fun k v hv => inBox_of_reg (hwin k) hv)
    (fun k => ?_) (fun k => ?_)
    (cover_of_treeM Md N p B (fun v => ∃ k, v ∈ Reg k) _ hP D.tree htree)
  · obtain ⟨y, ⟨hy, hz⟩, -⟩ := hex1 k
    refine ⟨D.c k + y, ?_, (isDCSolutionM_iff Md N p _).2 hz⟩
    show D.c k + y - D.c k ∈ tube (D.w k)
    simpa using hy
  · refine one_in_regM Md N p _ _ fun y hy y' hy' h h' => ?_
    obtain ⟨y0, -, hu⟩ := hex1 k
    exact (hu y' ⟨hy', h'⟩).trans (hu y ⟨hy, h⟩).symm

/-- **v2 leaves covering the ranges give `AllStatesM`** (`allStates_of_leaves2` under a device
model `Md`). -/
theorem allStates_of_leaves2M (Md : DevModel) (N : Netlist n r nx) (R : Ranges nx)
    (B : Fin n → Interval) (W : List (Fin n → Interval)) (hdisj : W.Pairwise BoxApart)
    (hsub : ∀ w ∈ W, BoxSub w B) (hne : ∃ p : Params nx, p.In R)
    (hBne : ∀ i, (B i).lo ≤ (B i).hi)
    (hcov : ∀ p : Params nx, p.In R → ∃ (Bx : Box (7 + nx)) (D : StatesCert2 n W.length),
      Bx.Mem p.toVec ∧ StatesLeafSem2M Md N Bx B W D) :
    AllStatesM Md N R B W := by
  refine ⟨hdisj, hsub, hne, hBne, fun p hp => ?_⟩
  obtain ⟨Bx, D, hpx, hall⟩ := hcov p hp
  exact point_of_leaf2M Md N Bx B W hdisj hsub D hall p hpx

/-- **v2 leaves covering the ranges give `AllStates`.** -/
theorem allStates_of_leaves2 (N : Netlist n r nx) (R : Ranges nx)
    (B : Fin n → Interval) (W : List (Fin n → Interval)) (hdisj : W.Pairwise BoxApart)
    (hsub : ∀ w ∈ W, BoxSub w B) (hne : ∃ p : Params nx, p.In R)
    (hBne : ∀ i, (B i).lo ≤ (B i).hi)
    (hcov : ∀ p : Params nx, p.In R → ∃ (Bx : Box (7 + nx)) (D : StatesCert2 n W.length),
      Bx.Mem p.toVec ∧ StatesLeafSem2 N Bx B W D) :
    AllStates N R B W := by
  refine ⟨hdisj, hsub, hne, hBne, fun p hp => ?_⟩
  obtain ⟨Bx, D, hpx, hall⟩ := hcov p hp
  exact point_of_leaf2M level1tModel N Bx B W hdisj hsub D
    ((statesLeafSem2M_level1t N Bx B W D).2 hall) p hpx

end Net.StatesLeaf
