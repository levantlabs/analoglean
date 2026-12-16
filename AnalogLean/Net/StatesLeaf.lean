import Mathlib
import AnalogLean.Net.SlopeNet

/-!
# The leaf contract of a "states" checker stage

What a passing leaf of the states stage means in real numbers (`StatesLeafSem`), and the theorem
that leaves covering the ranges give `Net.AllStates` (`allStates_of_leaves`), plus the shape of a
checker's soundness theorem (`allStates_of_check`; `AnalogLean/Net/Sound/States.lean` applies
`allStates_of_leaves`).

A leaf is a parameter sub-box `Bx` with, for each window `k`:
* an ordinary DC leaf `L k` (`LeafSem`, the existing contract): existence of a solution in its
  tube around its centre `c_k(p)`;
* a wide half-width `w k ≥ (L k).w` around the same centre: the named region
  `Reg (c_k p) (w k)`, with at most one solution in it (`unique_of_netlist`, from slope
  bounds), inside
  window `k`;
and one node tree over the search box `B` whose leaves are tagged
* `excl i`: KCL row `i` is non-zero on the box (the checker: corner enclosure,
  `Mono.mosDrainCur_*_corner`, `Excl.residual_le`);
* `inside k`: the box lies in the certain core `[c_k(p) − w_k, c_k(p) + w_k]` for every `p` in
  `Bx`;
* `off`: not allowed in this contract.
-/

namespace Net.StatesLeaf

open Net Net.Excl NetCheck Matrix

variable {n r nx : ℕ}

/-- Tags of the node tree; `m` is the number of windows. -/
inductive Tag (n m : ℕ) where
  | excl (i : Fin n)
  | inside (k : Fin m)
  | off

/-- Certificate of one leaf, in real numbers. -/
structure StatesCert (n nx m : ℕ) where
  /-- The DC leaf of each state (existence, centre). -/
  L : Fin m → LeafCert n nx
  /-- Wide half-widths of the named regions. -/
  w : Fin m → Fin n → ℝ
  /-- Node tree over the search box. -/
  tree : Excl.XTree (Tag n m) n

/-- What a tag says about the node box `[lo, hi]` at parameter `p`. -/
def TagOK (N : Netlist n r nx) (p : Params nx) {m : ℕ} (D : StatesCert n nx m)
    (lo hi : Fin n → ℝ) : Tag n m → Prop
  | .excl i => ∀ v, InR lo hi v → residual N p v i ≠ 0
  | .inside k => ∀ i, (D.L k).centre N.T0 p i - D.w k i ≤ lo i ∧
      hi i ≤ (D.L k).centre N.T0 p i + D.w k i
  | .off => False

/-- **What a passing states leaf means.** For every `p` in the leaf's parameter box: each
named region holds at most one solution and lies in its window, and the node tree's leaves
are all excluded or inside a region. The DC leaves give existence. -/
def StatesLeafSem (N : Netlist n r nx) (Sp : Spec n) (Bx : Box (7 + nx))
    (B : Fin n → Interval) (W : List (Fin n → Interval)) (D : StatesCert n nx W.length) :
    Prop :=
  (∀ k, LeafSem N Sp Bx (D.L k)) ∧ (∀ k i, (D.L k).w i ≤ D.w k i) ∧
  ∀ p : Params nx, Bx.Mem p.toVec →
    (∀ k, ∀ y ∈ tube (D.w k), ∀ y' ∈ tube (D.w k),
      residual N p ((D.L k).centre N.T0 p + y) = 0 →
      residual N p ((D.L k).centre N.T0 p + y') = 0 → y' = y) ∧
    (∀ k i, (((W[k] i).lo : ℚ) : ℝ) ≤ (D.L k).centre N.T0 p i - D.w k i ∧
      (D.L k).centre N.T0 p i + D.w k i ≤ (((W[k] i).hi : ℚ) : ℝ)) ∧
    D.tree.Holds (fun lo hi t => TagOK N p D lo hi t)
      (fun i => (((B i).lo : ℚ) : ℝ)) (fun i => (((B i).hi : ℚ) : ℝ))

/-- `point_of_regions` under a device model `Md`. The per-point part of `AllStates` from named regions (as `Excl.allStates_of_regions`, at one
parameter point). -/
theorem point_of_regionsM (Md : DevModel) (N : Netlist n r nx) (p : Params nx) (B : Fin n → Interval)
    (W : List (Fin n → Interval)) (hdisj : W.Pairwise BoxApart) (hsub : ∀ w ∈ W, BoxSub w B)
    (Reg : Fin W.length → Set (Fin n → ℝ))
    (hreg : ∀ k, ∀ v ∈ Reg k, InBox W[k] v)
    (hex : ∀ k, ∃ v ∈ Reg k, IsDCSolutionM Md N p v)
    (hone : ∀ k, ∀ v ∈ Reg k, ∀ v' ∈ Reg k, IsDCSolutionM Md N p v → IsDCSolutionM Md N p v' → v' = v)
    (hcov : ∀ v, InBox B v → IsDCSolutionM Md N p v → ∃ k, v ∈ Reg k) :
    (∀ v, InBox B v → IsDCSolutionM Md N p v → ∃ w ∈ W, InBox w v) ∧
      (∀ w ∈ W, ∃! v, InBox w v ∧ IsDCSolutionM Md N p v) := by
  refine ⟨fun v hvB hvs => ?_, fun w hw => ?_⟩
  · obtain ⟨k, hk⟩ := hcov v hvB hvs
    exact ⟨W[k], List.getElem_mem k.isLt, hreg k v hk⟩
  · obtain ⟨k0, hk0, hwk⟩ := List.mem_iff_getElem.1 hw
    let k : Fin W.length := ⟨k0, hk0⟩
    have hwk' : W[k] = w := hwk
    subst hwk'
    obtain ⟨v, hv, hvs⟩ := hex k
    refine ⟨v, ⟨hreg k v hv, hvs⟩, ?_⟩
    rintro v' ⟨hv'w, hv's⟩
    obtain ⟨j, hj⟩ := hcov v' (InBox.mono (hsub _ hw) hv'w) hv's
    have hjk : j = k := idx_eq hdisj (hreg j v' hj) hv'w
    subst hjk
    exact hone _ v hv v' hj hvs hv's

/-- The per-point part of `AllStates` from named regions (as `Excl.allStates_of_regions`, at one
parameter point). -/
theorem point_of_regions (N : Netlist n r nx) (p : Params nx) (B : Fin n → Interval)
    (W : List (Fin n → Interval)) (hdisj : W.Pairwise BoxApart) (hsub : ∀ w ∈ W, BoxSub w B)
    (Reg : Fin W.length → Set (Fin n → ℝ))
    (hreg : ∀ k, ∀ v ∈ Reg k, InBox W[k] v)
    (hex : ∀ k, ∃ v ∈ Reg k, IsDCSolution N p v)
    (hone : ∀ k, ∀ v ∈ Reg k, ∀ v' ∈ Reg k, IsDCSolution N p v → IsDCSolution N p v' → v' = v)
    (hcov : ∀ v, InBox B v → IsDCSolution N p v → ∃ k, v ∈ Reg k) :
    (∀ v, InBox B v → IsDCSolution N p v → ∃ w ∈ W, InBox w v) ∧
      (∀ w ∈ W, ∃! v, InBox w v ∧ IsDCSolution N p v) :=
  point_of_regionsM level1tModel N p B W hdisj hsub Reg hreg hex hone hcov

/-- **Leaves covering the ranges give `AllStates`.** -/
theorem allStates_of_leaves (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (B : Fin n → Interval) (W : List (Fin n → Interval)) (hdisj : W.Pairwise BoxApart)
    (hsub : ∀ w ∈ W, BoxSub w B) (hne : ∃ p : Params nx, p.In R)
    (hBne : ∀ i, (B i).lo ≤ (B i).hi)
    (hcov : ∀ p : Params nx, p.In R → ∃ (Bx : Box (7 + nx)) (D : StatesCert n nx W.length),
      Bx.Mem p.toVec ∧ StatesLeafSem N Sp Bx B W D) :
    AllStates N R B W := by
  refine ⟨hdisj, hsub, hne, hBne, fun p hp => ?_⟩
  obtain ⟨Bx, D, hpx, hL, hww, hall⟩ := hcov p hp
  obtain ⟨huniq, hwin, htree⟩ := hall p hpx
  let Reg : Fin W.length → Set (Fin n → ℝ) := fun k =>
    Excl.Reg ((D.L k).centre N.T0 p) (D.w k)
  have hP : ∀ lo hi t, TagOK N p D lo hi t → ∀ v, InR lo hi v → IsDCSolution N p v →
      ∃ k, v ∈ Reg k := by
    intro lo hi t ht v hv hs
    cases t with
    | excl i => exact absurd (congrFun ((isDCSolution_iff N p v).1 hs) i) (ht v hv)
    | inside k => exact ⟨k, reg_of_inR hv ht⟩
    | off => exact ht.elim
  exact point_of_regions N p B W hdisj hsub Reg
    (fun k v hv => inBox_of_reg (hwin k) hv)
    (fun k => exists_in_reg_of_leaf N Sp Bx (D.L k) (hL k) (D.w k) (hww k) p hpx)
    (fun k => one_in_reg N p _ _ (huniq k))
    (cover_of_tree N p B (fun v => ∃ k, v ∈ Reg k) _ hP D.tree htree)

/-- The shape of the checker's final theorem: a Boolean check whose soundness gives the structure
facts and a covering family of passing leaves. -/
theorem allStates_of_check (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (B : Fin n → Interval) (W : List (Fin n → Interval)) (check : Bool)
    (sound : check = true →
      W.Pairwise BoxApart ∧ (∀ w ∈ W, BoxSub w B) ∧ (∃ p : Params nx, p.In R) ∧
      (∀ i, (B i).lo ≤ (B i).hi) ∧
      ∀ p : Params nx, p.In R → ∃ (Bx : Box (7 + nx)) (D : StatesCert n nx W.length),
        Bx.Mem p.toVec ∧ StatesLeafSem N Sp Bx B W D)
    (h : check = true) : AllStates N R B W := by
  obtain ⟨hdisj, hsub, hne, hBne, hcov⟩ := sound h
  exact allStates_of_leaves N R Sp B W hdisj hsub hne hBne hcov

end Net.StatesLeaf
