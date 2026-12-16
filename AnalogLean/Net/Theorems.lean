import AnalogLean.Net.Region
import AnalogLean.Net.LeafCore

/-!
# Leaves, cover, final theorems

`LeafSem` is what a passing leaf means in real numbers: the contract the checker's soundness
proof establishes (`NetSound.checkLeaf_sound`). From `LeafSem` on every leaf of a cover the
final theorems follow: for every parameter point in the ranges there is a DC solution meeting
the specs, isolated within the per-node radius `Sp.rad` (`dc_solution_isolated`).

How the statements are tied to the checker's data:
* the cover is the checker's `NetCheck.Tree` (split of parameter `dim : ℕ` at the fixed-point
  integer `cut`, value `cut / 10^12`) over integer boxes `IBox` (fixed point at `D = 10^12`,
  docs/net-checker-spec.md §7: closed child boxes sharing the face `p_dim = cut`);
* the root box is an argument with the hypothesis that it contains the ranges (the checker
  computes it by outward rounding, spec §4.2; `IBox.mem_of_contains` gives that hypothesis
  from rational inequalities);
* the leaf certificate attached to a tree leaf is built by a function `mk` of the leaf's box and
  its `NetCheck.LeafData` (`LeafCert.ofData` casts the data; the θ reference value comes from
  the checker's θ bounds, spec §5.2, and is an argument);
* the isolation radius is the spec's `Sp.rad`; the contraction constants `q`, `η` are fields
  of `LeafCert` (the checker fixes them at `9/10`, `1/10`).
-/

namespace Net

open NetCheck Matrix

variable {n r nx : ℕ}

/-! ## Boxes -/

/-- Real parameter box. -/
structure Box (m : ℕ) where
  lo : Fin m → ℝ
  hi : Fin m → ℝ

def Box.Mem {m : ℕ} (B : Box m) (x : Fin m → ℝ) : Prop := ∀ j, B.lo j ≤ x j ∧ x j ≤ B.hi j

/-- Real value of a fixed-point integer at denominator `D = 10^12` (spec §2). -/
noncomputable def ofFx (x : ℤ) : ℝ := (x : ℝ) / 10 ^ 12

/-- Integer parameter box (fixed point at `D = 10^12`), as the checker's cover assigns it. -/
structure IBox (m : ℕ) where
  lo : Fin m → ℤ
  hi : Fin m → ℤ

/-- The real box of an integer box. -/
noncomputable def IBox.toBox {m : ℕ} (B : IBox m) : Box m :=
  ⟨fun j => ofFx (B.lo j), fun j => ofFx (B.hi j)⟩

/-- Centre of coordinate `j` (spec §5.2: `p0_j = (lo_j + hi_j) // 2`, floor division). -/
def IBox.mid {m : ℕ} (B : IBox m) (j : Fin m) : ℤ := (B.lo j + B.hi j) / 2

/-- Lower child of a split of coordinate `dim` at `cut`: upper end of `dim` replaced by `cut`. -/
def IBox.lower {m : ℕ} (B : IBox m) (dim : ℕ) (cut : ℤ) : IBox m :=
  ⟨B.lo, fun j => if j.val = dim then cut else B.hi j⟩

/-- Upper child of a split of coordinate `dim` at `cut`: lower end of `dim` replaced by `cut`. -/
def IBox.upper {m : ℕ} (B : IBox m) (dim : ℕ) (cut : ℤ) : IBox m :=
  ⟨fun j => if j.val = dim then cut else B.lo j, B.hi⟩

/-- An integer box containing the ranges (rationally: `lo_j ≤ (R.param j).lo·10^12` and
`(R.param j).hi·10^12 ≤ hi_j`) contains every parameter point in the ranges. -/
theorem IBox.mem_of_contains (R : Ranges nx) (B : IBox (7 + nx))
    (h : ∀ j, ((B.lo j : ℚ) ≤ (R.param j).lo * 10 ^ 12 ∧
      (R.param j).hi * 10 ^ 12 ≤ (B.hi j : ℚ))) :
    ∀ p : Params nx, p.In R → B.toBox.Mem p.toVec := by
  intro p hp j
  obtain ⟨h1, h2⟩ := hp.toVec j
  obtain ⟨c1, c2⟩ := h j
  have c1' : ((B.lo j : ℚ) : ℝ) ≤ (((R.param j).lo * 10 ^ 12 : ℚ) : ℝ) := by exact_mod_cast c1
  have c2' : (((R.param j).hi * 10 ^ 12 : ℚ) : ℝ) ≤ ((B.hi j : ℚ) : ℝ) := by exact_mod_cast c2
  push_cast at c1' c2'
  simp only [IBox.toBox, ofFx]
  constructor
  · rw [div_le_iff₀ (by norm_num)]; nlinarith
  · rw [le_div_iff₀ (by norm_num)]; nlinarith

/-! ## Leaf certificates and their meaning -/

/-- Certificate data of one leaf in real numbers. The parameter box is not stored: it comes from
the split tree. `regs` has one region tag per MOS in netlist order. -/
structure LeafCert (n nx : ℕ) where
  p0 : Fin (7 + nx) → ℝ
  c0 : Fin n → ℝ
  S : Matrix (Fin n) (Fin (7 + nx)) ℝ
  w : Fin n → ℝ
  C : Matrix (Fin n) (Fin n) ℝ
  regs : List Region
  /-- Sensitivity of the centre to the mobility factor, and the reference value. -/
  sθ : Fin n → ℝ
  θmid : ℝ
  q : ℝ
  η : ℝ

/-- Affine centre in the extended vector `(p, theta T0 T)`:
`c(p) = c0 + S·(p − p0) + sθ·(theta T0 T − θmid)`. Still a function of `p` alone (theta is
determined by `p.T`). The leaf theorems use nothing about its form: any function of `p` works. -/
noncomputable def LeafCert.centre (L : LeafCert n nx) (T0 : ℝ) (p : Params nx) : Fin n → ℝ :=
  L.c0 + L.S *ᵥ (p.toVec - L.p0) + (Temp.theta T0 p.T - L.θmid) • L.sθ

/-- The real certificate of a leaf of the checker (spec §4.3, §5.2): every integer is a fixed
point at `D = 10^12`; `p0` is the box centre `(lo + hi) // 2`; `S` is the first `7 + nx` columns
of `LeafData.S` and `sθ` its column `7 + nx`; `θm` is the checker's θ reference value
`(thlo + thhi) // 2` from the θ bounds of the box's temperature interval; `q = 9/10`,
`η = 1/10`. Missing list entries read as `0` (the checker rejects wrong shapes). -/
noncomputable def LeafCert.ofData (d : LeafData) (B : IBox (7 + nx)) (θm : ℤ) : LeafCert n nx where
  p0 := fun j => ofFx (B.mid j)
  c0 := fun i => ofFx (d.c0.getD i.val 0)
  S := fun i j => ofFx ((d.S.getD i.val []).getD j.val 0)
  w := fun i => ofFx (d.w.getD i.val 0)
  C := fun i k => ofFx ((d.C.getD i.val []).getD k.val 0)
  regs := d.regions
  sθ := fun i => ofFx ((d.S.getD i.val []).getD (7 + nx) 0)
  θmid := ofFx θm
  q := 9 / 10
  η := 1 / 10

/-- What a passing leaf means, in real numbers: the contract the checker must meet
(`checkLeaf … = true → LeafSem …`). `Bm` and `ρ` are computed by the checker. Theta does not
appear: the checker proves this for every `theta` in its certified interval and
`theta_mem_leaf` instantiates it. The isolation radius is `Sp.rad` (required `≥ 0`). -/
def LeafSem (N : Netlist n r nx) (Sp : Spec n) (B : Box (7 + nx)) (L : LeafCert n nx) : Prop :=
  (∀ i, 0 < L.w i) ∧ L.q < 1 ∧ 0 ≤ L.η ∧
  (∀ i, 0 ≤ ((Sp.rad i : ℚ) : ℝ)) ∧ (∀ i, ((Sp.rad i : ℚ) : ℝ) ≤ L.η * L.w i) ∧
  ∃ (Bm : Matrix (Fin n) (Fin n) ℝ) (ρ : Fin n → ℝ),
    (∀ i, (Bm *ᵥ L.w) i ≤ L.q * L.w i) ∧
    (∀ i, ρ i + (Bm *ᵥ L.w) i ≤ (1 - L.η) * L.w i) ∧
    ∀ p : Params nx, B.Mem p.toVec →
      (∀ i, |(L.C *ᵥ residual N p (L.centre N.T0 p)) i| ≤ ρ i) ∧
      ∀ y ∈ tube L.w,
        Guards N p L.regs (L.centre N.T0 p + y) ∧
        MeetsSpec N Sp p (L.centre N.T0 p + y) ∧
        ∀ i k, |(if i = k then 1 else 0) -
          (L.C *ᵥ fderiv ℝ (residualTag N p L.regs) (L.centre N.T0 p + y) (Pi.single k 1)) i|
            ≤ Bm i k

/-- Leaf theorem: unique solution in the tube (plus specs and isolation) for every `p` in the
leaf's box. -/
theorem leaf_unique_in_tube (N : Netlist n r nx) (Sp : Spec n) (B : Box (7 + nx))
    (L : LeafCert n nx) (h : LeafSem N Sp B L) (p : Params nx) (hp : B.Mem p.toVec) :
    ∃ y ∈ tube L.w, IsDCSolution N p (L.centre N.T0 p + y) ∧
      (∀ i, |y i| ≤ (1 - L.η) * L.w i) ∧
      ∀ y' ∈ tube L.w, IsDCSolution N p (L.centre N.T0 p + y') → y' = y := by
  obtain ⟨hw, hq, hη, -, -, Bm, ρ, hBq, hself, hall⟩ := h
  obtain ⟨hres, htube⟩ := hall p hp
  set c := L.centre N.T0 p
  have hJ : ∀ y ∈ tube L.w, HasFDerivAt (fun y => residual N p (c + y))
      (fderiv ℝ (residualTag N p L.regs) (c + y)) y := by
    intro y hy
    have h1 := residual_hasFDerivAt N p L.regs (c + y) (htube y hy).1
    have h2 := h1.comp y ((hasFDerivAt_id y).const_add c)
    simpa using h2
  obtain ⟨y, hy, hG, hin, huniq⟩ := leaf_core (fun y => residual N p (c + y)) L.C Bm L.w ρ hw
    L.q L.η hq hη _ hJ (fun y hy => (htube y hy).2.2) (by simpa using hres) hBq hself
  exact ⟨y, hy, (isDCSolution_iff _ _ _).mpr hG, hin,
    fun y' hy' hs => huniq y' hy' ((isDCSolution_iff _ _ _).mp hs)⟩

/-- Leaf theorem in the shape of the final theorem (no tube in the conclusion). -/
theorem leaf_sound (N : Netlist n r nx) (Sp : Spec n) (B : Box (7 + nx))
    (L : LeafCert n nx) (h : LeafSem N Sp B L) (p : Params nx) (hp : B.Mem p.toVec) :
    ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      ∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ ((Sp.rad i : ℚ) : ℝ)) → v' = v := by
  obtain ⟨y, hy, hsol, hin, huniq⟩ := leaf_unique_in_tube N Sp B L h p hp
  obtain ⟨-, -, -, -, hrad, Bm, ρ, -, -, hall⟩ := h
  refine ⟨L.centre N.T0 p + y, hsol, ((hall p hp).2 y hy).2.1, fun v' hv' hnear => ?_⟩
  have hy' : v' - L.centre N.T0 p ∈ tube L.w := by
    refine mem_tube_of_near L.w y (v' - L.centre N.T0 p) L.η hin fun i => ?_
    have := hnear i
    simp only [Pi.add_apply] at this
    simp only [Pi.sub_apply]
    calc |v' i - L.centre N.T0 p i - y i| = |v' i - (L.centre N.T0 p i + y i)| := by ring_nf
      _ ≤ ((Sp.rad i : ℚ) : ℝ) := this
      _ ≤ L.η * L.w i := hrad i
  have := huniq _ hy' (by simpa using hv')
  rw [← this]; simp

/-! ## Cover -/

/-- Every leaf of the tree satisfies `ok` on the integer box the tree assigns to it: a split of
coordinate `dim` at `cut` requires `dim < m` and gives its children `B.lower dim cut` and
`B.upper dim cut` (spec §7). -/
def Tree.AllLeaves {m : ℕ} (ok : IBox m → LeafData → Prop) : Tree → IBox m → Prop
  | .leaf d, B => ok B d
  | .split dim cut lo hi, B =>
      dim < m ∧ Tree.AllLeaves ok lo (B.lower dim cut) ∧ Tree.AllLeaves ok hi (B.upper dim cut)

/-- Cover: every point of the root box lies in the box of some leaf satisfying `ok`. -/
theorem Tree.cover {m : ℕ} (ok : IBox m → LeafData → Prop) (tr : Tree) :
    ∀ (B : IBox m), Tree.AllLeaves ok tr B → ∀ x, B.toBox.Mem x →
      ∃ B' d, ok B' d ∧ B'.toBox.Mem x := by
  induction tr with
  | leaf d => intro B h x hx; exact ⟨B, d, h, hx⟩
  | split dim cut l h ihl ihh =>
    intro B hB x hx
    obtain ⟨hdim, hl, hh⟩ := hB
    rcases le_total (x ⟨dim, hdim⟩) (ofFx cut) with hxt | hxt
    · refine ihl _ hl x fun k => ?_
      by_cases hk : k.val = dim
      · have hk' : k = ⟨dim, hdim⟩ := Fin.ext hk
        subst hk'
        simp only [IBox.toBox, IBox.lower]
        exact ⟨(hx _).1, hxt⟩
      · simp only [IBox.toBox, IBox.lower, hk, ↓reduceIte]
        exact hx k
    · refine ihh _ hh x fun k => ?_
      by_cases hk : k.val = dim
      · have hk' : k = ⟨dim, hdim⟩ := Fin.ext hk
        subst hk'
        simp only [IBox.toBox, IBox.upper]
        exact ⟨hxt, (hx _).2⟩
      · simp only [IBox.toBox, IBox.upper, hk, ↓reduceIte]
        exact hx k

/-! ## Final theorems -/

/-- Theorems 1 and 2 of the design, combined (theorem 2 must refer to theorem 1's solution, so
it is one existential): for every parameter point in the ranges there is a DC solution that
meets the specs and is the only DC solution within `Sp.rad i` of it at every node. Generic
form: the root box (containing the ranges), the certificate builder `mk` and the cover are
arguments, and every leaf of the cover satisfies `LeafSem`. -/
theorem dc_solution_isolated (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (mk : IBox (7 + nx) → LeafData → LeafCert n nx) (B0 : IBox (7 + nx))
    (hroot : ∀ p : Params nx, p.In R → B0.toBox.Mem p.toVec) (cov : Tree)
    (hcov : Tree.AllLeaves (fun B d => LeafSem N Sp B.toBox (mk B d)) cov B0) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      ∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v := by
  intro p hp
  obtain ⟨B, d, hL, hmem⟩ := Tree.cover _ cov B0 hcov p.toVec (hroot p hp)
  exact leaf_sound N Sp B.toBox (mk B d) hL p hmem

/-- Theorem 1 alone (corollary). -/
theorem dc_solution_exists (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (mk : IBox (7 + nx) → LeafData → LeafCert n nx) (B0 : IBox (7 + nx))
    (hroot : ∀ p : Params nx, p.In R → B0.toBox.Mem p.toVec) (cov : Tree)
    (hcov : Tree.AllLeaves (fun B d => LeafSem N Sp B.toBox (mk B d)) cov B0) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v := by
  intro p hp
  obtain ⟨v, h1, h2, -⟩ := dc_solution_isolated N R Sp mk B0 hroot cov hcov p hp
  exact ⟨v, h1, h2⟩

/-- The checker contract, as it is used: a leaf check `check` (the checker's
`NetCheck.checkLeaf`, with its box converted to `IBox`) whose `true` implies `LeafSem` of the
certificate `mk B d`. -/
theorem dc_solution_isolated_of_check (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (check : Netlist n r nx → IBox (7 + nx) → LeafData → Spec n → Bool)
    (mk : IBox (7 + nx) → LeafData → LeafCert n nx)
    (check_sound : ∀ B d, check N B d Sp = true → LeafSem N Sp B.toBox (mk B d))
    (B0 : IBox (7 + nx)) (hroot : ∀ p : Params nx, p.In R → B0.toBox.Mem p.toVec) (cov : Tree)
    (hcov : Tree.AllLeaves (fun B d => check N B d Sp = true) cov B0) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      ∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v := by
  intro p hp
  obtain ⟨B, d, hL, hmem⟩ := Tree.cover _ cov B0 hcov p.toVec (hroot p hp)
  exact leaf_sound N Sp B.toBox (mk B d) (check_sound B d hL) p hmem

end Net
