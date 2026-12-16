import Mathlib
import NetCheck.States
import AnalogLean.Net.Sound
import AnalogLean.Net.StatesLeaf
import AnalogLean.Net.SlopeHull

/-!
# Soundness of the states checker (spec §14)

`checkStates N R B W t = true → Net.AllStates N R (boxF n B) (winF n W)`.

Layout:
* §14.3 structure (`struct_facts`): from `structOk`, the statement's side conditions (windows
  pairwise apart and inside `B`, `B` non-empty, the ranges well formed). Ends are exact at `D`,
  so the integer comparisons are the rational ones (`ofFx_fixOf`).
* the parameter tree (`checkSTree_cover`): every point of the ranges lies in a passing leaf.
* one leaf (`leaf_sound_of`): `checkSLeaf` gives `StatesLeafSem` for `certOf`, from three
  numeric stages (stated as `CentreStage`, `UniqStage`, `ExclStage`, each proved below):
  - `centreStage`: `centreHull` encloses `LeafCert.centre` over the box;
  - `uniqStage`: the contraction test on the region box gives uniqueness in the tube
    (`SlopeHull.unique_of_netlist2` with the `mvt` intervals, `HullOK` from `devIn`/`etaU`);
  - `exclStage`: `exclOk` excludes zeros of row `i` on the node box (corner enclosure via the
    `Mono` corner lemmas).
* `checkStates_sound`: no hypotheses beyond the check.
-/

namespace NetSound.States

open NetCheck NetCheck.States Net Net.Excl Net.StatesLeaf Net.Mono Net.SlopeNet

open scoped Matrix

variable {n r nx : ℕ}

/-! ## Statement values -/

/-- **Trusted (appears in generated theorem statements).** The search box `B` (one interval per
free node, in volts) as a function of the node: node `i` reads `B[i]`. A list shorter than `n`
would read `[0, 0]` past its end; `checkStates` rejects such a `B` (`B.length = n`, §14.3), and
`boxF_eq` pins the reading for the lists it accepts. -/
def boxF (n : ℕ) (B : List Interval) : Fin n → Interval := fun i => B.getD i.val ⟨0, 0⟩

/-- **Trusted (appears in generated theorem statements).** The claimed windows, one box per DC
state, each read as `boxF` reads `B`. -/
def winF (n : ℕ) (W : List (List Interval)) : List (Fin n → Interval) := W.map (boxF n)

/-- Pin: there are as many windows as listed. -/
theorem winF_length (W : List (List Interval)) : (winF n W).length = W.length :=
  List.length_map _

/-- Pin: within the list, `boxF` is plain indexing. -/
theorem boxF_of_lt (B : List Interval) (i : Fin n) (h : i.val < B.length) :
    boxF n B i = B[i.val] := by
  simp only [boxF]
  rw [List.getD_eq_getElem]

/-- Pin: window `k` is `boxF` of the `k`-th listed box. -/
theorem winF_getElem (W : List (List Interval)) (k : ℕ) (h : k < (winF n W).length) :
    (winF n W)[k] = boxF n (W[k]'(by rw [winF_length] at h; exact h)) := by
  simp only [winF]
  exact List.getElem_map (boxF n)

theorem boxF_eq {B : List Interval} (h : B.length = n) (i : Fin n) :
    boxF n B i = B[i.val]'(by rw [h]; exact i.isLt) := by
  simp only [boxF]
  rw [List.getD_eq_getElem]

/-! ## Exact fixed values -/

theorem fixOf_cast (q : ℚ) (h : exactD q = true) :
    ((fixOf q : ℤ) : ℚ) = q * (10 ^ 12 : ℚ) := by
  simp only [exactD, beq_iff_eq] at h
  have hd : (q.den : ℤ) ∣ q.num * NetCheck.D := Int.dvd_of_emod_eq_zero h
  obtain ⟨c, hc⟩ := hd
  have hden : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_nz
  have hfix : fixOf q = c := by
    simp only [fixOf, hc]
    exact Int.mul_ediv_cancel_left c hden
  rw [hfix]
  have hc' : ((q.num : ℤ) : ℚ) * (10 ^ 12 : ℚ) = (q.den : ℚ) * (c : ℚ) := by
    have := congrArg (fun z : ℤ => (z : ℚ)) hc
    simp only [Int.cast_mul, NetSound.D_eq] at this
    push_cast at this
    linarith
  have hq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
  have hden' : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  rw [← hq]
  field_simp
  linarith

theorem ofFx_fixOf (q : ℚ) (h : exactD q = true) : ofFx (fixOf q) = ((q : ℚ) : ℝ) := by
  have h1 := fixOf_cast q h
  have h2 : ((fixOf q : ℤ) : ℝ) = ((q : ℚ) : ℝ) * 10 ^ 12 := by exact_mod_cast h1
  rw [NetSound.ofFx_def, h2]
  field_simp

theorem le_of_fix_le {a b : ℚ} (ha : exactD a = true) (hb : exactD b = true)
    (h : fixOf a ≤ fixOf b) : a ≤ b := by
  have h' : ((fixOf a : ℤ) : ℚ) ≤ ((fixOf b : ℤ) : ℚ) := by exact_mod_cast h
  rw [fixOf_cast a ha, fixOf_cast b hb] at h'
  linarith

theorem lt_of_fix_lt {a b : ℚ} (ha : exactD a = true) (hb : exactD b = true)
    (h : fixOf a < fixOf b) : ((a : ℚ) : ℝ) < ((b : ℚ) : ℝ) := by
  have h' : ((fixOf a : ℤ) : ℚ) < ((fixOf b : ℤ) : ℚ) := by exact_mod_cast h
  rw [fixOf_cast a ha, fixOf_cast b hb] at h'
  have : a < b := by linarith
  exact_mod_cast this

/-! ## List lemmas of the structure stage -/

theorem winIn_spec : ∀ (a b : List Iv), winIn a b = true →
    a.length = b.length ∧ ∀ i (ha : i < a.length) (hb : i < b.length),
      b[i].1 ≤ a[i].1 ∧ a[i].1 ≤ a[i].2 ∧ a[i].2 ≤ b[i].2
  | [], [], _ => ⟨rfl, fun i ha _ => absurd ha (by simp)⟩
  | [], _ :: _, h => by simp [winIn] at h
  | _ :: _, [], h => by simp [winIn] at h
  | x :: a, y :: b, h => by
    simp only [winIn, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨hl, hi⟩ := winIn_spec a b h4
    refine ⟨by simp [hl], fun i ha hb => ?_⟩
    cases i with
    | zero => exact ⟨h1, h2, h3⟩
    | succ i =>
      exact hi i (by simpa using ha) (by simpa using hb)

theorem pairApart_spec : ∀ (L : List (List Iv)), pairApart L = true →
    L.Pairwise (fun a b => apart a b = true)
  | [], _ => List.Pairwise.nil
  | a :: ws, h => by
    simp only [pairApart, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons h.1 (pairApart_spec ws h.2)

theorem apart_spec {a b : List Iv} (h : apart a b = true) :
    ∃ i, ∃ (ha : i < a.length) (hb : i < b.length), a[i].2 < b[i].1 ∨ b[i].2 < a[i].1 := by
  simp only [apart, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨p, hp, hc⟩ := h
  obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.1 hp
  have hia : i < a.length := by simp at hi; omega
  have hib : i < b.length := by simp at hi; omega
  refine ⟨i, hia, hib, ?_⟩
  rw [List.getElem_zip] at hpi
  subst hpi
  exact hc

/-! ## §14.3: the structure facts -/

theorem exLo_of {I : Interval} (h : ivExact I = true) : exactD I.lo = true := by
  simp only [ivExact, Bool.and_eq_true] at h; exact h.1

theorem exHi_of {I : Interval} (h : ivExact I = true) : exactD I.hi = true := by
  simp only [ivExact, Bool.and_eq_true] at h; exact h.2

/-- What `structOk` gives the statement and the leaves. -/
structure SFacts (N : Netlist n r nx) (R : Ranges nx) (B : List Interval)
    (W : List (List Interval)) : Prop where
  ranges : rangesOk R = true
  mos : N.mosList.all mosOk = true
  res : N.elems.all resOk = true
  rails : N.rails.length = r
  t0 : t0Ok N = true
  procN : procOk R.nmos = true
  procP : procOk R.pmos = true
  blen : B.length = n
  wlen : ∀ w ∈ W, w.length = n
  bexact : ∀ I ∈ B, ivExact I = true
  wexact : ∀ w ∈ W, ∀ I ∈ w, ivExact I = true
  bwf : ∀ i : Fin n, (boxF n B i).lo ≤ (boxF n B i).hi
  sub : ∀ w ∈ winF n W, BoxSub w (boxF n B)
  apart : (winF n W).Pairwise BoxApart

theorem struct_facts {N : Netlist n r nx} {R : Ranges nx} {B : List Interval}
    {W : List (List Interval)} (h : structOk N R B W = true) : SFacts N R B W := by
  simp only [structOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hR⟩, hmos⟩, ht0⟩, hrails⟩, hres⟩, hpn⟩, hpp⟩, _hln⟩, _hlp⟩, hBl⟩, hBe⟩,
    hW⟩, hBw⟩, hWin⟩, hPA⟩ := h
  rw [List.all_eq_true] at hBe hW hWin
  have hWl : ∀ w ∈ W, w.length = n := fun w hw => by
    have := hW w hw
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  have hWe : ∀ w ∈ W, ∀ I ∈ w, ivExact I = true := fun w hw => by
    have := hW w hw
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at this
    exact this.2
  have hBi : ∀ i : Fin n, ivExact (B[i.val]'(hBl ▸ i.isLt)) = true := fun i =>
    hBe _ (List.getElem_mem _)
  have exLo : ∀ I : Interval, ivExact I = true → exactD I.lo = true := fun _ hI => exLo_of hI
  have exHi : ∀ I : Interval, ivExact I = true → exactD I.hi = true := fun _ hI => exHi_of hI
  refine ⟨hR, hmos, hres, hrails, ht0, hpn, hpp, hBl, hWl, hBe, hWe, fun i => ?_, fun w hw => ?_, ?_⟩
  · -- `BL ≤ BH`
    simp only [boxWf, List.all_eq_true, decide_eq_true_eq] at hBw
    have hx := hBw _ (List.getElem_mem (l := B.map ivFix) (by simp [hBl]; exact i.isLt))
    simp only [List.getElem_map, ivFix] at hx
    rw [boxF_eq hBl i]
    exact le_of_fix_le (exLo _ (hBi i)) (exHi _ (hBi i)) hx
  · -- every window inside `B`
    obtain ⟨w0, hw0, rfl⟩ := List.mem_map.1 hw
    have hl0 := hWl w0 hw0
    obtain ⟨_, hin⟩ := winIn_spec _ _ (hWin w0 hw0)
    intro i
    have hi1 : i.val < (w0.map ivFix).length := by simp [hl0]
    have hi2 : i.val < (B.map ivFix).length := by simp [hBl]
    obtain ⟨c1, _, c3⟩ := hin i.val hi1 hi2
    simp only [List.getElem_map, ivFix] at c1 c3
    have hwi : ivExact (w0[i.val]'(by rw [hl0]; exact i.isLt)) = true :=
      hWe w0 hw0 _ (List.getElem_mem _)
    rw [boxF_eq hBl i, boxF_eq hl0 i]
    exact ⟨le_of_fix_le (exLo _ (hBi i)) (exLo _ hwi) c1,
      le_of_fix_le (exHi _ hwi) (exHi _ (hBi i)) c3⟩
  · -- pairwise apart
    have hP := pairApart_spec _ hPA
    rw [List.pairwise_map] at hP
    unfold winF
    rw [List.pairwise_map]
    refine hP.imp_of_mem fun {a b} ha hb hab => ?_
    obtain ⟨i, hia, hib, hc⟩ := apart_spec hab
    have hla := hWl a ha
    have hlb := hWl b hb
    have hi : i < n := by simpa [hla] using hia
    refine ⟨⟨i, hi⟩, ?_⟩
    simp only [List.getElem_map, ivFix] at hc
    have hae : ivExact (a[i]'(by rw [hla]; exact hi)) = true := hWe a ha _ (List.getElem_mem _)
    have hbe : ivExact (b[i]'(by rw [hlb]; exact hi)) = true := hWe b hb _ (List.getElem_mem _)
    rw [boxF_eq hla ⟨i, hi⟩, boxF_eq hlb ⟨i, hi⟩]
    rcases hc with hc | hc
    · exact Or.inl (lt_of_fix_lt (exHi _ hae) (exLo _ hbe) hc)
    · exact Or.inr (lt_of_fix_lt (exHi _ hbe) (exLo _ hae) hc)

/-! ## The parameter tree -/

theorem lowerBox_lo (B : NetCheck.Box) (dim : ℕ) (cut : ℤ) (j : ℕ) :
    ((lowerBox B dim cut).getD j (0, 0)).1 = (B.getD j (0, 0)).1 := by
  by_cases hj : j = dim
  · subst hj
    by_cases hl : j < B.length
    · simp [lowerBox, List.getD_eq_getElem?_getD, List.getElem?_set, hl]
    · simp [lowerBox, List.getD_eq_getElem?_getD, List.getElem?_set, hl,
        List.getElem?_eq_none (not_lt.1 hl)]
  · simp [lowerBox, List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm hj]

theorem upperBox_lo {B : NetCheck.Box} {dim : ℕ} {cut : ℤ} (hs : splitOk B dim cut = true)
    (j : ℕ) : (B.getD j (0, 0)).1 ≤ ((upperBox B dim cut).getD j (0, 0)).1 := by
  unfold splitOk at hs
  rcases hB : B[dim]? with _ | q
  · rw [hB] at hs; exact absurd hs (by simp)
  · rw [hB] at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    have hd := (List.getElem?_eq_some_iff.mp hB).1
    by_cases hj : j = dim
    · subst hj
      simp [upperBox, List.getD_eq_getElem?_getD, List.getElem?_set, hd, hB]
      rw [(List.getElem?_eq_some_iff.mp hB).2]
      exact hs.1.le
    · simp [upperBox, List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm hj]

theorem checkSTree_cover (N : Netlist n r nx) (Sp : Spec n) (Wx : List (List Iv)) (Bx : List Iv)
    (Lo : ℕ → ℤ) :
    ∀ (k : ℕ) (t : STree) (B : NetCheck.Box), checkSTree N Sp Wx Bx k t B = true →
      B.length = 7 + nx → (∀ j, Lo j ≤ (B.getD j (0, 0)).1) → ∀ x, (ibox (7 + nx) B).toBox.Mem x →
      ∃ B' recs xt, checkSLeaf N Sp Wx Bx B' recs xt = true ∧ B'.length = 7 + nx ∧
        (∀ j, Lo j ≤ (B'.getD j (0, 0)).1) ∧ (ibox (7 + nx) B').toBox.Mem x
  | _, .leaf recs xt, B, h, hl, hL, x, hx =>
    ⟨B, recs, xt, by simpa [checkSTree] using h, hl, hL, hx⟩
  | 0, .split _ _ _ _, _, h, _, _, _, _ => by simp [checkSTree] at h
  | k + 1, .split dim cut lo hi, B, h, hl, hL, x, hx => by
    simp only [checkSTree, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    have hdim : dim < 7 + nx := hl ▸ hd
    rcases le_total (x ⟨dim, hdim⟩) (ofFx cut) with hxt | hxt
    · refine checkSTree_cover N Sp Wx Bx Lo k lo _ hlo (by rw [lowerBox_length, hl])
        (fun j => by rw [lowerBox_lo]; exact hL j) x ?_
      rw [ibox_lowerBox B dim cut hd]
      intro j
      by_cases hj : j.val = dim
      · have hj' : j = ⟨dim, hdim⟩ := Fin.ext hj
        subst hj'
        simp only [IBox.toBox, IBox.lower]
        exact ⟨(hx _).1, by simpa using hxt⟩
      · simp only [IBox.toBox, IBox.lower, hj, ↓reduceIte]
        exact hx j
    · refine checkSTree_cover N Sp Wx Bx Lo k hi _ hhi (by rw [upperBox_length, hl])
        (fun j => (hL j).trans (upperBox_lo hs j)) x ?_
      rw [ibox_upperBox B dim cut hd]
      intro j
      by_cases hj : j.val = dim
      · have hj' : j = ⟨dim, hdim⟩ := Fin.ext hj
        subst hj'
        simp only [IBox.toBox, IBox.upper]
        exact ⟨by simpa using hxt, (hx _).2⟩
      · simp only [IBox.toBox, IBox.upper, hj, ↓reduceIte]
        exact hx j

/-! ## The real certificate of a leaf -/

/-- Record `k` (a default past the end; never read on a passing leaf). -/
def recAt (recs : List SRec) (k : ℕ) : SRec := recs.getD k ⟨⟨[], [], [], [], []⟩, []⟩

/-- The node tree in real numbers; an out-of-range index becomes an `off` leaf (never reached
on a passing check). -/
noncomputable def ntreeX (n K : ℕ) : NTree → XTree (Tag n K) n
  | .split i c lo hi =>
    if h : i < n then .split ⟨i, h⟩ (ofFx c) (ntreeX n K lo) (ntreeX n K hi) else .leaf .off
  | .excl i => if h : i < n then .leaf (.excl ⟨i, h⟩) else .leaf .off
  | .inside k => if h : k < K then .leaf (.inside ⟨k, h⟩) else .leaf .off

/-- The real certificate of a passing parameter leaf with `K` windows. -/
noncomputable def certOf (N : Netlist n r nx) (Bx : NetCheck.Box) (recs : List SRec) (xt : NTree)
    (K : ℕ) : StatesCert n nx K where
  L k := leafCert N Bx (recAt recs k.val).d
  w k i := ofFx ((recAt recs k.val).wide.getD i.val 0)
  tree := ntreeX n K xt

/-- Lower and upper ends of a node box, in real numbers. -/
noncomputable def loF (n : ℕ) (Y : List Iv) : Fin n → ℝ := fun j => ofFx (Y.getD j.val (0, 0)).1
noncomputable def hiF (n : ℕ) (Y : List Iv) : Fin n → ℝ := fun j => ofFx (Y.getD j.val (0, 0)).2

/-- The hull data of a record (what `checkRecs` collects). -/
def hullOfRec (Bx : NetCheck.Box) (th : Iv) (rc : SRec) : Hull :=
  ⟨(centreHull Bx th rc.d).1, (centreHull Bx th rc.d).2, rc.wide⟩

/-! ## The numeric stages (stated as hypotheses here, each proved below) -/

/-- `centreHull` encloses the centre of a passing DC leaf over its box. -/
def CentreStage (N : Netlist n r nx) : Prop :=
  ∀ (Bx : NetCheck.Box) (d : LeafData) (Sp : Spec n), Bx.length = 7 + nx →
    leafPre N Bx = true → checkLeaf N Bx d Sp = true →
    ∀ p : Params nx, (ibox (7 + nx) Bx).toBox.Mem p.toVec → ∀ i : Fin n,
      ofFx ((centreHull Bx (leafTheta N Bx) d).1.getD i.val 0) ≤
          (leafCert N Bx d).centre N.T0 p i ∧
        (leafCert N Bx d).centre N.T0 p i ≤ ofFx ((centreHull Bx (leafTheta N Bx) d).2.getD i.val 0)

/-- The contraction test on the region box gives uniqueness in the tube (slope-matrix
uniqueness, hull slopes). -/
def UniqStage (N : Netlist n r nx) : Prop :=
  ∀ (Bx : NetCheck.Box) (rc : SRec) (cmin cmax : List Int) (ss : List (SNum n r)),
    Bx.length = 7 + nx → N.mosList.all mosOk = true → N.elems.all resOk = true →
    t0Ok N = true → (∀ pol, 0 ≤ (Bx.getD (polBase pol) (0, 0)).1) →
    leafPre N Bx = true → devsOk (prep N Bx (leafTheta N Bx)) = true →
    rc.wide.length = n → cmin.length = n → cmax.length = n → existOk rc.wide rc.d.w = true →
    slopeElems N Bx (regionBox cmin cmax rc.wide) (prep N Bx (leafTheta N Bx)) = some ss →
    contractOk n rc.d.C (slopeMat ss) rc.wide = true →
    ∀ p : Params nx, (ibox (7 + nx) Bx).toBox.Mem p.toVec →
      (∀ i : Fin n, ofFx (cmin.getD i.val 0) ≤ (leafCert N Bx rc.d).centre N.T0 p i ∧
        (leafCert N Bx rc.d).centre N.T0 p i ≤ ofFx (cmax.getD i.val 0)) →
      ∀ y ∈ tube (fun i : Fin n => ofFx (rc.wide.getD i.val 0)),
      ∀ y' ∈ tube (fun i : Fin n => ofFx (rc.wide.getD i.val 0)),
        residual N p ((leafCert N Bx rc.d).centre N.T0 p + y) = 0 →
        residual N p ((leafCert N Bx rc.d).centre N.T0 p + y') = 0 → y' = y

/-- `exclOk` excludes zeros of row `i` on the node box. -/
def ExclStage (N : Netlist n r nx) : Prop :=
  ∀ (Bx : NetCheck.Box) (Y : List Iv) (i : ℕ) (hi : i < n),
    Bx.length = 7 + nx → N.mosList.all mosOk = true → N.elems.all resOk = true →
    t0Ok N = true → (∀ pol, 0 ≤ (Bx.getD (polBase pol) (0, 0)).1) →
    leafPre N Bx = true → devsOk (prep N Bx (leafTheta N Bx)) = true → Y.length = n →
    exclOk N Bx (prep N Bx (leafTheta N Bx)) Y i = true →
    ∀ p : Params nx, (ibox (7 + nx) Bx).toBox.Mem p.toVec →
      ∀ v, InR (loF n Y) (hiF n Y) v → residual N p v ⟨i, hi⟩ ≠ 0

/-! ## `CentreStage` -/

/-- Real value of a centre-hull row: `Σ s_k·d_k` over the parameter columns, then `s·t` for the
θ column. -/
noncomputable def rowVal : List ℤ → List ℝ → ℝ → ℝ
  | s :: ss, d :: ds, t => ofFx s * d + rowVal ss ds t
  | [s], [], t => ofFx s * t
  | _, _, _ => 0

theorem mul_mem_hull (s lo hi : ℤ) {d : ℝ} (h : ofFx lo ≤ d ∧ d ≤ ofFx hi) :
    ((min (s * lo) (s * hi) : ℤ) : ℝ) ≤ 10 ^ 24 * (ofFx s * d) ∧
      10 ^ 24 * (ofFx s * d) ≤ ((max (s * lo) (s * hi) : ℤ) : ℝ) := by
  have e : 10 ^ 24 * (ofFx s * d) = (s : ℝ) * (d * 10 ^ 12) := by
    rw [NetSound.ofFx_def]; field_simp
  have h1 : (lo : ℝ) ≤ d * 10 ^ 12 := by
    have := h.1; rw [NetSound.ofFx_def, div_le_iff₀ (by positivity)] at this; exact this
  have h2 : d * 10 ^ 12 ≤ (hi : ℝ) := by
    have := h.2; rw [NetSound.ofFx_def, le_div_iff₀ (by positivity)] at this; exact this
  rw [e]
  push_cast
  rcases le_total 0 (s : ℝ) with hs | hs
  · have a1 := mul_le_mul_of_nonneg_left h1 hs
    have a2 := mul_le_mul_of_nonneg_left h2 hs
    exact ⟨(min_le_left _ _).trans a1, a2.trans (le_max_right _ _)⟩
  · have a1 := mul_le_mul_of_nonpos_left h1 hs
    have a2 := mul_le_mul_of_nonpos_left h2 hs
    exact ⟨(min_le_right _ _).trans a2, a1.trans (le_max_left _ _)⟩

theorem hullRow_spec (tLH : Iv) {t : ℝ} (ht : ofFx tLH.1 ≤ t ∧ t ≤ ofFx tLH.2) :
    ∀ (ss : List ℤ) (bs : List Iv) (ds : List ℝ) (acc : Iv),
      ss.length = bs.length + 1 → ds.length = bs.length →
      (∀ k (h1 : k < bs.length) (h2 : k < ds.length),
        ofFx (bs[k].1 - (bs[k].1 + bs[k].2) / 2) ≤ ds[k] ∧
          ds[k] ≤ ofFx (bs[k].2 - (bs[k].1 + bs[k].2) / 2)) →
      ((hullRow tLH ss bs acc).1 : ℝ) - acc.1 ≤ 10 ^ 24 * rowVal ss ds t ∧
        10 ^ 24 * rowVal ss ds t ≤ ((hullRow tLH ss bs acc).2 : ℝ) - acc.2
  | [s], [], [], acc, _, _, _ => by
    have hm := mul_mem_hull s tLH.1 tLH.2 ht
    simp only [hullRow, rowVal]
    push_cast at hm ⊢
    constructor <;> linarith [hm.1, hm.2]
  | s :: ss, b :: bs, d :: ds, acc, hl, hd, hb => by
    have hl' : ss.length = bs.length + 1 := by simpa using hl
    have hd' : ds.length = bs.length := by simpa using hd
    have ih := hullRow_spec tLH ht ss bs ds
      (acc.1 + min (s * (b.1 - (b.1 + b.2) / 2)) (s * (b.2 - (b.1 + b.2) / 2)),
       acc.2 + max (s * (b.1 - (b.1 + b.2) / 2)) (s * (b.2 - (b.1 + b.2) / 2))) hl' hd'
      (fun k h1 h2 => hb (k + 1) (by simpa using h1) (by simpa using h2))
    have hm := mul_mem_hull s (b.1 - (b.1 + b.2) / 2) (b.2 - (b.1 + b.2) / 2)
      (hb 0 (by simp) (by simp))
    simp only [List.getElem_cons_zero] at hm
    simp only [hullRow, rowVal]
    push_cast at ih hm ⊢
    constructor <;> linarith [ih.1, ih.2, hm.1, hm.2]
  | [], _, _, _, hl, _, _ => by simp at hl
  | [_], _ :: _, _, _, hl, _, _ => by simp at hl
  | _ :: _ :: _, [], _, _, hl, _, _ => by simp at hl
  | [_], [], _ :: _, _, _, hd, _ => by simp at hd
  | _ :: _ :: _, _ :: _, [], _, _, hd, _ => by simp at hd

theorem rowVal_ofFn (t : ℝ) : ∀ (m : ℕ) (ss : List ℤ) (f : Fin m → ℝ), ss.length = m + 1 →
    rowVal ss (List.ofFn f) t = ∑ j : Fin m, ofFx (ss.getD j.val 0) * f j + ofFx (ss.getD m 0) * t
  | 0, [s], f, _ => by simp [rowVal]
  | m + 1, s :: ss, f, hl => by
    have hl' : ss.length = m + 1 := by simpa using hl
    rw [List.ofFn_succ, rowVal, rowVal_ofFn t m ss (fun j => f j.succ) hl', Fin.sum_univ_succ]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Fin.val_succ]
    ring
  | 0, [], _, hl => by simp at hl
  | 0, _ :: _ :: _, _, hl => by simp at hl
  | _ + 1, [], _, hl => by simp at hl

theorem centreStage (N : Netlist n r nx) : CentreStage N := by
  intro Bx d Sp hBx _ hc p hp i
  simp only [checkLeaf, Bool.and_eq_true] at hc
  have hL := LeafOK.of_structureOk hc.1
  have hp' : NetSound.InBox Bx p := hp
  have hθ := thetaOf_mem hL hp'
  set th := leafTheta N Bx with hth
  set thm := (th.1 + th.2) / 2 with hthm
  have hS : (d.S.getD i.val []).length = 7 + nx + 1 := hL.S_row i.val i.isLt
  have hc0 : i.val < d.c0.length := by rw [hL.c0_length]; exact i.isLt
  have hSl : i.val < d.S.length := by rw [hL.S_length]; exact i.isLt
  -- the deviations of the parameters from the box centres
  set f : Fin (7 + nx) → ℝ := fun j => p.toVec j - ofFx ((ibox (7 + nx) Bx).mid j) with hf
  have hrow := hullRow_spec (th.1 - thm, th.2 - thm) (t := thetaOf N p - ofFx thm)
    (by rw [NetSound.ofFx_sub, NetSound.ofFx_sub]; constructor <;> linarith [hθ.1, hθ.2])
    (d.S.getD i.val []) Bx (List.ofFn f)
    (d.c0.getD i.val 0 * NetCheck.D, d.c0.getD i.val 0 * NetCheck.D) (by rw [hS, hBx])
    (by simp [hBx]) (fun k h1 h2 => by
      have hk : k < 7 + nx := by rw [← hBx]; exact h1
      have hc := hp ⟨k, hk⟩
      simp only [List.getElem_ofFn, hf, IBox.mid, ibox, IBox.toBox,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at hc ⊢
      rw [NetSound.ofFx_sub, NetSound.ofFx_sub]
      constructor <;> linarith [hc.1, hc.2])
  rw [rowVal_ofFn _ (7 + nx) _ f (by rw [hS])] at hrow
  -- the centre is the same sum
  have hcen : (leafCert N Bx d).centre N.T0 p i = ofFx (d.c0.getD i.val 0) +
      (∑ j : Fin (7 + nx), ofFx ((d.S.getD i.val []).getD j.val 0) * f j +
        ofFx ((d.S.getD i.val []).getD (7 + nx) 0) * (thetaOf N p - ofFx thm)) := by
    simp only [leafCert, LeafCert.centre, LeafCert.ofData, Pi.add_apply, Matrix.mulVec,
      dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hf, thetaOf, leafSyms, NetCheck.centre]
    ring
  have hrows : (centreHull Bx th d).1.getD i.val 0 =
        floorDiv (hullRow (th.1 - thm, th.2 - thm) (d.S.getD i.val []) Bx
          (d.c0.getD i.val 0 * NetCheck.D, d.c0.getD i.val 0 * NetCheck.D)).1 NetCheck.D ∧
      (centreHull Bx th d).2.getD i.val 0 =
        ceilDiv (hullRow (th.1 - thm, th.2 - thm) (d.S.getD i.val []) Bx
          (d.c0.getD i.val 0 * NetCheck.D, d.c0.getD i.val 0 * NetCheck.D)).2 NetCheck.D := by
    simp only [centreHull, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipWith,
      List.getElem?_eq_getElem hc0, List.getElem?_eq_getElem hSl, Option.map_some,
      Option.getD_some, hthm]
    constructor <;> first | trivial | rfl
  rw [hcen, hrows.1, hrows.2]
  have hD : (0 : ℤ) < NetCheck.D := NetSound.D_pos
  have fl := NetSound.floorDiv_le_div
    (hullRow (th.1 - thm, th.2 - thm) (d.S.getD i.val []) Bx
      (d.c0.getD i.val 0 * NetCheck.D, d.c0.getD i.val 0 * NetCheck.D)).1 hD
  have cl := NetSound.div_le_ceilDiv
    (hullRow (th.1 - thm, th.2 - thm) (d.S.getD i.val []) Bx
      (d.c0.getD i.val 0 * NetCheck.D, d.c0.getD i.val 0 * NetCheck.D)).2 hD
  simp only [NetSound.ofFx_def, NetSound.D_eq] at fl cl hrow ⊢
  push_cast at fl cl hrow ⊢
  have h1 := hrow.1
  have h2 := hrow.2
  norm_num at fl cl h1 h2 ⊢
  constructor
  · rw [div_le_iff₀ (by norm_num)]
    refine fl.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    linarith
  · rw [le_div_iff₀ (by norm_num)]
    refine le_trans ?_ cl
    rw [le_div_iff₀ (by norm_num)]
    linarith

/-! ## The numbers of one MOS -/

/-- The real parameters of one MOS lie in its `Dev` intervals (scale `D`). -/
structure DevIn (P : Level1T.Params) (T : ℝ) (dv : Dev n r) : Prop where
  k : ofFx dv.k.1 ≤ Level1T.kT P T ∧ Level1T.kT P T ≤ ofFx dv.k.2
  lam : ofFx dv.lam.1 ≤ P.lam ∧ P.lam ≤ ofFx dv.lam.2
  vt : ofFx dv.vt.1 ≤ P.vt0 ∧ P.vt0 ≤ ofFx dv.vt.2
  eta : ofFx dv.eta.1 ≤ P.eta ∧ P.eta ≤ ofFx dv.eta.2
  K : ofFx dv.K.1 ≤ P.kappa * (T - P.T0) ∧ P.kappa * (T - P.T0) ≤ ofFx dv.K.2

theorem thetaBox (N : Netlist n r nx) {Bx : NetCheck.Box} {p : Params nx} (ht0 : t0Ok N = true)
    (hpre : leafPre N Bx = true) (hp : NetSound.InBox Bx p) :
    ofFx (leafTheta N Bx).1 ≤ thetaOf N p ∧ thetaOf N p ≤ ofFx (leafTheta N Bx).2 := by
  have hθ : thetaOk N Bx = true := by
    simp only [leafPre, Bool.and_eq_true] at hpre
    exact hpre.2
  exact leafTheta_sound hθ ht0 hp.T

/-- `x·(a/b)` against `floor`/`ceil` of `x_int·a/b` (`b > 0`). -/
theorem floorDiv_ofFx (num den : ℤ) (hden : 0 < den) :
    ofFx (floorDiv num den) ≤ ((num : ℝ) / den) / 10 ^ 12 := by
  rw [NetSound.ofFx_def]
  exact div_le_div_of_nonneg_right (NetSound.floorDiv_le_div num hden) (by positivity)

theorem ceilDiv_ofFx (num den : ℤ) (hden : 0 < den) :
    ((num : ℝ) / den) / 10 ^ 12 ≤ ofFx (ceilDiv num den) := by
  rw [NetSound.ofFx_def]
  exact div_le_div_of_nonneg_right (NetSound.div_le_ceilDiv num hden) (by positivity)

theorem devIn (N : Netlist n r nx) {Bx : NetCheck.Box} {p : Params nx} (hBx : Bx.length = 7 + nx)
    (ht0 : t0Ok N = true) (hpre : leafPre N Bx = true) (hp : NetSound.InBox Bx p)
    {pol : Pol} {d g s b : Node n r} {wl l : ℚ} (hwl : 0 < wl.num) (hl : 0 < l.num)
    (hmu : 0 ≤ (Bx.getD (polBase pol) (0, 0)).1) :
    DevIn (devParams N p pol wl l) p.T (devOf N Bx (leafTheta N Bx) pol d g s b wl l) := by
  have hθ := thetaBox N ht0 hpre hp
  have hD : (0 : ℝ) < 10 ^ 12 := by positivity
  have hpb : polBase pol + 2 < 7 + nx := by cases pol <;> simp [polBase] <;> omega
  have hmu' := hp.coord (polBase pol) (by omega)
  have hvt := hp.coord (polBase pol + 1) (by omega)
  have het := hp.coord (polBase pol + 2) hpb
  rw [pvec_mu] at hmu'
  rw [pvec_vt0] at hvt
  rw [pvec_eta] at het
  have hth0 : 0 ≤ (leafTheta N Bx).1 := by
    have hθ' : thetaOk N Bx = true := by
      simp only [leafPre, Bool.and_eq_true] at hpre; exact hpre.2
    simp only [thetaOk, thetaCertOk, Bool.and_eq_true, decide_eq_true_eq] at hθ'
    exact hθ'.1.1.1.2
  have hwl' : (0 : ℝ) < (wl : ℝ) := by exact_mod_cast Rat.num_pos.1 hwl
  have hl' : (0 : ℝ) < (l : ℝ) := by exact_mod_cast Rat.num_pos.1 hl
  have hwlc : (wl : ℝ) = (wl.num : ℝ) / (wl.den : ℝ) := by
    rw [Rat.cast_def]
  have hlc : (l : ℝ) = (l.num : ℝ) / (l.den : ℝ) := by rw [Rat.cast_def]
  have hwld : (0 : ℝ) < (wl.den : ℝ) := by exact_mod_cast wl.den_pos
  have hld : (0 : ℝ) < (l.den : ℝ) := by exact_mod_cast l.den_pos
  have hln : (0 : ℝ) < (l.num : ℝ) := by exact_mod_cast hl
  have hwln : (0 : ℝ) < (wl.num : ℝ) := by exact_mod_cast hwl
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨hvt.1, hvt.2⟩, ⟨het.1, het.2⟩, ⟨?_, ?_⟩⟩
  · -- kL ≤ kT
    simp only [States.devOf, Level1T.kT, devParams]
    refine (floorDiv_ofFx _ _ (mul_pos (by exact_mod_cast wl.den_pos) NetSound.D_pos)).trans ?_
    have hmu0 : (0 : ℝ) ≤ ofFx (Bx.getD (polBase pol) (0, 0)).1 := NetSound.ofFx_nonneg.2 hmu
    have hth0' : (0 : ℝ) ≤ ofFx (leafTheta N Bx).1 := NetSound.ofFx_nonneg.2 hth0
    have e : (((boxAt Bx (polBase pol)).1 * wl.num * (leafTheta N Bx).1 : ℤ) : ℝ) /
        ((wl.den * NetCheck.D : ℤ) : ℝ) / 10 ^ 12 =
        ofFx (Bx.getD (polBase pol) (0, 0)).1 * (wl : ℝ) * ofFx (leafTheta N Bx).1 := by
      rw [hwlc, NetSound.ofFx_def, NetSound.ofFx_def, NetSound.D_eq]
      simp only [boxAt]
      push_cast
      field_simp
      norm_num
    rw [e]
    have h1 := mul_le_mul_of_nonneg_right hmu'.1 hwl'.le
    have h2 := mul_le_mul h1 hθ.1 hth0' (mul_nonneg (hmu0.trans hmu'.1) hwl'.le)
    simpa [thetaOf, Temp.theta] using h2
  · -- kT ≤ kH
    simp only [States.devOf, Level1T.kT, devParams]
    refine le_trans ?_ (ceilDiv_ofFx _ _ (mul_pos (by exact_mod_cast wl.den_pos) NetSound.D_pos))
    have hmu0 : (0 : ℝ) ≤ ofFx (Bx.getD (polBase pol) (0, 0)).1 := NetSound.ofFx_nonneg.2 hmu
    have e : (((boxAt Bx (polBase pol)).2 * wl.num * (leafTheta N Bx).2 : ℤ) : ℝ) /
        ((wl.den * NetCheck.D : ℤ) : ℝ) / 10 ^ 12 =
        ofFx (Bx.getD (polBase pol) (0, 0)).2 * (wl : ℝ) * ofFx (leafTheta N Bx).2 := by
      rw [hwlc, NetSound.ofFx_def, NetSound.ofFx_def, NetSound.D_eq]
      simp only [boxAt]
      push_cast
      field_simp
      norm_num
    rw [e]
    have hθ0 : 0 ≤ thetaOf N p := (NetSound.ofFx_nonneg.2 hth0).trans hθ.1
    have h1 := mul_le_mul_of_nonneg_right hmu'.2 hwl'.le
    have h2 := mul_le_mul h1 hθ.2 hθ0
      (mul_nonneg (hmu0.trans (hmu'.1.trans hmu'.2)) hwl'.le)
    simpa [thetaOf, Temp.theta] using h2
  · -- λ lower
    simp only [States.devOf, devParams]
    cases hlz : (N.tech pol).lambda0 with
    | const a =>
      simp only [lamIv, srcVal]
      refine (floorDiv_ofFx _ _ (mul_pos (by exact_mod_cast a.den_pos) hl)).trans (le_of_eq ?_)
      rw [hlc, Rat.cast_def a, NetSound.D_eq]
      push_cast
      field_simp
      norm_num
    | ext k =>
      simp only [lamIv, srcVal]
      have hk := hp.coord (7 + k.val) (by omega)
      rw [pvec_ext] at hk
      refine (floorDiv_ofFx _ _ hl).trans ?_
      rw [hlc, div_div_eq_mul_div]
      have e : (((boxAt Bx (7 + k.val)).1 * l.den : ℤ) : ℝ) / (l.num : ℝ) / 10 ^ 12 =
          ofFx (Bx.getD (7 + k.val) (0, 0)).1 * l.den / l.num := by
        rw [NetSound.ofFx_def]; simp only [boxAt]; push_cast; field_simp <;> norm_num
      rw [e]
      rw [div_le_iff₀ hln]
      have := mul_le_mul_of_nonneg_right hk.1 hld.le
      calc ofFx (Bx.getD (7 + k.val) (0, 0)).1 * l.den ≤ p.ext k * l.den := this
        _ = p.ext k * l.den / l.num * l.num := by field_simp
  · -- λ upper
    simp only [States.devOf, devParams]
    cases hlz : (N.tech pol).lambda0 with
    | const a =>
      simp only [lamIv, srcVal]
      refine le_trans (le_of_eq ?_) (ceilDiv_ofFx _ _ (mul_pos (by exact_mod_cast a.den_pos) hl))
      rw [hlc, Rat.cast_def a, NetSound.D_eq]
      push_cast
      field_simp
      norm_num
    | ext k =>
      simp only [lamIv, srcVal]
      have hk := hp.coord (7 + k.val) (by omega)
      rw [pvec_ext] at hk
      refine le_trans ?_ (ceilDiv_ofFx _ _ hl)
      rw [hlc, div_div_eq_mul_div]
      have e : (((boxAt Bx (7 + k.val)).2 * l.den : ℤ) : ℝ) / (l.num : ℝ) / 10 ^ 12 =
          ofFx (Bx.getD (7 + k.val) (0, 0)).2 * l.den / l.num := by
        rw [NetSound.ofFx_def]; simp only [boxAt]; push_cast; field_simp <;> norm_num
      rw [e]
      rw [le_div_iff₀ hln]
      have := mul_le_mul_of_nonneg_right hk.2 hld.le
      calc p.ext k * l.den / l.num * l.num = p.ext k * l.den := by field_simp
        _ ≤ ofFx (Bx.getD (7 + k.val) (0, 0)).2 * l.den := this
  · -- K lower
    have hT := hp.T
    simp only [States.devOf, devParams, kDelta]
    have hk0 := t0Fx_eq ht0
    set kap := (N.tech pol).kappa
    have hkd : (0 : ℝ) < (kap.den : ℝ) := by exact_mod_cast kap.den_pos
    refine (floorDiv_ofFx _ _ (by exact_mod_cast kap.den_pos)).trans ?_
    rw [← hk0, Rat.cast_def kap]
    simp only [boxT, tIdx, NetSound.ofFx_def] at hT ⊢
    push_cast
    rw [div_div, div_le_iff₀ (by positivity)]
    rcases le_total 0 (kap.num : ℝ) with hs | hs
    · have := mul_le_mul_of_nonneg_left
        (show ((Bx.getD 6 (0, 0)).1 : ℝ) - t0Fx N ≤ p.T * 10 ^ 12 - t0Fx N by
          have := hT.1; rw [div_le_iff₀ (by positivity)] at this; linarith) hs
      have hmin := min_le_left ((kap.num : ℝ) * ((Bx.getD 6 (0, 0)).1 - t0Fx N))
        ((kap.num : ℝ) * ((Bx.getD 6 (0, 0)).2 - t0Fx N))
      field_simp
      nlinarith [this, hmin]
    · have := mul_le_mul_of_nonpos_left
        (show p.T * 10 ^ 12 - t0Fx N ≤ ((Bx.getD 6 (0, 0)).2 : ℝ) - t0Fx N by
          have := hT.2; rw [le_div_iff₀ (by positivity)] at this; linarith) hs
      have hmin := min_le_right ((kap.num : ℝ) * ((Bx.getD 6 (0, 0)).1 - t0Fx N))
        ((kap.num : ℝ) * ((Bx.getD 6 (0, 0)).2 - t0Fx N))
      field_simp
      nlinarith [this, hmin]
  · -- K upper
    have hT := hp.T
    simp only [States.devOf, devParams, kDelta]
    have hk0 := t0Fx_eq ht0
    set kap := (N.tech pol).kappa
    have hkd : (0 : ℝ) < (kap.den : ℝ) := by exact_mod_cast kap.den_pos
    refine le_trans ?_ (ceilDiv_ofFx _ _ (by exact_mod_cast kap.den_pos))
    rw [← hk0, Rat.cast_def kap]
    simp only [boxT, tIdx, NetSound.ofFx_def] at hT ⊢
    push_cast
    rw [div_div, le_div_iff₀ (by positivity)]
    rcases le_total 0 (kap.num : ℝ) with hs | hs
    · have := mul_le_mul_of_nonneg_left
        (show p.T * 10 ^ 12 - t0Fx N ≤ ((Bx.getD 6 (0, 0)).2 : ℝ) - t0Fx N by
          have := hT.2; rw [le_div_iff₀ (by positivity)] at this; linarith) hs
      have hmax := le_max_right ((kap.num : ℝ) * ((Bx.getD 6 (0, 0)).1 - t0Fx N))
        ((kap.num : ℝ) * ((Bx.getD 6 (0, 0)).2 - t0Fx N))
      field_simp
      nlinarith [this, hmax]
    · have := mul_le_mul_of_nonpos_left
        (show ((Bx.getD 6 (0, 0)).1 : ℝ) - t0Fx N ≤ p.T * 10 ^ 12 - t0Fx N by
          have := hT.1; rw [div_le_iff₀ (by positivity)] at this; linarith) hs
      have hmax := le_max_left ((kap.num : ℝ) * ((Bx.getD 6 (0, 0)).1 - t0Fx N))
        ((kap.num : ℝ) * ((Bx.getD 6 (0, 0)).2 - t0Fx N))
      field_simp
      nlinarith [this, hmax]

/-! ## Interval products and the overdrive bounds -/

theorem lin_between (x : ℝ) {c d y : ℝ} (hy : c ≤ y ∧ y ≤ d) :
    min (x * c) (x * d) ≤ x * y ∧ x * y ≤ max (x * c) (x * d) := by
  rcases le_total 0 x with hx | hx
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 hx),
      (mul_le_mul_of_nonneg_left hy.2 hx).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 hx),
      (mul_le_mul_of_nonpos_left hy.1 hx).trans (le_max_left _ _)⟩

/-- `x·y` for `x ∈ [a, b]`, `y ∈ [c, d]` lies between the corner products (in `etaU`'s order). -/
theorem mul_between {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have h1 := lin_between x hy
  have hc := lin_between c hx
  have hd := lin_between d hx
  rw [mul_comm c a, mul_comm c b, mul_comm c x] at hc
  rw [mul_comm d a, mul_comm d b, mul_comm d x] at hd
  constructor
  · refine le_trans ?_ h1.1
    refine le_min (le_trans ?_ hc.1) (le_trans ?_ hd.1)
    · exact le_min ((min_le_left _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_left _ _))
    · exact le_min ((min_le_left _ _).trans (min_le_right _ _))
        ((min_le_right _ _).trans (min_le_right _ _))
  · refine h1.2.trans ?_
    refine max_le (hc.2.trans ?_) (hd.2.trans ?_)
    · exact max_le ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact max_le ((le_max_right _ _).trans (le_max_left _ _))
        ((le_max_right _ _).trans (le_max_right _ _))

theorem ofFx_mul (a b : ℤ) : ofFx a * ofFx b = ((a * b : ℤ) : ℝ) / 10 ^ 24 := by
  rw [NetSound.ofFx_def, NetSound.ofFx_def]; push_cast; ring

/-- `etaU` encloses `eta·(v − vb)` (`v` exact at `D`, `vb ∈ b`, `eta ∈ dv.eta`). -/
theorem etaU_sound {dv : Dev n r} {v : ℤ} {b : Iv} {η vb : ℝ}
    (he : ofFx dv.eta.1 ≤ η ∧ η ≤ ofFx dv.eta.2) (hb : ofFx b.1 ≤ vb ∧ vb ≤ ofFx b.2) :
    ofFx (etaU dv v b).1 ≤ η * (ofFx v - vb) ∧ η * (ofFx v - vb) ≤ ofFx (etaU dv v b).2 := by
  have hu : ofFx (v - b.2) ≤ ofFx v - vb ∧ ofFx v - vb ≤ ofFx (v - b.1) := by
    rw [NetSound.ofFx_sub, NetSound.ofFx_sub]; constructor <;> linarith [hb.1, hb.2]
  have hm := mul_between he hu
  simp only [ofFx_mul] at hm
  have hD : (0 : ℤ) < NetCheck.D := NetSound.D_pos
  simp only [etaU]
  constructor
  · refine le_trans ?_ hm.1
    have := floorDiv_ofFx (min (min (dv.eta.1 * (v - b.2)) (dv.eta.1 * (v - b.1)))
      (min (dv.eta.2 * (v - b.2)) (dv.eta.2 * (v - b.1)))) NetCheck.D hD
    rw [NetSound.D_eq] at this
    refine this.trans (le_of_eq ?_)
    push_cast
    simp only [min_div_div_right (by positivity : (0 : ℝ) ≤ 10 ^ 24)]
    field_simp
    ring_nf
  · refine hm.2.trans ?_
    have := ceilDiv_ofFx (max (max (dv.eta.1 * (v - b.2)) (dv.eta.1 * (v - b.1)))
      (max (dv.eta.2 * (v - b.2)) (dv.eta.2 * (v - b.1)))) NetCheck.D hD
    rw [NetSound.D_eq] at this
    refine le_trans (le_of_eq ?_) this
    push_cast
    simp only [max_div_div_right (by positivity : (0 : ℝ) ≤ 10 ^ 24)]
    field_simp
    ring_nf

/-- `ovUp` bounds the overdrive with source `v` from above, for every gate in `g`. -/
theorem ovUp_sound {P : Level1T.Params} {T : ℝ} {dv : Dev n r} (hd : DevIn P T dv)
    {g b : Iv} {v : ℤ} {vg vb : ℝ} (hg : vg ≤ ofFx g.2) (hb : ofFx b.1 ≤ vb ∧ vb ≤ ofFx b.2) :
    ov P T vg (ofFx v) vb ≤ ofFx (ovUp dv g v b) := by
  have he := (etaU_sound (v := v) hd.eta hb).1
  simp only [ov, Level1T.vt, ovUp, NetSound.ofFx_sub, NetSound.ofFx_add]
  linarith [hd.vt.1, hd.K.2]

theorem ovDn_sound {P : Level1T.Params} {T : ℝ} {dv : Dev n r} (hd : DevIn P T dv)
    {g b : Iv} {v : ℤ} {vg vb : ℝ} (hg : ofFx g.1 ≤ vg) (hb : ofFx b.1 ≤ vb ∧ vb ≤ ofFx b.2) :
    ofFx (ovDn dv g v b) ≤ ov P T vg (ofFx v) vb := by
  have he := (etaU_sound (v := v) hd.eta hb).2
  simp only [ov, Level1T.vt, ovDn, NetSound.ofFx_sub, NetSound.ofFx_add]
  linarith [hd.vt.2, hd.K.1]

/-! ## The rounded `core` -/

theorem core_fx (k d x lam : ℤ) :
    core (ofFx k) (ofFx d) (ofFx x) (ofFx lam) = (coreNum k d x lam : ℝ) / (2 * 10 ^ 60) := by
  unfold core coreNum
  have hd : ofFx d ≤ 0 ↔ d ≤ 0 := by
    rw [← NetSound.ofFx_le (b := 0)]; simp [NetSound.ofFx_def]
  have hxd : ofFx x < ofFx d ↔ x < d := by
    rw [lt_iff_not_ge, lt_iff_not_ge, NetSound.ofFx_le]
  by_cases h1 : d ≤ 0
  · simp [h1, hd.2 h1]
  · have h1' : ¬ ofFx d ≤ 0 := fun h => h1 (hd.1 h)
    rw [if_neg h1', if_neg h1]
    by_cases h2 : x < d
    · rw [if_pos (hxd.2 h2), if_pos h2]
      simp only [NetSound.ofFx_def, D2, NetSound.D_eq]
      push_cast
      field_simp
      ring
    · rw [if_neg (fun h => h2 (hxd.1 h)), if_neg h2]
      simp only [NetSound.ofFx_def, D2, NetSound.D_eq]
      push_cast
      field_simp
      ring

theorem coreUp_sound (k d x lam : ℤ) :
    core (ofFx k) (ofFx d) (ofFx x) (ofFx lam) ≤ ofFx (coreUp k d x lam) := by
  rw [core_fx]
  have := ceilDiv_ofFx (coreNum k d x lam) (2 * D4) (by simp [D4, NetCheck.D])
  refine le_trans (le_of_eq ?_) this
  simp only [D4, NetSound.D_eq]
  push_cast
  field_simp
  ring

theorem coreDn_sound (k d x lam : ℤ) :
    ofFx (coreDn k d x lam) ≤ core (ofFx k) (ofFx d) (ofFx x) (ofFx lam) := by
  rw [core_fx]
  have := floorDiv_ofFx (coreNum k d x lam) (2 * D4) (by simp [D4, NetCheck.D])
  refine this.trans (le_of_eq ?_)
  simp only [D4, NetSound.D_eq]
  push_cast
  field_simp
  ring

/-! ## Terminal values and the drain current on a node box -/

/-- Terminal values on a node box (free nodes in `Y`, rails by their source on the parameter
box, ground `0`). -/
theorem tv_sound (N : Netlist n r nx) {Bx : NetCheck.Box} {p : Params nx} (hp : NetSound.InBox Bx p)
    {Y : List Iv} (hY : Y.length = n) {v : Fin n → ℝ} (hv : InR (loF n Y) (hiF n Y) v)
    (t : Node n r) :
    ofFx (tv N Bx Y t).1 ≤ volt N p v t ∧ volt N p v t ≤ ofFx (tv N Bx Y t).2 := by
  cases t with
  | gnd => simp [tv, volt, NetSound.ofFx_def]
  | free i => exact hv i
  | rail j =>
    simp only [tv, volt]
    cases hs : N.railVal j with
    | const c =>
      simp only [srcIv, constIv, srcVal]
      have hc : ((c : ℚ) : ℝ) = (c.num : ℝ) / (c.den : ℝ) := by rw [Rat.cast_def]
      have hden : (0 : ℤ) < (c.den : ℤ) := by exact_mod_cast c.den_pos
      constructor
      · refine (floorDiv_ofFx _ _ hden).trans (le_of_eq ?_)
        rw [hc, NetSound.D_eq]; push_cast; field_simp <;> norm_num
      · refine le_trans (le_of_eq ?_) (ceilDiv_ofFx _ _ hden)
        rw [hc, NetSound.D_eq]; push_cast; field_simp <;> norm_num
    | ext k =>
      simp only [srcIv, srcVal, boxAt]
      have hk := hp.coord (7 + k.val) (by omega)
      rw [pvec_ext] at hk
      exact hk

/-- NMOS-normalised terminal values of a device on a node box. -/
theorem norm_sound (N : Netlist n r nx) {Bx : NetCheck.Box} {p : Params nx}
    (hp : NetSound.InBox Bx p) {Y : List Iv} (hY : Y.length = n) {v : Fin n → ℝ}
    (hv : InR (loF n Y) (hiF n Y) v) (dv : Dev n r) (t : Node n r) :
    let I := match dv.pol with
      | .n => tv N Bx Y t
      | .p => negIv (tv N Bx Y t)
    ofFx I.1 ≤ sgn dv.pol * volt N p v t ∧ sgn dv.pol * volt N p v t ≤ ofFx I.2 := by
  have h := tv_sound N hp hY hv t
  cases hpol : dv.pol with
  | n => simp only [sgn, one_mul]; exact h
  | p =>
    simp only [negIv, sgn, NetSound.ofFx_neg, neg_one_mul]
    constructor <;> linarith [h.1, h.2]

/-! ## The corner enclosure in fixed point -/

theorem cornerHi_le (dv : Dev n r) (d g s b : Iv) :
    cornerHi (ofFx dv.k.1) (ofFx dv.k.2) (ofFx dv.lam.1) (ofFx dv.lam.2)
      (ofFx (ovDn dv g d.2 b)) (ofFx (ovUp dv g s.1 b)) (ofFx d.2) (ofFx s.1) ≤
      ofFx (corner dv d g s b).2 := by
  unfold cornerHi corner
  by_cases h : s.1 ≤ d.2
  · rw [if_pos (NetSound.ofFx_le.2 h), if_pos h, ← NetSound.ofFx_sub]
    exact coreUp_sound _ _ _ _
  · rw [if_neg (fun h' => h (NetSound.ofFx_le.1 h')), if_neg h, ← NetSound.ofFx_sub,
      NetSound.ofFx_neg]
    exact neg_le_neg (coreDn_sound _ _ _ _)

theorem le_cornerLo (dv : Dev n r) (d g s b : Iv) :
    ofFx (corner dv d g s b).1 ≤
      cornerLo (ofFx dv.k.1) (ofFx dv.k.2) (ofFx dv.lam.1) (ofFx dv.lam.2)
        (ofFx (ovDn dv g s.2 b)) (ofFx (ovUp dv g d.1 b)) (ofFx d.1) (ofFx s.2) := by
  unfold cornerLo corner
  by_cases h : s.2 ≤ d.1
  · rw [if_pos (NetSound.ofFx_le.2 h), if_pos h, ← NetSound.ofFx_sub]
    exact coreDn_sound _ _ _ _
  · rw [if_neg (fun h' => h (NetSound.ofFx_le.1 h')), if_neg h, ← NetSound.ofFx_sub,
      NetSound.ofFx_neg]
    exact neg_le_neg (coreUp_sound _ _ _ _)

/-- The NMOS-normalised channel current on a box lies in `corner`. -/
theorem chan_in_corner {P : Level1T.Params} {T : ℝ} {dv : Dev n r} (hd : DevIn P T dv)
    (hk0 : 0 ≤ dv.k.1) (hl0 : 0 ≤ dv.lam.1) (he0 : 0 ≤ dv.eta.1) {d g s b : Iv}
    {vd vg vs vb : ℝ} (hvd : ofFx d.1 ≤ vd ∧ vd ≤ ofFx d.2) (hvg : ofFx g.1 ≤ vg ∧ vg ≤ ofFx g.2)
    (hvs : ofFx s.1 ≤ vs ∧ vs ≤ ofFx s.2) (hvb : ofFx b.1 ≤ vb ∧ vb ≤ ofFx b.2) :
    ofFx (corner dv d g s b).1 ≤ chanCur P T vd vg vs vb ∧
      chanCur P T vd vg vs vb ≤ ofFx (corner dv d g s b).2 := by
  have hkL0 : (0 : ℝ) ≤ ofFx dv.k.1 := NetSound.ofFx_nonneg.2 hk0
  have hk : 0 ≤ Level1T.kT P T := hkL0.trans hd.k.1
  have hl : 0 ≤ P.lam := (NetSound.ofFx_nonneg.2 hl0).trans hd.lam.1
  have he : 0 ≤ P.eta := (NetSound.ofFx_nonneg.2 he0).trans hd.eta.1
  constructor
  · refine (le_cornerLo dv d g s b).trans ?_
    exact chanCur_ge_corner hk hl he hvd.1 hvs.2 hkL0 hd.k.1 hd.k.2 hd.lam.1 hd.lam.2
      (ovDn_sound hd hvg.1 hvb) (ovUp_sound hd hvg.2 hvb)
  · refine le_trans ?_ (cornerHi_le dv d g s b)
    exact chanCur_le_corner hk hl he hvd.2 hvs.1 hkL0 hd.k.1 hd.k.2 hd.lam.1 hd.lam.2
      (ovDn_sound hd hvg.1 hvb) (ovUp_sound hd hvg.2 hvb)

/-! ## Elements of a passing leaf -/

theorem mos_ok_of_mem {N : Netlist n r nx} (hmos : N.mosList.all mosOk = true)
    {nm : String} {md : ModelId} {pol : Pol} {d g s b : Node n r} {wl l : ℚ}
    (he : Elem.mos nm md pol d g s b wl l ∈ N.elems) :
    0 < l.num ∧ 0 < wl.num ∧ b.idx = none := by
  have hM : (⟨nm, pol, d, g, s, b, wl, l⟩ : Mos n r) ∈ N.mosList :=
    List.mem_filterMap.2 ⟨_, he, rfl⟩
  exact mosOk_spec (List.all_eq_true.1 hmos _ hM)

/-- The element map of `prep`. -/
def prepOne (N : Netlist n r nx) (B : NetCheck.Box) (th : Iv) : Elem n r nx → ENum n r :=
  fun e =>
    match e with
    | .mos _ _ pol d g s b wl l => .mos (devOf N B th pol d g s b wl l)
    | .res _ a b g => .res a b g
    | .isrc _ a b v => .isrc a b (srcIv B v)
    | .cap _ _ _ _ => .other

theorem prep_eq (N : Netlist n r nx) (B : NetCheck.Box) (th : Iv) :
    prep N B th = N.elems.map (prepOne N B th) := rfl

theorem devsOk_mem {N : Netlist n r nx} {B : NetCheck.Box} {th : Iv}
    (h : devsOk (prep N B th) = true) {nm : String} {md : ModelId} {pol : Pol}
    {d g s b : Node n r} {wl l : ℚ} (he : Elem.mos nm md pol d g s b wl l ∈ N.elems) :
    0 ≤ (devOf N B th pol d g s b wl l).k.1 ∧ 0 ≤ (devOf N B th pol d g s b wl l).lam.1 ∧
      0 ≤ (devOf N B th pol d g s b wl l).eta.1 := by
  have hm : ENum.mos (devOf N B th pol d g s b wl l) ∈ prep N B th := by
    rw [prep_eq]; exact List.mem_map.2 ⟨_, he, rfl⟩
  have := List.all_eq_true.1 h _ hm
  simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using this

/-- The drain current of a MOS of the netlist on a node box lies in `drainCur`. -/
theorem drainCur_sound (N : Netlist n r nx) {Bx : NetCheck.Box} {p : Params nx}
    (hBx : Bx.length = 7 + nx) (ht0 : t0Ok N = true) (hpre : leafPre N Bx = true)
    (hp : NetSound.InBox Bx p) (hmu : ∀ pol, 0 ≤ (Bx.getD (polBase pol) (0, 0)).1)
    (hmos : N.mosList.all mosOk = true) (hdev : devsOk (prep N Bx (leafTheta N Bx)) = true)
    {Y : List Iv} (hY : Y.length = n) {v : Fin n → ℝ} (hv : InR (loF n Y) (hiF n Y) v)
    {nm : String} {md : ModelId} {pol : Pol} {d g s b : Node n r} {wl l : ℚ}
    (he : Elem.mos nm md pol d g s b wl l ∈ N.elems) :
    ofFx (drainCur N Bx Y (devOf N Bx (leafTheta N Bx) pol d g s b wl l)).1 ≤
        mosDrainCur (devParams N p pol wl l) pol p.T (volt N p v d) (volt N p v g)
          (volt N p v s) (volt N p v b) ∧
      mosDrainCur (devParams N p pol wl l) pol p.T (volt N p v d) (volt N p v g)
          (volt N p v s) (volt N p v b) ≤
        ofFx (drainCur N Bx Y (devOf N Bx (leafTheta N Bx) pol d g s b wl l)).2 := by
  obtain ⟨hl, hwl, _⟩ := mos_ok_of_mem hmos he
  set dv := devOf N Bx (leafTheta N Bx) pol d g s b wl l with hdv
  have hd : DevIn (devParams N p pol wl l) p.T dv := devIn N hBx ht0 hpre hp hwl hl (hmu pol)
  obtain ⟨hk0, hl0, he0⟩ := devsOk_mem hdev he
  have hpol : dv.pol = pol := rfl
  have nd := norm_sound N hp hY hv dv d
  have ng := norm_sound N hp hY hv dv g
  have ns := norm_sound N hp hY hv dv s
  have nb := norm_sound N hp hY hv dv b
  rw [hpol] at nd ng ns nb
  have hc := chan_in_corner hd hk0 hl0 he0 nd ng ns nb (P := devParams N p pol wl l) (T := p.T)
  have e1 : dv.d = d := rfl
  have e2 : dv.g = g := rfl
  have e3 : dv.s = s := rfl
  have e4 : dv.b = b := rfl
  simp only [drainCur, States.norm, hpol, mosDrainCur, e1, e2, e3, e4]
  cases pol with
  | n =>
    simp only [sgn, one_mul] at hc ⊢
    exact hc
  | p =>
    simp only [sgn, neg_one_mul, negIv, NetSound.ofFx_neg] at hc ⊢
    constructor <;> linarith [hc.1, hc.2]

/-! ## Rows -/

theorem onI_iff (t : Node n r) {i : ℕ} (hi : i < n) : onI t i = true ↔ t = .free ⟨i, hi⟩ := by
  simp only [onI, beq_iff_eq]
  exact NetSound.idx_eq_some_iff t ⟨i, hi⟩

theorem ite_onI (t : Node n r) {i : ℕ} (hi : i < n) (x : ℝ) :
    (if t = .free ⟨i, hi⟩ then x else 0) = if onI t i = true then x else 0 := by
  by_cases h : t = .free ⟨i, hi⟩
  · rw [if_pos h, if_pos ((onI_iff t hi).2 h)]
  · rw [if_neg h, if_neg (fun h' => h ((onI_iff t hi).1 h'))]

/-- `rowAdd` against `[a = i]·x − [b = i]·x`. -/
theorem rowAdd_sound {acc c : Iv} {a b : Node n r} {i : ℕ} {x A : ℝ}
    (hA : ofFx acc.1 ≤ A ∧ A ≤ ofFx acc.2) (hx : ofFx c.1 ≤ x ∧ x ≤ ofFx c.2) :
    ofFx (rowAdd acc c a b i).1 ≤
        A + ((if onI a i = true then x else 0) - (if onI b i = true then x else 0)) ∧
      A + ((if onI a i = true then x else 0) - (if onI b i = true then x else 0)) ≤
        ofFx (rowAdd acc c a b i).2 := by
  unfold rowAdd
  cases onI a i <;> cases onI b i <;>
    simp [addIv, negIv, NetSound.ofFx_add, NetSound.ofFx_neg] <;>
    constructor <;> linarith [hA.1, hA.2, hx.1, hx.2]

theorem srcIv_sound {Bx : NetCheck.Box} {p : Params nx} (hp : NetSound.InBox Bx p)
    (sv : SrcVal nx) : ofFx (srcIv Bx sv).1 ≤ srcVal p sv ∧ srcVal p sv ≤ ofFx (srcIv Bx sv).2 := by
  cases sv with
  | const c =>
    simp only [srcIv, constIv, srcVal]
    have hc : ((c : ℚ) : ℝ) = (c.num : ℝ) / (c.den : ℝ) := by rw [Rat.cast_def]
    have hden : (0 : ℤ) < (c.den : ℤ) := by exact_mod_cast c.den_pos
    constructor
    · refine (floorDiv_ofFx _ _ hden).trans (le_of_eq ?_)
      rw [hc, NetSound.D_eq]; push_cast; field_simp <;> norm_num
    · refine le_trans (le_of_eq ?_) (ceilDiv_ofFx _ _ hden)
      rw [hc, NetSound.D_eq]; push_cast; field_simp <;> norm_num
  | ext k =>
    simp only [srcIv, srcVal, boxAt]
    have hk := hp.coord (7 + k.val) (by omega)
    rw [pvec_ext] at hk
    exact hk

/-- The resistor current `g·(Va − Vb)` lies in `resCur` (`g > 0`). -/
theorem resCur_sound (N : Netlist n r nx) {Bx : NetCheck.Box} {p : Params nx}
    (hp : NetSound.InBox Bx p) {Y : List Iv} (hY : Y.length = n) {v : Fin n → ℝ}
    (hv : InR (loF n Y) (hiF n Y) v) (a b : Node n r) {g : ℚ} (hg : 0 < g.num) :
    ofFx (resCur N Bx Y a b g).1 ≤ (g : ℝ) * (volt N p v a - volt N p v b) ∧
      (g : ℝ) * (volt N p v a - volt N p v b) ≤ ofFx (resCur N Bx Y a b g).2 := by
  have ha := tv_sound N hp hY hv a
  have hb := tv_sound N hp hY hv b
  have hgc : (g : ℝ) = (g.num : ℝ) / (g.den : ℝ) := by rw [Rat.cast_def]
  have hgd : (0 : ℤ) < (g.den : ℤ) := by exact_mod_cast g.den_pos
  have hgp : (0 : ℝ) < (g : ℝ) := by exact_mod_cast Rat.num_pos.1 hg
  have e1 : ((g.num * ((tv N Bx Y a).1 - (tv N Bx Y b).2) : ℤ) : ℝ) / (g.den : ℤ) / 10 ^ 12 =
      (g : ℝ) * ofFx ((tv N Bx Y a).1 - (tv N Bx Y b).2) := by
    rw [hgc, NetSound.ofFx_def]; push_cast; field_simp <;> norm_num
  have e2 : ((g.num * ((tv N Bx Y a).2 - (tv N Bx Y b).1) : ℤ) : ℝ) / (g.den : ℤ) / 10 ^ 12 =
      (g : ℝ) * ofFx ((tv N Bx Y a).2 - (tv N Bx Y b).1) := by
    rw [hgc, NetSound.ofFx_def]; push_cast; field_simp <;> norm_num
  simp only [resCur]
  constructor
  · refine (floorDiv_ofFx _ _ hgd).trans ?_
    rw [e1, NetSound.ofFx_sub]
    exact mul_le_mul_of_nonneg_left (by linarith [ha.1, hb.2]) hgp.le
  · refine le_trans ?_ (ceilDiv_ofFx _ _ hgd)
    rw [e2, NetSound.ofFx_sub]
    exact mul_le_mul_of_nonneg_left (by linarith [ha.2, hb.1]) hgp.le

/-- One element's term of row `i`. -/
theorem rowTerm_sound (N : Netlist n r nx) {Bx : NetCheck.Box} {p : Params nx}
    (hBx : Bx.length = 7 + nx) (ht0 : t0Ok N = true) (hpre : leafPre N Bx = true)
    (hp : NetSound.InBox Bx p) (hmu : ∀ pol, 0 ≤ (Bx.getD (polBase pol) (0, 0)).1)
    (hmos : N.mosList.all mosOk = true) (hres : N.elems.all resOk = true)
    (hdev : devsOk (prep N Bx (leafTheta N Bx)) = true)
    {Y : List Iv} (hY : Y.length = n) {v : Fin n → ℝ} (hv : InR (loF n Y) (hiF n Y) v)
    {i : ℕ} (hi : i < n) {e : Elem n r nx} (he : e ∈ N.elems) {acc : Iv} {A : ℝ}
    (hA : ofFx acc.1 ≤ A ∧ A ≤ ofFx acc.2) :
    ofFx (rowTerm N Bx Y i acc (prepOne N Bx (leafTheta N Bx) e)).1 ≤
        A + elemOut N p (volt N p v) ⟨i, hi⟩ e ∧
      A + elemOut N p (volt N p v) ⟨i, hi⟩ e ≤
        ofFx (rowTerm N Bx Y i acc (prepOne N Bx (leafTheta N Bx) e)).2 := by
  cases e with
  | mos nm md pol d g s b wl l =>
    have hI := drainCur_sound N hBx ht0 hpre hp hmu hmos hdev hY hv he
    have e1 : (States.devOf N Bx (leafTheta N Bx) pol d g s b wl l).d = d := rfl
    have e3 : (States.devOf N Bx (leafTheta N Bx) pol d g s b wl l).s = s := rfl
    simp only [prepOne, rowTerm, elemOut, ite_onI _ hi, e1, e3]
    by_cases hds : (onI d i == onI s i) = true
    · rw [if_pos hds]
      have : onI d i = onI s i := by simpa using hds
      rw [this, sub_self, add_zero]
      exact hA
    · rw [if_neg hds]
      exact rowAdd_sound hA hI
  | res nm a b g =>
    have hg : 0 < g.num := by
      have := List.all_eq_true.1 hres _ he
      simpa [resOk] using this
    have hx := resCur_sound N hp hY hv a b hg
    have e : ((if a = .free ⟨i, hi⟩ then (g : ℝ) * (volt N p v a - volt N p v b) else 0) +
        (if b = .free ⟨i, hi⟩ then (g : ℝ) * (volt N p v b - volt N p v a) else 0)) =
        (if onI a i = true then (g : ℝ) * (volt N p v a - volt N p v b) else 0) -
        (if onI b i = true then (g : ℝ) * (volt N p v a - volt N p v b) else 0) := by
      rw [ite_onI _ hi, ite_onI _ hi]
      split_ifs <;> ring
    simp only [prepOne, rowTerm, elemOut]
    rw [e]
    by_cases hab : (onI a i == onI b i) = true
    · rw [if_pos hab]
      have : onI a i = onI b i := by simpa using hab
      rw [this, sub_self, add_zero]
      exact hA
    · rw [if_neg hab]
      exact rowAdd_sound hA hx
  | isrc nm a b val =>
    have hx := srcIv_sound hp val
    simp only [prepOne, rowTerm, elemOut, ite_onI _ hi]
    exact rowAdd_sound hA hx
  | cap nm a b c =>
    simp only [prepOne, rowTerm, elemOut, add_zero]
    exact hA

theorem rowFold_sound (N : Netlist n r nx) {Bx : NetCheck.Box} {p : Params nx}
    (hBx : Bx.length = 7 + nx) (ht0 : t0Ok N = true) (hpre : leafPre N Bx = true)
    (hp : NetSound.InBox Bx p) (hmu : ∀ pol, 0 ≤ (Bx.getD (polBase pol) (0, 0)).1)
    (hmos : N.mosList.all mosOk = true) (hres : N.elems.all resOk = true)
    (hdev : devsOk (prep N Bx (leafTheta N Bx)) = true)
    {Y : List Iv} (hY : Y.length = n) {v : Fin n → ℝ} (hv : InR (loF n Y) (hiF n Y) v)
    {i : ℕ} (hi : i < n) :
    ∀ (es : List (Elem n r nx)) (acc : Iv) (A : ℝ), (∀ e ∈ es, e ∈ N.elems) →
      (ofFx acc.1 ≤ A ∧ A ≤ ofFx acc.2) →
      ofFx ((es.map (prepOne N Bx (leafTheta N Bx))).foldl (rowTerm N Bx Y i) acc).1 ≤
          A + (es.map fun e => elemOut N p (volt N p v) ⟨i, hi⟩ e).sum ∧
        A + (es.map fun e => elemOut N p (volt N p v) ⟨i, hi⟩ e).sum ≤
          ofFx ((es.map (prepOne N Bx (leafTheta N Bx))).foldl (rowTerm N Bx Y i) acc).2
  | [], acc, A, _, hA => by simpa using hA
  | e :: es, acc, A, hes, hA => by
    have h1 := rowTerm_sound N hBx ht0 hpre hp hmu hmos hres hdev hY hv hi
      (hes e (List.mem_cons_self)) hA
    have h2 := rowFold_sound N hBx ht0 hpre hp hmu hmos hres hdev hY hv hi es _ _
      (fun e' he' => hes e' (List.mem_cons_of_mem _ he')) h1
    simp only [List.map_cons, List.foldl_cons, List.sum_cons]
    rw [← add_assoc]
    exact h2

theorem exclStage (N : Netlist n r nx) : ExclStage N := by
  intro Bx Y i hi hBx hmos hres ht0 hmu hpre hdev hY hx p hp v hv
  simp only [exclOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hx
  have hrow := rowFold_sound N hBx ht0 hpre hp hmu hmos hres hdev hY hv hi N.elems (0, 0) 0
    (fun _ h => h) (by simp [NetSound.ofFx_def])
  have e : rowIv N Bx (prep N Bx (leafTheta N Bx)) Y i =
      (N.elems.map (prepOne N Bx (leafTheta N Bx))).foldl (rowTerm N Bx Y i) (0, 0) := by
    rw [rowIv, prep_eq]
  rw [← e, zero_add] at hrow
  intro h0
  have hres' : residual N p v ⟨i, hi⟩ =
      (N.elems.map fun e => elemOut N p (volt N p v) ⟨i, hi⟩ e).sum := rfl
  rw [hres'] at h0
  rw [h0] at hrow
  rcases hx.2 with hlo | hhi
  · have := NetSound.ofFx_le.1 (show ofFx (rowIv N Bx (prep N Bx (leafTheta N Bx)) Y i).1 ≤ ofFx 0
      by rw [show ofFx 0 = 0 by simp [NetSound.ofFx_def]]; exact hrow.1)
    omega
  · have := NetSound.ofFx_le.1 (show ofFx 0 ≤ ofFx (rowIv N Bx (prep N Bx (leafTheta N Bx)) Y i).2
      by rw [show ofFx 0 = 0 by simp [NetSound.ofFx_def]]; exact hrow.2)
    omega

/-! ## `UniqStage`: the hull data of a device -/

/-- The real hull data of a device on the NMOS-normalised box `(d, g, s, b)` (§14.8.3). -/
noncomputable def hdOf (dv : Dev n r) (d g s b : Iv) : Net.SlopeHull.HullData where
  kL := ofFx dv.k.1
  kH := ofFx dv.k.2
  lL := ofFx dv.lam.1
  lH := ofFx dv.lam.2
  eL := ofFx dv.eta.1
  eH := ofFx dv.eta.2
  aL := ofFx (ovDn dv g s.2 b)
  aH := ofFx (ovUp dv g s.1 b)
  cL := ofFx (g.1 - d.2 - dv.vt.2 + dv.K.1 - (etaU dv s.2 b).2)
  cH := ofFx (g.2 - d.1 - dv.vt.1 + dv.K.2 - (etaU dv s.1 b).1)
  aL' := ofFx (ovDn dv g d.2 b)
  aH' := ofFx (ovUp dv g d.1 b)
  cL' := ofFx (g.1 - s.2 - dv.vt.2 + dv.K.1 - (etaU dv d.2 b).2)
  cH' := ofFx (g.2 - s.1 - dv.vt.1 + dv.K.2 - (etaU dv d.1 b).1)

theorem hullOK_of {P : Level1T.Params} {T : ℝ} {dv : Dev n r} (hd : DevIn P T dv)
    (hk0 : 0 ≤ dv.k.1) (hl0 : 0 ≤ dv.lam.1) (he0 : 0 ≤ dv.eta.1) {d g s b : Iv} {vb : ℝ}
    (hvb : ofFx b.1 ≤ vb ∧ vb ≤ ofFx b.2) :
    Net.SlopeHull.HullOK P T vb (ofFx d.1) (ofFx d.2) (ofFx g.1) (ofFx g.2) (ofFx s.1)
      (ofFx s.2) (hdOf dv d g s b) := by
  have eUp : ∀ v w : ℤ, g.2 - w - dv.vt.1 + dv.K.2 - (etaU dv v b).1 =
      ovUp dv g v b - (w - v) := fun v w => by simp only [ovUp]; ring
  have eDn : ∀ v w : ℤ, g.1 - w - dv.vt.2 + dv.K.1 - (etaU dv v b).2 =
      ovDn dv g v b - (w - v) := fun v w => by simp only [ovDn]; ring
  exact
    { kL0 := NetSound.ofFx_nonneg.2 hk0, kL_le := hd.k.1, le_kH := hd.k.2
      lL0 := NetSound.ofFx_nonneg.2 hl0, lL_le := hd.lam.1, le_lH := hd.lam.2
      eL0 := NetSound.ofFx_nonneg.2 he0, eL_le := hd.eta.1, le_eH := hd.eta.2
      aH := ovUp_sound hd le_rfl hvb
      aL := ovDn_sound hd le_rfl hvb
      cH := by
        show _ ≤ ofFx (g.2 - d.1 - dv.vt.1 + dv.K.2 - (etaU dv s.1 b).1)
        rw [eUp, NetSound.ofFx_sub, NetSound.ofFx_sub]
        linarith [ovUp_sound (v := s.1) hd (le_refl (ofFx g.2)) hvb]
      cL := by
        show ofFx (g.1 - d.2 - dv.vt.2 + dv.K.1 - (etaU dv s.2 b).2) ≤ _
        rw [eDn, NetSound.ofFx_sub, NetSound.ofFx_sub]
        linarith [ovDn_sound (v := s.2) hd (le_refl (ofFx g.1)) hvb]
      aH' := ovUp_sound hd le_rfl hvb
      aL' := ovDn_sound hd le_rfl hvb
      cH' := by
        show _ ≤ ofFx (g.2 - s.1 - dv.vt.1 + dv.K.2 - (etaU dv d.1 b).1)
        rw [eUp, NetSound.ofFx_sub, NetSound.ofFx_sub]
        linarith [ovUp_sound (v := d.1) hd (le_refl (ofFx g.2)) hvb]
      cL' := by
        show ofFx (g.1 - s.2 - dv.vt.2 + dv.K.1 - (etaU dv d.2 b).2) ≤ _
        rw [eDn, NetSound.ofFx_sub, NetSound.ofFx_sub]
        linarith [ovDn_sound (v := d.2) hd (le_refl (ofFx g.1)) hvb] }

/-! ## `UniqStage`: the rounded slope intervals contain the real ones -/

theorem ofFx_mono : Monotone ofFx := fun _ _ h => NetSound.ofFx_le.2 h

theorem ofFx_pos_min (a x : ℤ) :
    ofFx (States.pos (min a x)) = Net.SlopeHull.pos (min (ofFx a) (ofFx x)) := by
  simp only [States.pos, Net.SlopeHull.pos, ofFx_mono.map_max, ofFx_mono.map_min]
  simp [NetSound.ofFx_def]

theorem ofFx_pos (a : ℤ) : ofFx (States.pos a) = Net.SlopeHull.pos (ofFx a) := by
  simp only [States.pos, Net.SlopeHull.pos, ofFx_mono.map_max]
  simp [NetSound.ofFx_def]

theorem ofFx_max0 (a : ℤ) : ofFx (max 0 a) = max 0 (ofFx a) := by
  rw [ofFx_mono.map_max]; simp [NetSound.ofFx_def]

/-- `gmgd` rounds outward from the real `gmLo/gmHi/gdLo/gdHi`. -/
theorem gmgd_wider (dv : Dev n r) (xL xH aL aH cL cH : ℤ) :
    ofFx (gmgd dv xL xH aL aH cL cH).1.1 ≤
        Net.SlopeHull.gmLo (ofFx dv.k.1) (ofFx dv.lam.1) (ofFx aL) (ofFx xL) ∧
      Net.SlopeHull.gmHi (ofFx dv.k.2) (ofFx dv.lam.2) (ofFx aH) (ofFx xH) ≤
        ofFx (gmgd dv xL xH aL aH cL cH).1.2 ∧
      ofFx (gmgd dv xL xH aL aH cL cH).2.1 ≤
        Net.SlopeHull.gdLo (ofFx dv.k.1) (ofFx dv.lam.1) (ofFx aL) (ofFx cL) (ofFx xL) ∧
      Net.SlopeHull.gdHi (ofFx dv.k.2) (ofFx dv.lam.2) (ofFx aH) (ofFx cH) (ofFx xH) ≤
        ofFx (gmgd dv xL xH aL aH cL cH).2.2 := by
  have hD3 : (0 : ℤ) < D3 := by simp [D3, NetCheck.D]
  have h2D3 : (0 : ℤ) < 2 * D3 := by simp [D3, NetCheck.D]
  simp only [gmgd, Net.SlopeHull.gmLo, Net.SlopeHull.gmHi, Net.SlopeHull.gdLo,
    Net.SlopeHull.gdHi, ← ofFx_pos_min, ← ofFx_pos]
  refine ⟨(floorDiv_ofFx _ _ hD3).trans (le_of_eq ?_), le_trans (le_of_eq ?_) (ceilDiv_ofFx _ _ hD3),
    (floorDiv_ofFx _ _ h2D3).trans (le_of_eq ?_), le_trans (le_of_eq ?_) (ceilDiv_ofFx _ _ h2D3)⟩ <;>
  · simp only [NetSound.ofFx_def, D2, D3, NetSound.D_eq]
    push_cast
    field_simp
    ring

/-- `(D + e)·G / D` rounded, against `(1 + e)·g`. -/
theorem etaMul_lo {e G : ℤ} {g : ℝ} (he : 0 ≤ 1 + ofFx e) (hG : ofFx G ≤ g) :
    ofFx (floorDiv ((NetCheck.D + e) * G) NetCheck.D) ≤ (1 + ofFx e) * g := by
  refine (floorDiv_ofFx _ _ NetSound.D_pos).trans ?_
  have e1 : (((NetCheck.D + e) * G : ℤ) : ℝ) / (NetCheck.D : ℤ) / 10 ^ 12 = (1 + ofFx e) * ofFx G := by
    simp only [NetSound.ofFx_def, NetSound.D_eq]; push_cast; field_simp; ring
  rw [e1]
  exact mul_le_mul_of_nonneg_left hG he

theorem etaMul_hi {e G : ℤ} {g : ℝ} (he : 0 ≤ 1 + ofFx e) (hG : g ≤ ofFx G) :
    (1 + ofFx e) * g ≤ ofFx (ceilDiv ((NetCheck.D + e) * G) NetCheck.D) := by
  refine le_trans ?_ (ceilDiv_ofFx _ _ NetSound.D_pos)
  have e1 : (((NetCheck.D + e) * G : ℤ) : ℝ) / (NetCheck.D : ℤ) / 10 ^ 12 = (1 + ofFx e) * ofFx G := by
    simp only [NetSound.ofFx_def, NetSound.D_eq]; push_cast; field_simp; ring
  rw [e1]
  exact mul_le_mul_of_nonneg_left hG he

/-- An integer interval contains a real one. -/
def Wider (q : Iv) (I : ℝ × ℝ) : Prop := ofFx q.1 ≤ I.1 ∧ I.2 ≤ ofFx q.2

theorem mvtFwd_wider (dv : Dev n r) (d g s b : Iv) (he1 : 0 ≤ 1 + ofFx dv.eta.1)
    (he2 : 0 ≤ 1 + ofFx dv.eta.2) :
    let H := hdOf dv d g s b
    let q := mvtFwd dv d g s b
    Wider q.1 (Net.SlopeHull.gdF_lo H (ofFx d.1) (ofFx s.2),
        Net.SlopeHull.gdF_hi H (ofFx d.2) (ofFx s.1)) ∧
      Wider q.2.1 (Net.SlopeHull.gmF_lo H (ofFx d.1) (ofFx s.2),
        Net.SlopeHull.gmF_hi H (ofFx d.2) (ofFx s.1)) ∧
      Wider q.2.2 (-Net.SlopeHull.gdF_hi H (ofFx d.2) (ofFx s.1) -
          (1 + H.eH) * Net.SlopeHull.gmF_hi H (ofFx d.2) (ofFx s.1),
        -Net.SlopeHull.gdF_lo H (ofFx d.1) (ofFx s.2) -
          (1 + H.eL) * Net.SlopeHull.gmF_lo H (ofFx d.1) (ofFx s.2)) := by
  intro H q
  have G := gmgd_wider dv (max 0 (d.1 - s.2)) (d.2 - s.1) (ovDn dv g s.2 b) (ovUp dv g s.1 b)
    (g.1 - d.2 - dv.vt.2 + dv.K.1 - (etaU dv s.2 b).2) (g.2 - d.1 - dv.vt.1 + dv.K.2 - (etaU dv s.1 b).1)
  have xl : ofFx (max 0 (d.1 - s.2)) = Net.SlopeHull.xLf (ofFx d.1) (ofFx s.2) := by
    rw [ofFx_max0, NetSound.ofFx_sub]; rfl
  have xh : ofFx (d.2 - s.1) = Net.SlopeHull.xHf (ofFx d.2) (ofFx s.1) := by
    rw [NetSound.ofFx_sub]; rfl
  rw [xl, xh] at G
  obtain ⟨g1, g2, g3, g4⟩ := G
  simp only [Wider, q, mvtFwd, H, Net.SlopeHull.gdF_lo, Net.SlopeHull.gdF_hi,
    Net.SlopeHull.gmF_lo, Net.SlopeHull.gmF_hi, hdOf]
  have e1 := etaMul_lo he1 g1
  have e2 := etaMul_hi he2 g2
  simp only [NetSound.ofFx_sub, NetSound.ofFx_neg, NetSound.ofFx_add] at g1 g2 g3 g4 e1 e2 ⊢
  refine ⟨⟨g3, g4⟩, ⟨g1, g2⟩, ⟨?_, ?_⟩⟩
  · linarith
  · linarith

theorem mvtRev_wider (dv : Dev n r) (d g s b : Iv) (he1 : 0 ≤ 1 + ofFx dv.eta.1)
    (he2 : 0 ≤ 1 + ofFx dv.eta.2) :
    let H := hdOf dv d g s b
    let q := mvtRev dv d g s b
    Wider q.1 (Net.SlopeHull.gdR_lo H (ofFx d.2) (ofFx s.1) +
          (1 + H.eL) * Net.SlopeHull.gmR_lo H (ofFx d.2) (ofFx s.1),
        Net.SlopeHull.gdR_hi H (ofFx d.1) (ofFx s.2) +
          (1 + H.eH) * Net.SlopeHull.gmR_hi H (ofFx d.1) (ofFx s.2)) ∧
      Wider q.2.1 (-Net.SlopeHull.gmR_hi H (ofFx d.1) (ofFx s.2),
        -Net.SlopeHull.gmR_lo H (ofFx d.2) (ofFx s.1)) ∧
      Wider q.2.2 (-Net.SlopeHull.gdR_hi H (ofFx d.1) (ofFx s.2),
        -Net.SlopeHull.gdR_lo H (ofFx d.2) (ofFx s.1)) := by
  intro H q
  have G := gmgd_wider dv (max 0 (s.1 - d.2)) (s.2 - d.1) (ovDn dv g d.2 b) (ovUp dv g d.1 b)
    (g.1 - s.2 - dv.vt.2 + dv.K.1 - (etaU dv d.2 b).2) (g.2 - s.1 - dv.vt.1 + dv.K.2 - (etaU dv d.1 b).1)
  have xl : ofFx (max 0 (s.1 - d.2)) = Net.SlopeHull.xLr (ofFx d.2) (ofFx s.1) := by
    rw [ofFx_max0, NetSound.ofFx_sub]; rfl
  have xh : ofFx (s.2 - d.1) = Net.SlopeHull.xHr (ofFx d.1) (ofFx s.2) := by
    rw [NetSound.ofFx_sub]; rfl
  rw [xl, xh] at G
  obtain ⟨g1, g2, g3, g4⟩ := G
  simp only [Wider, q, mvtRev, H, Net.SlopeHull.gdR_lo, Net.SlopeHull.gdR_hi,
    Net.SlopeHull.gmR_lo, Net.SlopeHull.gmR_hi, hdOf, negIv]
  have e1 := etaMul_lo he1 g1
  have e2 := etaMul_hi he2 g2
  simp only [NetSound.ofFx_sub, NetSound.ofFx_neg, NetSound.ofFx_add] at g1 g2 g3 g4 e1 e2 ⊢
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem hull_wider {f v : Iv} {F R : ℝ × ℝ} (hf : Wider f F) (hv : Wider v R) :
    Wider (States.hull f v) (min F.1 R.1, max F.2 R.2) := by
  simp only [Wider, States.hull, ofFx_mono.map_min, ofFx_mono.map_max] at hf hv ⊢
  exact ⟨min_le_min hf.1 hv.1, max_le_max hf.2 hv.2⟩

/-- `mvt` contains the real hull intervals. -/
theorem mvt_wider (dv : Dev n r) (d g s b : Iv) (he1 : 0 ≤ 1 + ofFx dv.eta.1)
    (he2 : 0 ≤ 1 + ofFx dv.eta.2) {q : Iv × Iv × Iv} (hq : mvt dv d g s b = some q) :
    let H := hdOf dv d g s b
    Wider q.1 (Net.SlopeHull.ivD H (ofFx d.1) (ofFx d.2) (ofFx s.1) (ofFx s.2)) ∧
      Wider q.2.1 (Net.SlopeHull.ivG H (ofFx d.1) (ofFx d.2) (ofFx s.1) (ofFx s.2)) ∧
      Wider q.2.2 (Net.SlopeHull.ivS H (ofFx d.1) (ofFx d.2) (ofFx s.1) (ofFx s.2)) := by
  intro H
  obtain ⟨f1, f2, f3⟩ := mvtFwd_wider dv d g s b he1 he2
  obtain ⟨r1, r2, r3⟩ := mvtRev_wider dv d g s b he1 he2
  simp only [Net.SlopeHull.ivD, Net.SlopeHull.ivG, Net.SlopeHull.ivS, Net.SlopeHull.hull]
  unfold mvt at hq
  by_cases hf : s.1 ≤ d.2
  · have hf' : ofFx s.1 ≤ ofFx d.2 := NetSound.ofFx_le.2 hf
    rw [if_pos hf] at hq
    by_cases hr : d.1 ≤ s.2
    · have hr' : ofFx d.1 ≤ ofFx s.2 := NetSound.ofFx_le.2 hr
      rw [if_pos hr, Option.some.injEq] at hq
      subst hq
      rw [if_pos ⟨hf', hr'⟩, if_pos ⟨hf', hr'⟩, if_pos ⟨hf', hr'⟩]
      exact ⟨hull_wider f1 r1, hull_wider f2 r2, hull_wider f3 r3⟩
    · have hr' : ¬ ofFx d.1 ≤ ofFx s.2 := fun h => hr (NetSound.ofFx_le.1 h)
      rw [if_neg hr, Option.some.injEq] at hq
      subst hq
      rw [if_neg (fun h => hr' h.2), if_pos hf', if_neg (fun h => hr' h.2), if_pos hf',
        if_neg (fun h => hr' h.2), if_pos hf']
      exact ⟨f1, f2, f3⟩
  · have hf' : ¬ ofFx s.1 ≤ ofFx d.2 := fun h => hf (NetSound.ofFx_le.1 h)
    rw [if_neg hf] at hq
    by_cases hr : d.1 ≤ s.2
    · rw [if_pos hr, Option.some.injEq] at hq
      subst hq
      rw [if_neg (fun h => hf' h.1), if_neg hf', if_neg (fun h => hf' h.1), if_neg hf',
        if_neg (fun h => hf' h.1), if_neg hf']
      exact ⟨r1, r2, r3⟩
    · rw [if_neg hr] at hq
      exact absurd hq (by simp)

/-! ## `UniqStage`: the device contract on the region box -/

theorem termSlope2_widen {f : ℝ → ℝ → ℝ → ℝ} {dL dH gL gH sL sH : ℝ}
    {Sd Sg Ss Sd' Sg' Ss' : ℝ × ℝ} (h : Net.SlopeHull.TermSlope2 f dL dH gL gH sL sH Sd Sg Ss)
    (hd : Sd'.1 ≤ Sd.1 ∧ Sd.2 ≤ Sd'.2) (hg : Sg'.1 ≤ Sg.1 ∧ Sg.2 ≤ Sg'.2)
    (hs : Ss'.1 ≤ Ss.1 ∧ Ss.2 ≤ Ss'.2) :
    Net.SlopeHull.TermSlope2 f dL dH gL gH sL sH Sd' Sg' Ss' := by
  obtain ⟨c1, c2, c3⟩ := h
  refine ⟨fun vg vs a b h1 h2 h3 h4 h5 h6 h7 => ?_, fun vd vs a b h1 h2 h3 h4 h5 h6 h7 => ?_,
    fun vd vg a b h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  · have hba : 0 ≤ b - a := sub_nonneg.2 h6
    obtain ⟨l, u⟩ := c1 vg vs a b h1 h2 h3 h4 h5 h6 h7
    exact ⟨(mul_le_mul_of_nonneg_right hd.1 hba).trans l, u.trans (mul_le_mul_of_nonneg_right hd.2 hba)⟩
  · have hba : 0 ≤ b - a := sub_nonneg.2 h6
    obtain ⟨l, u⟩ := c2 vd vs a b h1 h2 h3 h4 h5 h6 h7
    exact ⟨(mul_le_mul_of_nonneg_right hg.1 hba).trans l, u.trans (mul_le_mul_of_nonneg_right hg.2 hba)⟩
  · have hba : 0 ≤ b - a := sub_nonneg.2 h6
    obtain ⟨l, u⟩ := c3 vd vg a b h1 h2 h3 h4 h5 h6 h7
    exact ⟨(mul_le_mul_of_nonneg_right hs.1 hba).trans l, u.trans (mul_le_mul_of_nonneg_right hs.2 hba)⟩

theorem termSlope2_sub {f : ℝ → ℝ → ℝ → ℝ} {dL dH gL gH sL sH dL' dH' gL' gH' sL' sH' : ℝ}
    {Sd Sg Ss : ℝ × ℝ} (h : Net.SlopeHull.TermSlope2 f dL dH gL gH sL sH Sd Sg Ss)
    (h1 : dL ≤ dL') (h2 : dH' ≤ dH) (h3 : gL ≤ gL') (h4 : gH' ≤ gH) (h5 : sL ≤ sL') (h6 : sH' ≤ sH) :
    Net.SlopeHull.TermSlope2 f dL' dH' gL' gH' sL' sH' Sd Sg Ss := by
  obtain ⟨c1, c2, c3⟩ := h
  exact ⟨fun vg vs a b k1 k2 k3 k4 k5 k6 k7 => c1 vg vs a b (h3.trans k1) (k2.trans h4) (h5.trans k3)
      (k4.trans h6) (h1.trans k5) k6 (k7.trans h2),
    fun vd vs a b k1 k2 k3 k4 k5 k6 k7 => c2 vd vs a b (h1.trans k1) (k2.trans h2) (h5.trans k3)
      (k4.trans h6) (h3.trans k5) k6 (k7.trans h4),
    fun vd vg a b k1 k2 k3 k4 k5 k6 k7 => c3 vd vg a b (h1.trans k1) (k2.trans h2) (h3.trans k3)
      (k4.trans h4) (h5.trans k5) k6 (k7.trans h6)⟩

/-- The slope intervals of an element on the region box `H` (from `slopeOne`; zero for a
non-MOS or a rejected MOS, never used then). -/
noncomputable def slOf (N : Netlist n r nx) (Bx : NetCheck.Box) (H : List Iv) (e : Elem n r nx) :
    Net.SlopeHull.TS :=
  match slopeOne N Bx H (prepOne N Bx (leafTheta N Bx) e) with
  | some (.mos _ _ _ pd pg ps) => ⟨(ofFx pd.1, ofFx pd.2), (ofFx pg.1, ofFx pg.2), (ofFx ps.1, ofFx ps.2)⟩
  | _ => ⟨(0, 0), (0, 0), (0, 0)⟩

theorem wider_le {q : Iv} {I : ℝ × ℝ} (h : Wider q I) : ofFx q.1 ≤ I.1 ∧ I.2 ≤ ofFx q.2 := h

/-- **The device contract** of a MOS on the region box (the `DevOK2` the checker certifies). -/
theorem devOK2_of (N : Netlist n r nx) {Bx : NetCheck.Box} {p : Params nx}
    (hBx : Bx.length = 7 + nx) (ht0 : t0Ok N = true) (hpre : leafPre N Bx = true)
    (hp : NetSound.InBox Bx p) (hmu : ∀ pol, 0 ≤ (Bx.getD (polBase pol) (0, 0)).1)
    (hmos : N.mosList.all mosOk = true) (hdev : devsOk (prep N Bx (leafTheta N Bx)) = true)
    {H : List Iv} (hH : H.length = n) (hlh : InR (loF n H) (hiF n H) (loF n H))
    (hhh : InR (loF n H) (hiF n H) (hiF n H)) (e : Elem n r nx) (he : e ∈ N.elems)
    (hs : ∃ x, slopeOne N Bx H (prepOne N Bx (leafTheta N Bx) e) = some x) :
    Net.SlopeHull.DevOK2 N p (loF n H) (hiF n H) (slOf N Bx H) e := by
  cases e with
  | mos nm md pol d g s b wl l =>
    obtain ⟨hl, hwl, hbidx⟩ := mos_ok_of_mem hmos he
    set dv := devOf N Bx (leafTheta N Bx) pol d g s b wl l with hdv
    have hd : DevIn (devParams N p pol wl l) p.T dv := devIn N hBx ht0 hpre hp hwl hl (hmu pol)
    obtain ⟨hk0, hl0, he0⟩ := devsOk_mem hdev he
    have he1 : 0 ≤ 1 + ofFx dv.eta.1 := by linarith [NetSound.ofFx_nonneg.2 he0]
    have he2 : 0 ≤ 1 + ofFx dv.eta.2 := by
      linarith [NetSound.ofFx_nonneg.2 he0, hd.eta.1, hd.eta.2]
    obtain ⟨x, hx⟩ := hs
    simp only [prepOne, slopeOne] at hx
    split at hx
    · rename_i q hq
      have hsl : slOf N Bx H (.mos nm md pol d g s b wl l) =
          ⟨(ofFx q.1.1, ofFx q.1.2), (ofFx q.2.1.1, ofFx q.2.1.2), (ofFx q.2.2.1, ofFx q.2.2.2)⟩ := by
        simp only [slOf, prepOne, slopeOne, hq]
      obtain ⟨w1, w2, w3⟩ := mvt_wider dv _ _ _ _ he1 he2 hq
      -- terminal boxes: the region box's values, against the checker's terminal intervals
      have tl := fun t => tv_sound N hp hH hlh t
      have th := fun t => tv_sound N hp hH hhh t
      have hvb := tv_sound N hp hH hlh b
      show Net.SlopeHull.TermSlope2 _ _ _ _ _ _ _ (slOf N Bx H _).d (slOf N Bx H _).g
        (slOf N Bx H _).s
      rw [hsl]
      have epol : dv.pol = pol := rfl
      have ed : dv.d = d := rfl
      have eg : dv.g = g := rfl
      have es : dv.s = s := rfl
      have eb : dv.b = b := rfl
      simp only [States.norm, epol, ed, eg, es, eb] at w1 w2 w3
      cases pol with
      | n =>
        have hOK := hullOK_of hd hk0 hl0 he0 hvb (d := tv N Bx H d) (g := tv N Bx H g)
          (s := tv N Bx H s)
        have hT := Net.SlopeHull.termSlope2_mos_n (devParams N p .n wl l) p.T (volt N p (loF n H) b)
          _ _ _ _ _ _ _ hOK
        refine termSlope2_widen (termSlope2_sub hT (tl d).1 (th d).2 (tl g).1 (th g).2 (tl s).1
          (th s).2) w1 w2 w3
      | p =>
        have hOK := hullOK_of hd hk0 hl0 he0 (b := negIv (tv N Bx H b)) (vb := -volt N p (loF n H) b)
          (by simp only [negIv, NetSound.ofFx_neg]; constructor <;> linarith [hvb.1, hvb.2])
          (d := negIv (tv N Bx H d)) (g := negIv (tv N Bx H g)) (s := negIv (tv N Bx H s))
        simp only [States.devOf, negIv, NetSound.ofFx_neg] at hOK w1 w2 w3
        have hT := Net.SlopeHull.termSlope2_mos_p (devParams N p .p wl l) p.T (volt N p (loF n H) b)
          _ _ _ _ _ _ _ hOK
        refine termSlope2_widen (termSlope2_sub hT (tl d).1 (th d).2 (tl g).1 (th g).2 (tl s).1
          (th s).2) w1 w2 w3
    · exact absurd hx (by simp)
  | res => trivial
  | isrc => trivial
  | cap => trivial

/-! ## `UniqStage`: slope matrix entries -/

theorem slopeElems_spec (N : Netlist n r nx) (B : NetCheck.Box) (H : List Iv) :
    ∀ (es : List (ENum n r)) (ss : List (SNum n r)), slopeElems N B H es = some ss →
      List.Forall₂ (fun e x => slopeOne N B H e = some x) es ss
  | [], ss, h => by
    simp only [slopeElems, Option.some.injEq] at h
    subst h; exact List.Forall₂.nil
  | e :: es, ss, h => by
    simp only [slopeElems] at h
    split at h
    · rename_i x xs hx hxs
      simp only [Option.some.injEq] at h
      subst h
      exact List.Forall₂.cons hx (slopeElems_spec N B H es xs hxs)
    · exact absurd h (by simp)

theorem ind_cast (t : Node n r) {i : ℕ} (hi : i < n) :
    ((States.ind t i : ℤ) : ℝ) = onN ⟨i, hi⟩ t := by
  simp only [States.ind, onN]
  by_cases h : t = .free ⟨i, hi⟩
  · rw [if_pos ((onI_iff t hi).2 h), if_pos h]; simp
  · rw [if_neg (fun h' => h ((onI_iff t hi).1 h')), if_neg h]; simp

theorem onI_of_onN (t : Node n r) {j : ℕ} (hj : j < n) :
    (if onI t j = true then (1 : ℝ) else 0) = onN ⟨j, hj⟩ t := by
  rw [← ind_cast t hj]; simp only [States.ind]; split_ifs <;> simp

theorem termAdd_sound {acc p : Iv} {sig : ℤ} {t : Node n r} {j : ℕ} (hj : j < n) :
    ofFx (termAdd acc sig t j p).1 = ofFx acc.1 + onN ⟨j, hj⟩ t * ofFx (sgnIv sig p).1 ∧
      ofFx (termAdd acc sig t j p).2 = ofFx acc.2 + onN ⟨j, hj⟩ t * ofFx (sgnIv sig p).2 := by
  simp only [termAdd, ← onI_of_onN t hj]
  split_ifs <;> simp [addIv, NetSound.ofFx_add]

/-- One element's term of slope entry `(i, j)` against `eLo2`/`eHi2`. -/
theorem entryTerm_sound (N : Netlist n r nx) (Bx : NetCheck.Box) (H : List Iv)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hres : N.elems.all resOk = true) {e : Elem n r nx}
    (he : e ∈ N.elems) {x : SNum n r}
    (hx : slopeOne N Bx H (prepOne N Bx (leafTheta N Bx) e) = some x) (acc : Iv) :
    ofFx (entryTerm i j acc x).1 ≤ ofFx acc.1 + Net.SlopeHull.eLo2 (slOf N Bx H) ⟨i, hi⟩ ⟨j, hj⟩ e ∧
      ofFx acc.2 + Net.SlopeHull.eHi2 (slOf N Bx H) ⟨i, hi⟩ ⟨j, hj⟩ e ≤ ofFx (entryTerm i j acc x).2 := by
  cases e with
  | mos nm md pol d g s b wl l =>
    simp only [prepOne, slopeOne] at hx
    split at hx
    · rename_i q hq
      simp only [Option.some.injEq] at hx
      subst hx
      have hsl : slOf N Bx H (.mos nm md pol d g s b wl l) =
          ⟨(ofFx q.1.1, ofFx q.1.2), (ofFx q.2.1.1, ofFx q.2.1.2), (ofFx q.2.2.1, ofFx q.2.2.2)⟩ := by
        simp only [slOf, prepOne, slopeOne, hq]
      have hσ : ((States.ind d i - States.ind s i : ℤ) : ℝ) = onN ⟨i, hi⟩ d - onN ⟨i, hi⟩ s := by
        push_cast; rw [ind_cast d hi, ind_cast s hi]
      simp only [entryTerm, States.devOf, Net.SlopeHull.eLo2, Net.SlopeHull.eHi2, hsl,
        Net.SlopeHull.colLo, Net.SlopeHull.colHi]
      by_cases h0 : (States.ind d i - States.ind s i == 0) = true
      · simp only [h0, ↓reduceIte]
        have h0' : States.ind d i - States.ind s i = 0 := by simpa using h0
        have hσ0 : onN ⟨i, hi⟩ d - onN ⟨i, hi⟩ s = 0 := by rw [← hσ, h0']; simp
        rw [hσ0]; simp
      · simp only [h0, ↓reduceIte, Bool.false_eq_true]
        have a1 := termAdd_sound (acc := acc) (sig := States.ind d i - States.ind s i) (t := d)
          (p := q.1) hj
        have a2 := termAdd_sound (acc := termAdd acc (States.ind d i - States.ind s i) d j q.1)
          (sig := States.ind d i - States.ind s i) (t := g) (p := q.2.1) hj
        have a3 := termAdd_sound (acc := termAdd (termAdd acc (States.ind d i - States.ind s i) d j q.1)
          (States.ind d i - States.ind s i) g j q.2.1) (sig := States.ind d i - States.ind s i) (t := s)
          (p := q.2.2) hj
        rw [a3.1, a2.1, a1.1, a3.2, a2.2, a1.2]
        -- the row factor is `±1`
        have hd01 : States.ind d i = 0 ∨ States.ind d i = 1 := by
          simp only [States.ind]; split_ifs <;> simp
        have hs01 : States.ind s i = 0 ∨ States.ind s i = 1 := by
          simp only [States.ind]; split_ifs <;> simp
        have h0' : States.ind d i - States.ind s i ≠ 0 := by simpa using h0
        rcases hd01 with hd | hd <;> rcases hs01 with hs | hs
        · exact absurd (by rw [hd, hs]; rfl) h0'
        · -- σ = −1
          have hsg : States.ind d i - States.ind s i = -1 := by rw [hd, hs]; rfl
          have hσ1 : onN ⟨i, hi⟩ d - onN ⟨i, hi⟩ s = -1 := by rw [← hσ, hsg]; simp
          rw [hσ1, hsg]
          simp only [sgnIv, show ¬ (0 : ℤ) < -1 by decide, ↓reduceIte, negIv, NetSound.ofFx_neg,
            show ¬ (0 : ℝ) ≤ -1 by norm_num]
          constructor <;> linarith
        · -- σ = 1
          have hsg : States.ind d i - States.ind s i = 1 := by rw [hd, hs]; rfl
          have hσ1 : onN ⟨i, hi⟩ d - onN ⟨i, hi⟩ s = 1 := by rw [← hσ, hsg]; simp
          rw [hσ1, hsg]
          simp only [sgnIv, show (0 : ℤ) < 1 by decide, ↓reduceIte, show (0 : ℝ) ≤ 1 by norm_num]
          constructor <;> linarith
        · exact absurd (by rw [hd, hs]; rfl) h0'
    · exact absurd hx (by simp)
  | res nm a b g =>
    simp only [prepOne, slopeOne, Option.some.injEq] at hx
    subst hx
    have hg : 0 < g.num := by
      have := List.all_eq_true.1 hres _ he
      simpa [resOk] using this
    have hgc : (g : ℝ) = (g.num : ℝ) / (g.den : ℝ) := by rw [Rat.cast_def]
    have hgd : (0 : ℤ) < (g.den : ℤ) := by exact_mod_cast g.den_pos
    set c := States.ind a i * (States.ind a j - States.ind b j) +
      States.ind b i * (States.ind b j - States.ind a j) with hc
    have hcr : (c : ℝ) = onN ⟨i, hi⟩ a * (onN ⟨j, hj⟩ a - onN ⟨j, hj⟩ b) +
        onN ⟨i, hi⟩ b * (onN ⟨j, hj⟩ b - onN ⟨j, hj⟩ a) := by
      rw [hc]; push_cast; rw [ind_cast a hi, ind_cast b hi, ind_cast a hj, ind_cast b hj]
    simp only [entryTerm, Net.SlopeHull.eLo2, Net.SlopeHull.eHi2, ← hc, ← hcr]
    have e1 : ((c * g.num * NetCheck.D : ℤ) : ℝ) / (g.den : ℤ) / 10 ^ 12 = (g : ℝ) * c := by
      rw [hgc, NetSound.D_eq]; push_cast; field_simp <;> norm_num
    by_cases h0 : (c == 0) = true
    · simp only [h0, ↓reduceIte]
      have : c = 0 := by simpa using h0
      simp [this]
    · simp only [h0, ↓reduceIte, Bool.false_eq_true]
      simp only [addIv, NetSound.ofFx_add]
      constructor
      · have := floorDiv_ofFx (c * g.num * NetCheck.D) (g.den : ℤ) hgd
        rw [e1] at this; linarith
      · have := ceilDiv_ofFx (c * g.num * NetCheck.D) (g.den : ℤ) hgd
        rw [e1] at this; linarith
  | isrc nm a b val =>
    simp only [prepOne, slopeOne, Option.some.injEq] at hx
    subst hx
    simp [entryTerm, Net.SlopeHull.eLo2, Net.SlopeHull.eHi2]
  | cap nm a b c =>
    simp only [prepOne, slopeOne, Option.some.injEq] at hx
    subst hx
    simp [entryTerm, Net.SlopeHull.eLo2, Net.SlopeHull.eHi2]

theorem entryFold_sound (N : Netlist n r nx) (Bx : NetCheck.Box) (H : List Iv)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hres : N.elems.all resOk = true) :
    ∀ (es : List (Elem n r nx)) (ss : List (SNum n r)), (∀ e ∈ es, e ∈ N.elems) →
      List.Forall₂ (fun e x => slopeOne N Bx H (prepOne N Bx (leafTheta N Bx) e) = some x) es ss →
      ∀ acc : Iv,
      ofFx (ss.foldl (entryTerm i j) acc).1 ≤
          ofFx acc.1 + (es.map (Net.SlopeHull.eLo2 (slOf N Bx H) ⟨i, hi⟩ ⟨j, hj⟩)).sum ∧
        ofFx acc.2 + (es.map (Net.SlopeHull.eHi2 (slOf N Bx H) ⟨i, hi⟩ ⟨j, hj⟩)).sum ≤
          ofFx (ss.foldl (entryTerm i j) acc).2
  | [], [], _, _, acc => by simp
  | e :: es, x :: ss, hes, List.Forall₂.cons hx hrest, acc => by
    have h1 := entryTerm_sound N Bx H hi hj hres (hes e (List.mem_cons_self)) hx acc
    have h2 := entryFold_sound N Bx H hi hj hres es ss (fun e' he' => hes e' (List.mem_cons_of_mem _ he'))
      hrest (entryTerm i j acc x)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## `UniqStage`: the contraction test -/

theorem axpy_spec (f : Iv → ℤ) {m : ℕ} {acc : List ℤ} {row : List Iv} (c : ℤ)
    (ha : acc.length = m) (hr : row.length = m) :
    (axpy f acc c row).length = m ∧
      ∀ k < m, (axpy f acc c row).getD k 0 = acc.getD k 0 + c * f (row.getD k (0, 0)) := by
  have hl : (axpy f acc c row).length = m := by simp [axpy, List.length_zipWith, ha, hr]
  refine ⟨hl, fun k hk => ?_⟩
  rw [List.getD_eq_getElem _ _ (by rw [hl]; exact hk), List.getD_eq_getElem _ _ (by rw [ha]; exact hk),
    List.getD_eq_getElem _ _ (by rw [hr]; exact hk)]
  simp [axpy, List.getElem_zipWith]

/-- `comb` is the sum over the rows (coefficients past the end of `cs` count as `0`). -/
theorem comb_spec (f : Iv → ℤ) {m : ℕ} :
    ∀ (cs : List ℤ) (rows : List (List Iv)) (acc : List ℤ), acc.length = m →
      (∀ row ∈ rows, row.length = m) →
      (comb f cs rows acc).length = m ∧ ∀ k < m, (comb f cs rows acc).getD k 0 =
        acc.getD k 0 + ∑ j ∈ Finset.range rows.length,
          cs.getD j 0 * f ((rows.getD j []).getD k (0, 0))
  | [], rows, acc, ha, _ => by
    refine ⟨by cases rows <;> simpa [comb] using ha, fun k _ => ?_⟩
    have : (comb f [] rows acc) = acc := by cases rows <;> rfl
    rw [this]; simp
  | c :: cs, [], acc, ha, _ => ⟨by simpa [comb] using ha, fun k _ => by simp [comb]⟩
  | c :: cs, row :: rows, acc, ha, hr => by
    have hrow : row.length = m := hr row (List.mem_cons_self)
    obtain ⟨hl1, hg1⟩ := axpy_spec f c ha hrow
    obtain ⟨hl2, hg2⟩ := comb_spec f cs rows (axpy f acc c row) hl1
      (fun r hr' => hr r (List.mem_cons_of_mem _ hr'))
    refine ⟨hl2, fun k hk => ?_⟩
    simp only [comb]
    rw [hg2 k hk, hg1 k hk, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

theorem mRow_spec (i : ℕ) :
    ∀ (k : ℕ) (ms rs ws : List ℤ), rs.length = ms.length → ws.length = ms.length →
      mRow i k ms rs ws = ∑ t ∈ Finset.range ms.length,
        (iabs ((if k + t == i then 2 * D2 else 0) - ms.getD t 0) + rs.getD t 0) * ws.getD t 0
  | k, [], rs, ws, _, _ => by cases rs <;> cases ws <;> simp [mRow]
  | k, m :: ms, [], ws, h, _ => by simp at h
  | k, m :: ms, rd :: rs, [], _, h => by simp at h
  | k, m :: ms, rd :: rs, w :: ws, h1, h2 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    rw [mRow, mRow_spec i (k + 1) ms rs ws h1 h2, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero, show ∀ t, k + 1 + t = k + (t + 1)
      from fun t => by omega]
    ring

theorem contractRows_spec (S : List (List Iv)) (w : List ℤ) (n' : ℕ) :
    ∀ (i0 : ℕ) (C : List (List ℤ)) (w' : List ℤ), contractRows S w n' i0 C w' = true →
      C.length = w'.length ∧ ∀ t (h1 : t < C.length) (h2 : t < w'.length),
        mRow (i0 + t) 0 (comb (fun s => s.1 + s.2) C[t] S (List.replicate n' 0))
          (comb (fun s => s.2 - s.1) (C[t].map iabs) S (List.replicate n' 0)) w < 2 * D2 * w'[t]
  | i0, [], [], _ => ⟨rfl, fun t h1 _ => absurd h1 (by simp)⟩
  | i0, [], _ :: _, h => by simp [contractRows] at h
  | i0, _ :: _, [], h => by simp [contractRows] at h
  | i0, Ci :: Cs, wi :: ws, h => by
    simp only [contractRows, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hl, hi⟩ := contractRows_spec S w n' (i0 + 1) Cs ws h2
    refine ⟨by simp [hl], fun t ht1 ht2 => ?_⟩
    cases t with
    | zero => simpa using h1
    | succ t =>
      have := hi t (by simpa using ht1) (by simpa using ht2)
      simpa [show i0 + (t + 1) = i0 + 1 + t by omega] using this

theorem iabs_cast (x : ℤ) : ((iabs x : ℤ) : ℝ) = |(x : ℝ)| := by
  unfold iabs
  split_ifs with h
  · rw [abs_of_neg (by exact_mod_cast h)]; push_cast; ring
  · rw [abs_of_nonneg (by exact_mod_cast not_lt.1 h)]

theorem getD_map_iabs (l : List ℤ) (j : ℕ) : (l.map iabs).getD j 0 = iabs (l.getD j 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases l[j]? <;> simp [iabs]

theorem slopeMat_spec (ss : List (SNum n r)) :
    (slopeMat ss).length = n ∧ (∀ row ∈ slopeMat ss, row.length = n) ∧
      ∀ j k, j < n → k < n → ((slopeMat ss).getD j []).getD k (0, 0) = ss.foldl (entryTerm j k) (0, 0) := by
  refine ⟨by simp [slopeMat], fun row hrow => ?_, fun j k hj hk => ?_⟩
  · simp only [slopeMat, List.mem_map, List.mem_range] at hrow
    obtain ⟨i, _, rfl⟩ := hrow
    simp
  · simp [slopeMat, List.getD_eq_getElem?_getD, hj, hk]

theorem sum_fin_range (m : ℕ) (f : ℕ → ℝ) : ∑ j : Fin m, f j.val = ∑ j ∈ Finset.range m, f j :=
  Fin.sum_univ_eq_sum_range f m

/-- The real preconditioner of the integer rows `C` (scale `D`). -/
noncomputable def crOf (n : ℕ) (C : List (List ℤ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ofFx ((C.getD i.val []).getD j.val 0)

/-- Lower and upper slope matrices of the integer slope matrix `S` (scale `D`). -/
noncomputable def sloOf (n : ℕ) (S : List (List Iv)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k => ofFx ((S.getD j.val []).getD k.val (0, 0)).1

noncomputable def shiOf (n : ℕ) (S : List (List Iv)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k => ofFx ((S.getD j.val []).getD k.val (0, 0)).2

/-- The bound matrix of `Slope.unique_of_slope_box` for `C`, `S`. -/
noncomputable def bmOf (n : ℕ) (C : List (List ℤ)) (S : List (List Iv)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k =>
    |(1 - crOf n C * Matrix.of (fun j k => (sloOf n S j k + shiOf n S j k) / 2)) i k| +
      ∑ j, |crOf n C i j| * ((shiOf n S j k - sloOf n S j k) / 2)

/-- The real contraction data from the integer test (`n` rows of `C`, `S` the slope matrix). -/
theorem contract_real (C : List (List ℤ)) (S : List (List Iv)) (w : List ℤ)
    (hSl : S.length = n) (hSr : ∀ row ∈ S, row.length = n) (hwl : w.length = n)
    (hw : ∀ k : Fin n, 0 < w.getD k.val 0) (h : contractOk n C S w = true) (i : Fin n) :
    (bmOf n C S *ᵥ fun k => ofFx (w.getD k.val 0)) i < ofFx (w.getD i.val 0) := by
  set Bm := bmOf n C S with hBm
  obtain ⟨hCl, hrow⟩ := contractRows_spec S w n 0 C w h
  have hiC : i.val < C.length := by rw [hCl, hwl]; exact i.isLt
  have hiw : i.val < w.length := by rw [hwl]; exact i.isLt
  have hz : (List.replicate n (0 : ℤ)).length = n := by simp
  set Ci := C[i.val]'hiC with hCi
  have hCiD : ∀ j, (C.getD i.val []).getD j 0 = Ci.getD j 0 := fun j => by
    rw [List.getD_eq_getElem _ _ hiC]
  obtain ⟨hml, hmid⟩ := comb_spec (fun s => s.1 + s.2) Ci S _ hz hSr
  obtain ⟨hrl, hrad⟩ := comb_spec (fun s => s.2 - s.1) (Ci.map iabs) S _ hz hSr
  set mid := comb (fun s => s.1 + s.2) Ci S (List.replicate n 0)
  set rad := comb (fun s => s.2 - s.1) (Ci.map iabs) S (List.replicate n 0)
  have hm := hrow i.val hiC hiw
  simp only [zero_add] at hm
  rw [mRow_spec i.val 0 mid rad w (by rw [hml, hrl]) (by rw [hml, hwl])] at hm
  rw [hml] at hm
  -- `2·D²·Bm i k` is the integer entry
  have hent : ∀ k : Fin n, (2 * 10 ^ 24 : ℝ) * Bm i k =
      ((iabs ((if 0 + k.val == i.val then 2 * D2 else 0) - mid.getD k.val 0) : ℤ) : ℝ) +
        ((rad.getD k.val 0 : ℤ) : ℝ) := fun k => by
    have e1 := hmid k.val k.isLt
    have e2 := hrad k.val k.isLt
    have z : (List.replicate n (0 : ℤ)).getD k.val 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    rw [z, zero_add] at e1 e2
    rw [hSl] at e1 e2
    rw [iabs_cast, e1, e2]
    push_cast
    simp only [getD_map_iabs, iabs_cast, hCiD]
    rw [Finset.sum_range, Finset.sum_range]
    simp only [hBm, bmOf, crOf, sloOf, shiOf, Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.one_apply, NetSound.ofFx_def]
    simp only [hCiD]
    have hδ : (if (0 + k.val == i.val) = true then 2 * ((D2 : ℤ) : ℝ) else 0) =
        2 * 10 ^ 24 * (if i = k then 1 else 0) := by
      by_cases hik : i = k
      · subst hik; simp [D2, NetCheck.D]; norm_num
      · have : (0 + k.val == i.val) = false := by
          simp only [zero_add, beq_eq_false_iff_ne]; exact fun h => hik (Fin.ext h).symm
        rw [this]; simp [hik]
    rw [hδ, mul_add]
    have h24 : (0 : ℝ) < 2 * 10 ^ 24 := by norm_num
    congr 1
    · nth_rw 1 [← abs_of_pos h24]
      rw [← abs_mul]
      congr 1
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 12)]
      ring
  -- divide the integer inequality by `2·D³`
  have hmR : ((∑ t ∈ Finset.range n, (iabs ((if 0 + t == i.val then 2 * D2 else 0) - mid.getD t 0) +
      rad.getD t 0) * w.getD t 0 : ℤ) : ℝ) < ((2 * D2 * w[i.val] : ℤ) : ℝ) := by exact_mod_cast hm
  push_cast at hmR
  rw [Finset.sum_range] at hmR
  beta_reduce at hmR
  simp only [← hent] at hmR
  have hD2 : ((D2 : ℤ) : ℝ) = 10 ^ 24 := by simp [D2, NetCheck.D]; norm_num
  rw [hD2, ← List.getD_eq_getElem _ 0 hiw] at hmR
  simp only [Matrix.mulVec, dotProduct, NetSound.ofFx_def]
  have : ∑ k, Bm i k * ((w.getD k.val 0 : ℝ) / 10 ^ 12) =
      (∑ k, 2 * 10 ^ 24 * Bm i k * (w.getD k.val 0 : ℝ)) / (2 * 10 ^ 36) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => ?_; ring
  rw [this, div_lt_div_iff₀ (by norm_num) (by norm_num)]
  nlinarith [hmR]

/-- A strict bound on each row of a finite family gives one `q < 1` for all rows. -/
theorem uniform_q {m : ℕ} (a b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (h : ∀ i, a i < b i) :
    ∃ q < 1, ∀ i, a i ≤ q * b i := by
  by_cases hm : (Finset.univ : Finset (Fin m)).Nonempty
  · refine ⟨Finset.univ.sup' hm (fun i => a i / b i), ?_, fun i => ?_⟩
    · rw [Finset.sup'_lt_iff]
      intro i _
      rw [div_lt_one (hb i)]; exact h i
    · have := Finset.le_sup' (fun i => a i / b i) (Finset.mem_univ i)
      rw [div_le_iff₀ (hb i)] at this
      exact this
  · refine ⟨0, by norm_num, fun i => absurd ⟨i, Finset.mem_univ i⟩ hm⟩

theorem forall2_mem {α β : Type*} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ a ∈ l1, ∃ b, R a b
  | _, _, List.Forall₂.nil, a, ha => absurd ha (by simp)
  | _, _, List.Forall₂.cons hab hrest, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact ⟨_, hab⟩
    · exact forall2_mem hrest a ha'

theorem regionBox_spec {cmin cmax w : List ℤ} (h1 : cmin.length = n) (h2 : cmax.length = n)
    (h3 : w.length = n) :
    (regionBox cmin cmax w).length = n ∧ ∀ k < n, (regionBox cmin cmax w).getD k (0, 0) =
      (cmin.getD k 0 - w.getD k 0, cmax.getD k 0 + w.getD k 0) := by
  have hl : (regionBox cmin cmax w).length = n := by
    simp [regionBox, List.length_zipWith, List.length_zip, h1, h2, h3]
  refine ⟨hl, fun k hk => ?_⟩
  rw [List.getD_eq_getElem (regionBox cmin cmax w) _ (by rw [hl]; exact hk),
    List.getD_eq_getElem cmin _ (by rw [h1]; exact hk),
    List.getD_eq_getElem cmax _ (by rw [h2]; exact hk), List.getD_eq_getElem w _ (by rw [h3]; exact hk)]
  simp [regionBox, List.getElem_zipWith, List.getElem_zip]

/-! ## Records -/

theorem checkRecs_spec (N : Netlist n r nx) (Sp : Spec n) (Bx : NetCheck.Box) (th : Iv)
    (es : List (ENum n r)) :
    ∀ (recs : List SRec) (ws : List (List Iv)) (acc hs : List Hull),
    checkRecs N Sp Bx th es recs ws acc = some hs →
    hs = acc.reverse ++ recs.map (hullOfRec Bx th) ∧ recs.length = ws.length ∧
    ∀ k (h1 : k < recs.length) (h2 : k < ws.length),
      checkLeaf N Bx recs[k].d Sp = true ∧ recs[k].wide.length = n ∧
      regionOk N Bx es recs[k] ws[k] (centreHull Bx th recs[k].d).1
        (centreHull Bx th recs[k].d).2 = true
  | [], [], acc, hs, h => by
    simp only [checkRecs, Option.some.injEq] at h
    subst h
    exact ⟨by simp, rfl, fun k h1 _ => absurd h1 (by simp)⟩
  | [], _ :: _, acc, hs, h => by simp [checkRecs] at h
  | _ :: _, [], acc, hs, h => by simp [checkRecs] at h
  | rc :: recs, win :: ws, acc, hs, h => by
    simp only [checkRecs] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      obtain ⟨e, hl, hk⟩ := checkRecs_spec N Sp Bx th es recs ws _ hs h
      refine ⟨?_, by simp [hl], fun k hk1 hk2 => ?_⟩
      · rw [e]
        simp [hullOfRec, List.reverse_cons, List.append_assoc]
      · cases k with
        | zero => exact ⟨h1, h2, h3⟩
        | succ k => exact hk k (by simpa using hk1) (by simpa using hk2)
    · exact absurd h (by simp)

theorem regionOk_spec {N : Netlist n r nx} {Bx : NetCheck.Box} {es : List (ENum n r)} {rc : SRec}
    {win : List Iv} {cmin cmax : List Int} (h : regionOk N Bx es rc win cmin cmax = true) :
    existOk rc.wide rc.d.w = true ∧ windowOk win cmin cmax rc.wide = true ∧
      ∃ ss, slopeElems N Bx (regionBox cmin cmax rc.wide) es = some ss ∧
        contractOk n rc.d.C (slopeMat ss) rc.wide = true := by
  simp only [regionOk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  split at h3
  · rename_i ss hss
    exact ⟨h1, h2, ss, hss, h3⟩
  · exact absurd h3 (by simp)

theorem existOk_spec : ∀ (w l : List Int), existOk w l = true →
    w.length = l.length ∧ ∀ i (h1 : i < w.length) (h2 : i < l.length), 0 < w[i] ∧ l[i] ≤ w[i]
  | [], [], _ => ⟨rfl, fun i h1 _ => absurd h1 (by simp)⟩
  | [], _ :: _, h => by simp [existOk] at h
  | _ :: _, [], h => by simp [existOk] at h
  | a :: w, b :: l, h => by
    simp only [existOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨hl, hi⟩ := existOk_spec w l h3
    refine ⟨by simp [hl], fun i h1' h2' => ?_⟩
    cases i with
    | zero => exact ⟨h1, h2⟩
    | succ i => exact hi i (by simpa using h1') (by simpa using h2')

theorem windowOk_spec : ∀ (v : List Iv) (a b w : List Int), windowOk v a b w = true →
    a.length = v.length ∧ b.length = v.length ∧ w.length = v.length ∧
      ∀ i (h0 : i < v.length) (h1 : i < a.length) (h2 : i < b.length) (h3 : i < w.length),
        v[i].1 ≤ a[i] - w[i] ∧ b[i] + w[i] ≤ v[i].2
  | [], [], [], [], _ => ⟨rfl, rfl, rfl, fun i h0 _ _ _ => absurd h0 (by simp)⟩
  | x :: v, y :: a, z :: b, u :: w, h => by
    simp only [windowOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨la, lb, lw, hi⟩ := windowOk_spec v a b w h3
    refine ⟨by simp [la], by simp [lb], by simp [lw], fun i h0 h1' h2' h3' => ?_⟩
    cases i with
    | zero => exact ⟨h1, h2⟩
    | succ i =>
      exact hi i (by simpa using h0) (by simpa using h1') (by simpa using h2') (by simpa using h3')
  | [], _ :: _, _, _, h => by simp [windowOk] at h
  | [], [], _ :: _, _, h => by simp [windowOk] at h
  | [], [], [], _ :: _, h => by simp [windowOk] at h
  | _ :: _, [], _, _, h => by simp [windowOk] at h
  | _ :: _, _ :: _, [], _, h => by simp [windowOk] at h
  | _ :: _, _ :: _, _ :: _, [], h => by simp [windowOk] at h

theorem insideOk_spec : ∀ (a b w : List Int) (y : List Iv), insideOk a b w y = true →
    a.length = y.length ∧ b.length = y.length ∧ w.length = y.length ∧
      ∀ i (h0 : i < y.length) (h1 : i < a.length) (h2 : i < b.length) (h3 : i < w.length),
        b[i] - w[i] ≤ y[i].1 ∧ y[i].2 ≤ a[i] + w[i]
  | [], [], [], [], _ => ⟨rfl, rfl, rfl, fun i h0 _ _ _ => absurd h0 (by simp)⟩
  | x :: a, z :: b, u :: w, t :: y, h => by
    simp only [insideOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨la, lb, lw, hi⟩ := insideOk_spec a b w y h3
    refine ⟨by simp [la], by simp [lb], by simp [lw], fun i h0 h1' h2' h3' => ?_⟩
    cases i with
    | zero => exact ⟨h1, h2⟩
    | succ i =>
      exact hi i (by simpa using h0) (by simpa using h1') (by simpa using h2') (by simpa using h3')
  | [], _ :: _, _, _, h => by simp [insideOk] at h
  | [], [], _ :: _, _, h => by simp [insideOk] at h
  | [], [], [], _ :: _, h => by simp [insideOk] at h
  | _ :: _, [], _, _, h => by simp [insideOk] at h
  | _ :: _, _ :: _, [], _, h => by simp [insideOk] at h
  | _ :: _, _ :: _, _ :: _, [], h => by simp [insideOk] at h

/-! ## The node tree -/

theorem loF_set (Y : List Iv) {i : ℕ} (hi : i < n) (hY : i < Y.length) (a c : ℤ) :
    loF n (Y.set i (a, c)) = Function.update (loF n Y) ⟨i, hi⟩ (ofFx a) := by
  funext j
  by_cases hj : j.val = i
  · have hj' : j = ⟨i, hi⟩ := Fin.ext hj
    subst hj'
    simp [loF, List.getD_eq_getElem?_getD, List.getElem?_set, hY]
  · have hne : j ≠ ⟨i, hi⟩ := fun h => hj (by rw [h])
    simp [loF, List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm hj, hne]

theorem hiF_set (Y : List Iv) {i : ℕ} (hi : i < n) (hY : i < Y.length) (a c : ℤ) :
    hiF n (Y.set i (a, c)) = Function.update (hiF n Y) ⟨i, hi⟩ (ofFx c) := by
  funext j
  by_cases hj : j.val = i
  · have hj' : j = ⟨i, hi⟩ := Fin.ext hj
    subst hj'
    simp [hiF, List.getD_eq_getElem?_getD, List.getElem?_set, hY]
  · have hne : j ≠ ⟨i, hi⟩ := fun h => hj (by rw [h])
    simp [hiF, List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm hj, hne]

theorem update_self_eq {f : Fin n → ℝ} (j : Fin n) : Function.update f j (f j) = f := by
  simp

/-- A passing node tree gives `XTree.Holds` for any tag property its leaf checks imply. -/
theorem checkNTree_holds (N : Netlist n r nx) (Bx : NetCheck.Box) (es : List (ENum n r))
    (hs : List Hull) (K : ℕ) (hK : hs.length = K)
    (P : (Fin n → ℝ) → (Fin n → ℝ) → Tag n K → Prop)
    (hexcl : ∀ (Y : List Iv) (i : ℕ) (hi : i < n), Y.length = n → exclOk N Bx es Y i = true →
      P (loF n Y) (hiF n Y) (.excl ⟨i, hi⟩))
    (hins : ∀ (Y : List Iv) (k : ℕ) (hk : k < K) (h : Hull), Y.length = n → hs[k]? = some h →
      insideOk h.cmin h.cmax h.wide Y = true → P (loF n Y) (hiF n Y) (.inside ⟨k, hk⟩)) :
    ∀ (f : ℕ) (x : NTree) (Y : List Iv), Y.length = n → checkNTree N Bx es hs f x Y = true →
      (ntreeX n K x).Holds P (loF n Y) (hiF n Y)
  | _, .excl i, Y, hY, h => by
    have hi : i < n := by
      simp only [checkNTree, exclOk, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    simp only [ntreeX, hi, ↓reduceDIte, XTree.Holds]
    exact hexcl Y i hi hY (by simpa [checkNTree] using h)
  | _, .inside k, Y, hY, h => by
    simp only [checkNTree] at h
    split at h
    · rename_i hh hk
      have hkK : k < K := by
        have := (List.getElem?_eq_some_iff.1 hk).1
        omega
      simp only [ntreeX, hkK, ↓reduceDIte, XTree.Holds]
      exact hins Y k hkK hh hY hk h
    · exact absurd h (by simp)
  | 0, .split _ _ _ _, _, _, h => by simp [checkNTree] at h
  | f + 1, .split i c lo hi, Y, hY, h => by
    simp only [checkNTree] at h
    split at h
    · rename_i p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hin, hpc⟩, hcp⟩, hlo⟩, hhi⟩ := h
      have hiY : i < Y.length := (List.getElem?_eq_some_iff.1 hp).1
      have hpY : Y[i] = p := (List.getElem?_eq_some_iff.1 hp).2
      have hl1 : (Y.set i (p.1, c)).length = n := by simp [hY]
      have hl2 : (Y.set i (c, p.2)).length = n := by simp [hY]
      have hlo' := checkNTree_holds N Bx es hs K hK P hexcl hins f lo _ hl1 hlo
      have hhi' := checkNTree_holds N Bx es hs K hK P hexcl hins f hi _ hl2 hhi
      have eLo : loF n Y ⟨i, hin⟩ = ofFx p.1 := by
        simp [loF, List.getD_eq_getElem?_getD, hp]
      have eHi : hiF n Y ⟨i, hin⟩ = ofFx p.2 := by
        simp [hiF, List.getD_eq_getElem?_getD, hp]
      simp only [ntreeX, hin, ↓reduceDIte, XTree.Holds]
      refine ⟨by rw [eLo]; exact NetSound.ofFx_le.2 hpc, by rw [eHi]; exact NetSound.ofFx_le.2 hcp,
        ?_, ?_⟩
      · rw [loF_set Y hin hiY, hiF_set Y hin hiY, ← eLo, update_self_eq] at hlo'
        exact hlo'
      · rw [loF_set Y hin hiY, hiF_set Y hin hiY, ← eHi, update_self_eq] at hhi'
        exact hhi'
    · exact absurd h (by simp)

/-! ## The mobility ends stay non-negative -/

theorem fromRatioDn_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ fromRatioDn a b := by
  unfold fromRatioDn
  exact Int.ediv_nonneg (mul_nonneg ha (le_of_lt NetSound.D_pos)) hb.le

theorem root_mu {N : Netlist n r nx} {R : Ranges nx} {B : List Interval}
    {W : List (List Interval)} (F : SFacts N R B W) (pol : Pol) :
    0 ≤ ((rootBox R).getD (polBase pol) (0, 0)).1 := by
  have hj : polBase pol < 7 + nx := by cases pol <;> simp [polBase] <;> omega
  have := rootBox_getD R ⟨polBase pol, hj⟩ F.ranges
  simp only at this
  rw [this]
  have hpr : procOk (match pol with | .n => R.nmos | .p => R.pmos) = true := by
    cases pol
    · exact F.procN
    · exact F.procP
  cases pol <;>
  · simp only [procOk, nonnegQ, Bool.and_eq_true, decide_eq_true_eq] at hpr
    simp only [Ranges.param, Ranges.params, polBase]
    exact fromRatioDn_nonneg hpr.1 (by exact_mod_cast Rat.den_pos _)

/-! ## One leaf -/

theorem leaf_sound_of (N : Netlist n r nx) (R : Ranges nx) (B : List Interval)
    (W : List (List Interval)) (hC : CentreStage N) (hU : UniqStage N) (hE : ExclStage N)
    (F : SFacts N R B W) (Bx : NetCheck.Box) (recs : List SRec) (xt : NTree)
    (hBx : Bx.length = 7 + nx) (hmu : ∀ pol, 0 ≤ (Bx.getD (polBase pol) (0, 0)).1)
    (h : checkSLeaf N (minSpec N B) (W.map fun w => w.map ivFix) (B.map ivFix) Bx recs xt = true) :
    StatesLeafSem N (minSpec N B) (ibox (7 + nx) Bx).toBox (boxF n B) (winF n W)
      (certOf N Bx recs xt (winF n W).length) := by
  simp only [checkSLeaf, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hpre, hlen⟩, hdev, hrest⟩ := h
  rw [List.length_map] at hlen
  split at hrest
  · rename_i hs hrecs
    obtain ⟨ehs, hlw, hk⟩ := checkRecs_spec N (minSpec N B) Bx (leafTheta N Bx)
      (prep N Bx (leafTheta N Bx)) recs _ [] hs hrecs
    simp only [List.reverse_nil, List.nil_append] at ehs
    have hKW : (winF n W).length = W.length := winF_length W
    -- record `k` of the certificate is `recs[k]`
    have hrec : ∀ k : Fin (winF n W).length, recAt recs k.val =
        recs[k.val]'(by rw [hlen, ← hKW]; exact k.isLt) := fun k => by
      simp only [recAt]; exact List.getD_eq_getElem _ _ _
    have hk' : ∀ k : Fin (winF n W).length,
        checkLeaf N Bx (recAt recs k.val).d (minSpec N B) = true ∧
        (recAt recs k.val).wide.length = n ∧
        regionOk N Bx (prep N Bx (leafTheta N Bx)) (recAt recs k.val)
          ((W.map fun w => w.map ivFix)[k.val]'(by rw [List.length_map, ← hKW]; exact k.isLt))
          (centreHull Bx (leafTheta N Bx) (recAt recs k.val).d).1
          (centreHull Bx (leafTheta N Bx) (recAt recs k.val).d).2 = true := fun k => by
      rw [hrec k]
      exact hk k.val _ _
    -- the centre hull of each state
    have hcen : ∀ (k : Fin (winF n W).length) (p : Params nx),
        (ibox (7 + nx) Bx).toBox.Mem p.toVec → ∀ i : Fin n,
        ofFx ((centreHull Bx (leafTheta N Bx) (recAt recs k.val).d).1.getD i.val 0) ≤
            ((certOf N Bx recs xt _).L k).centre N.T0 p i ∧
          ((certOf N Bx recs xt _).L k).centre N.T0 p i ≤
            ofFx ((centreHull Bx (leafTheta N Bx) (recAt recs k.val).d).2.getD i.val 0) :=
      fun k p hp i => hC Bx _ _ hBx hpre (hk' k).1 p hp i
    -- the lengths of a record
    have hlens : ∀ k : Fin (winF n W).length,
        (recAt recs k.val).wide.length = n ∧ (recAt recs k.val).d.w.length = n := fun k => by
      obtain ⟨_, hwl, hreg⟩ := hk' k
      obtain ⟨hex, _, _⟩ := regionOk_spec hreg
      obtain ⟨hl, _⟩ := existOk_spec _ _ hex
      exact ⟨hwl, hl ▸ hwl⟩
    refine ⟨fun k => ?_, fun k i => ?_, fun p hp => ⟨fun k => ?_, fun k i => ?_, ?_⟩⟩
    · -- the DC leaves
      exact checkLeaf_sound (hk' k).1
    · -- `L.w ≤ w`
      obtain ⟨_, _, hreg⟩ := hk' k
      obtain ⟨hex, _, _⟩ := regionOk_spec hreg
      obtain ⟨hl, hi⟩ := existOk_spec _ _ hex
      have hwi : i.val < (recAt recs k.val).wide.length := by rw [(hlens k).1]; exact i.isLt
      have hli : i.val < (recAt recs k.val).d.w.length := by rw [(hlens k).2]; exact i.isLt
      have := (hi i.val hwi hli).2
      show ofFx ((recAt recs k.val).d.w.getD i.val 0) ≤ ofFx ((recAt recs k.val).wide.getD i.val 0)
      rw [List.getD_eq_getElem _ _ hli, List.getD_eq_getElem _ _ hwi]
      exact NetSound.ofFx_le.2 this
    · -- uniqueness in the region
      obtain ⟨_, hwl, hreg⟩ := hk' k
      obtain ⟨hex, hwin, ss, hss, hcon⟩ := regionOk_spec hreg
      obtain ⟨la, lb, lw, _⟩ := windowOk_spec _ _ _ _ hwin
      exact hU Bx (recAt recs k.val) _ _ ss hBx F.mos F.res F.t0 hmu hpre hdev hwl
        (by rw [la, ← lw, hwl]) (by rw [lb, ← lw, hwl]) hex hss hcon p hp (hcen k p hp)
    · -- the window
      obtain ⟨_, hwl, hreg⟩ := hk' k
      obtain ⟨_, hwin, _⟩ := regionOk_spec hreg
      obtain ⟨la, lb, lw, hwi⟩ := windowOk_spec _ _ _ _ hwin
      have hkW : k.val < W.length := by rw [← hKW]; exact k.isLt
      have hwlen : (W[k.val]'hkW).length = n := F.wlen _ (List.getElem_mem _)
      have hv : i.val < ((W.map fun (w : List NetCheck.Interval) => w.map ivFix)[k.val]'(by simpa using hkW)).length := by
        simp [hwlen]
      have ha : i.val < (centreHull Bx (leafTheta N Bx) (recAt recs k.val).d).1.length := by
        rw [la]; exact hv
      have hb : i.val < (centreHull Bx (leafTheta N Bx) (recAt recs k.val).d).2.length := by
        rw [lb]; exact hv
      have hw : i.val < (recAt recs k.val).wide.length := by rw [lw]; exact hv
      obtain ⟨c1, c2⟩ := hwi i.val hv ha hb hw
      simp only [List.getElem_map, ivFix] at c1 c2
      obtain ⟨cen1, cen2⟩ := hcen k p hp i
      have hLk : (certOf N Bx recs xt (winF n W).length).L k = leafCert N Bx (recAt recs k.val).d := rfl
      rw [hLk] at cen1 cen2
      rw [List.getD_eq_getElem _ _ ha] at cen1
      rw [List.getD_eq_getElem _ _ hb] at cen2
      have hwe : ivExact ((W[k.val]'hkW)[i.val]'(by rw [hwlen]; exact i.isLt)) = true := by
        exact F.wexact _ (List.getElem_mem _) _ (List.getElem_mem _)
      have eW : (winF n W)[k] = boxF n (W[k.val]'hkW) := by
        simp only [winF]
        exact List.getElem_map (boxF n)
      rw [eW, boxF_eq hwlen i]
      constructor
      · rw [← ofFx_fixOf _ (exLo_of hwe)]
        show ofFx (fixOf _) ≤ (leafCert N Bx (recAt recs k.val).d).centre N.T0 p i -
          ofFx ((recAt recs k.val).wide.getD i.val 0)
        rw [List.getD_eq_getElem _ _ hw]
        have := NetSound.ofFx_le.2 c1
        rw [NetSound.ofFx_sub] at this
        linarith
      · rw [← ofFx_fixOf _ (exHi_of hwe)]
        show (leafCert N Bx (recAt recs k.val).d).centre N.T0 p i +
          ofFx ((recAt recs k.val).wide.getD i.val 0) ≤ ofFx (fixOf _)
        rw [List.getD_eq_getElem _ _ hw]
        have := NetSound.ofFx_le.2 c2
        rw [NetSound.ofFx_add] at this
        linarith
    · -- the node tree
      have hBlo : (fun i : Fin n => (((boxF n B i).lo : ℚ) : ℝ)) = loF n (B.map ivFix) := by
        funext i
        rw [boxF_eq F.blen i]
        simp only [loF, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by rw [F.blen]; exact i.isLt), Option.map_some, Option.getD_some, ivFix]
        exact (ofFx_fixOf _ (exLo_of (F.bexact _ (List.getElem_mem _)))).symm
      have hBhi : (fun i : Fin n => (((boxF n B i).hi : ℚ) : ℝ)) = hiF n (B.map ivFix) := by
        funext i
        rw [boxF_eq F.blen i]
        simp only [hiF, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by rw [F.blen]; exact i.isLt), Option.map_some, Option.getD_some, ivFix]
        exact (ofFx_fixOf _ (exHi_of (F.bexact _ (List.getElem_mem _)))).symm
      show (ntreeX n (winF n W).length xt).Holds _ _ _
      rw [hBlo, hBhi]
      have hsl : hs.length = (winF n W).length := by
        rw [ehs, List.length_map, hlen, hKW]
      refine checkNTree_holds N Bx (prep N Bx (leafTheta N Bx)) hs _ hsl _
        (fun Y i hi hY hx => ?_) (fun Y k hk hh hY hhk hin => ?_) Parse.maxSplits xt _
        (by simp [F.blen]) hrest
      · -- excl
        exact fun v hv => hE Bx Y i hi hBx F.mos F.res F.t0 hmu hpre hdev hY hx p hp v hv
      · -- inside
        rw [ehs, List.getElem?_map] at hhk
        have hkr : k < recs.length := by rw [hlen, ← hKW]; exact hk
        rw [List.getElem?_eq_getElem hkr, Option.map_some, Option.some.injEq] at hhk
        subst hhk
        obtain ⟨la, lb, lw, hii⟩ := insideOk_spec _ _ _ _ hin
        intro i
        have hrk : recAt recs k = recs[k] := by simp [recAt, List.getD_eq_getElem?_getD, hkr]
        have hy : i.val < Y.length := by rw [hY]; exact i.isLt
        have ha : i.val < (hullOfRec Bx (leafTheta N Bx) recs[k]).cmin.length := by rw [la]; exact hy
        have hb : i.val < (hullOfRec Bx (leafTheta N Bx) recs[k]).cmax.length := by rw [lb]; exact hy
        have hw : i.val < (hullOfRec Bx (leafTheta N Bx) recs[k]).wide.length := by rw [lw]; exact hy
        obtain ⟨c1, c2⟩ := hii i.val hy ha hb hw
        obtain ⟨cen1, cen2⟩ := hcen ⟨k, hk⟩ p hp i
        have hLk : (certOf N Bx recs xt (winF n W).length).L ⟨k, hk⟩ =
            leafCert N Bx (recAt recs k).d := rfl
        rw [hLk] at cen1 cen2
        simp only [hrk] at cen1 cen2
        simp only [hullOfRec] at c1 c2 ha hb hw
        rw [List.getD_eq_getElem _ _ ha] at cen1
        rw [List.getD_eq_getElem _ _ hb] at cen2
        show ((certOf N Bx recs xt _).L ⟨k, hk⟩).centre N.T0 p i -
            ofFx ((recAt recs k).wide.getD i.val 0) ≤ loF n Y i ∧
          hiF n Y i ≤ ((certOf N Bx recs xt _).L ⟨k, hk⟩).centre N.T0 p i +
            ofFx ((recAt recs k).wide.getD i.val 0)
        simp only [certOf, hrk, loF, hiF, List.getD_eq_getElem _ _ hw, List.getD_eq_getElem _ _ hy]
        have h1 := NetSound.ofFx_le.2 c1
        have h2 := NetSound.ofFx_le.2 c2
        rw [NetSound.ofFx_sub] at h1
        rw [NetSound.ofFx_add] at h2
        constructor <;> linarith
  · exact absurd hrest (by simp)

/-! ## The check -/

/-- **Soundness of the states check**, relative to the three numeric stages. -/
theorem checkStates_sound_of (N : Netlist n r nx) (R : Ranges nx) (B : List Interval)
    (W : List (List Interval)) (t : STree) (hC : CentreStage N) (hU : UniqStage N)
    (hE : ExclStage N) (h : checkStates N R B W t = true) :
    AllStates N R (boxF n B) (winF n W) := by
  simp only [checkStates, Bool.and_eq_true] at h
  obtain ⟨hs, ht⟩ := h
  have F := struct_facts hs
  refine allStates_of_leaves N R (minSpec N B) (boxF n B) (winF n W) F.apart F.sub
    (exists_in_of_rangesOk F.ranges) F.bwf (fun p hp => ?_)
  obtain ⟨B', recs, xt, hc, hl, hL, hm⟩ := checkSTree_cover N _ _ _
    (fun j => ((rootBox R).getD j (0, 0)).1) _ t (rootBox R) ht
    (rootBox_length F.ranges) (fun _ => le_rfl) p.toVec (rootBox_mem F.ranges p hp)
  exact ⟨(ibox (7 + nx) B').toBox, certOf N B' recs xt _, hm,
    leaf_sound_of N R B W hC hU hE F B' recs xt hl (fun pol => (root_mu F pol).trans (hL _)) hc⟩

/-- **Soundness of the states check**, relative to the uniqueness stage. -/
theorem checkStates_sound_of' (N : Netlist n r nx) (R : Ranges nx) (B : List Interval)
    (W : List (List Interval)) (t : STree) (hU : UniqStage N)
    (h : checkStates N R B W t = true) : AllStates N R (boxF n B) (winF n W) :=
  checkStates_sound_of N R B W t (centreStage N) hU (exclStage N) h

/-- **The uniqueness stage.** -/
theorem uniqStage (N : Netlist n r nx) : UniqStage N := by
  intro Bx rc cmin cmax ss hBx hmos hres ht0 hmu hpre hdev hwl hcl hxl hex hss hcon p hp hcen
  set c := (leafCert N Bx rc.d).centre N.T0 p
  set w : Fin n → ℝ := fun i => ofFx (rc.wide.getD i.val 0)
  set H := regionBox cmin cmax rc.wide
  obtain ⟨hHl, hHg⟩ := regionBox_spec hcl hxl hwl
  -- `w > 0`
  obtain ⟨hlw, hexi⟩ := existOk_spec _ _ hex
  have hwpos : ∀ i : Fin n, 0 < rc.wide.getD i.val 0 := fun i => by
    have h1 : i.val < rc.wide.length := by rw [hwl]; exact i.isLt
    have h2 : i.val < rc.d.w.length := by rw [← hlw, hwl]; exact i.isLt
    rw [List.getD_eq_getElem _ _ h1]; exact (hexi i.val h1 h2).1
  have hw : ∀ i, 0 < w i := fun i => by
    show 0 < ofFx _
    have := hwpos i
    rw [NetSound.ofFx_def]
    have : (0 : ℝ) < (rc.wide.getD i.val 0 : ℝ) := by exact_mod_cast this
    positivity
  -- the region box around the centre
  have hHk : ∀ k : Fin n, loF n H k = ofFx (cmin.getD k.val 0) - w k ∧
      hiF n H k = ofFx (cmax.getD k.val 0) + w k := fun k => by
    have hg : H.getD k.val (0, 0) =
        (cmin.getD k.val 0 - rc.wide.getD k.val 0, cmax.getD k.val 0 + rc.wide.getD k.val 0) :=
      hHg k.val k.isLt
    simp only [loF, hiF, w]
    rw [hg]
    simp only [NetSound.ofFx_sub, NetSound.ofFx_add]
    constructor <;> first | trivial | rfl
  have hH : ∀ k, loF n H k ≤ c k - w k ∧ c k + w k ≤ hiF n H k := fun k => by
    rw [(hHk k).1, (hHk k).2]
    constructor <;> linarith [(hcen k).1, (hcen k).2]
  have hlh : InR (loF n H) (hiF n H) (loF n H) := fun k =>
    ⟨le_rfl, by linarith [hH k, hw k]⟩
  have hhh : InR (loF n H) (hiF n H) (hiF n H) := fun k =>
    ⟨by linarith [hH k, hw k], le_rfl⟩
  -- the slope elements, element by element
  have hF : List.Forall₂ (fun e x => slopeOne N Bx H (prepOne N Bx (leafTheta N Bx) e) = some x)
      N.elems ss := by
    have := slopeElems_spec N Bx H _ ss hss
    rw [prep_eq, List.forall₂_map_left_iff] at this
    exact this
  have hdev2 : ∀ e ∈ N.elems, Net.SlopeHull.DevOK2 N p (loF n H) (hiF n H) (slOf N Bx H) e :=
    fun e he => devOK2_of N hBx ht0 hpre hp hmu hmos hdev hHl hlh hhh e he (forall2_mem hF e he)
  have hbulk : ∀ e ∈ N.elems, BulkFixed e := fun e he => by
    cases e with
    | mos nm md pol d g s b wl l =>
      obtain ⟨_, _, hb⟩ := mos_ok_of_mem hmos he
      intro k hk
      subst hk
      simp [Node.idx] at hb
    | res => trivial
    | isrc => trivial
    | cap => trivial
  -- the slope matrix
  obtain ⟨hSl, hSr, hSg⟩ := slopeMat_spec ss
  set S := slopeMat ss
  let Slo : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k => ofFx ((S.getD j.val []).getD k.val (0, 0)).1
  let Shi : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k => ofFx ((S.getD j.val []).getD k.val (0, 0)).2
  have hent : ∀ i j : Fin n, Slo i j ≤ Net.SlopeHull.sLo2 N (slOf N Bx H) i j ∧
      Net.SlopeHull.sHi2 N (slOf N Bx H) i j ≤ Shi i j := fun i j => by
    have h := entryFold_sound N Bx H i.isLt j.isLt hres N.elems ss (fun _ h => h) hF (0, 0)
    simp only [Slo, Shi, Matrix.of_apply, hSg i.val j.val i.isLt j.isLt, Net.SlopeHull.sLo2,
      Net.SlopeHull.sHi2]
    have h0 : ofFx (0 : ℤ) = 0 := by simp [NetSound.ofFx_def]
    simp only [h0, zero_add] at h
    exact ⟨h.1, h.2⟩
  -- the contraction
  have hcr := contract_real rc.d.C S rc.wide hSl hSr hwl hwpos hcon
  let Cr : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ofFx ((rc.d.C.getD i.val []).getD j.val 0)
  let Bm : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k =>
    |(1 - Cr * Matrix.of (fun j k => (Slo j k + Shi j k) / 2)) i k| +
      ∑ j, |Cr i j| * ((Shi j k - Slo j k) / 2)
  obtain ⟨q, hq, hBq⟩ := uniform_q (fun i => (Bm *ᵥ w) i) w hw hcr
  exact Net.SlopeHull.unique_of_netlist2 N p hw (slOf N Bx H) Cr Bm Slo Shi q hq hH hbulk hdev2
    (fun i j => (hent i j).1) (fun i j => (hent i j).2) (fun i k => le_refl _) hBq

/-- **Soundness of `checkStates`**, no stage hypotheses. -/
theorem checkStates_sound (N : Netlist n r nx) (R : Ranges nx) (B : List Interval)
    (W : List (List Interval)) (t : STree) (h : checkStates N R B W t = true) :
    AllStates N R (boxF n B) (winF n W) :=
  checkStates_sound_of' N R B W t (uniqStage N) h

/-- **Soundness of the text form** (`NS1`): what a generated states module uses. -/
theorem checkSCert_sound (N : Netlist n r nx) (R : Ranges nx) (B : List Interval)
    (W : List (List Interval)) (s : String) (h : NetCheck.checkSCert N R B W s = true) :
    AllStates N R (boxF n B) (winF n W) := by
  unfold NetCheck.checkSCert at h
  split at h
  · exact checkStates_sound N R B W _ h
  · exact absurd h (by simp)

end NetSound.States
