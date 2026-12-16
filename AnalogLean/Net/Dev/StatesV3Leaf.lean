import AnalogLean.Net.Dev.StatesV3Sound
import AnalogLean.Net.Dev.StatesV3Quad
import AnalogLean.Net.Sound.States2
import NetCheck.Dev.States3
import AnalogLean.Net.Dev.Level1TUnion

/-!
# States v3 (spec §14.15): the trees, the leaf and the check over two records

`checkSCert3G_soundM Kt Ks hU`: for a model `Md` with a DC contract `Kt : Contract Md Cd` and a
states contract `Ks : ContractS Md C`, a passing `NetCheck.Dev.checkSCert3G C Cd allowU` gives
`Net.AllStatesM Md` (the trusted statement of v1/v2, unchanged). Union exclusion tags are accepted
only with `allowU = true`, which needs `UnionOK Kt` (`hU`); with `allowU = false` the checker
refuses them and `hU` is trivial.

Per parameter point `p` of a leaf, state `k`'s region is the tube `c_k(p) ± w_k` of its DC leaf
`L_k` (`Excl.Reg`), with `c_k(p)` the leaf certificate's affine centre:
* exactly one DC solution in it (`tube_unique_M` from `tubeLeafOk_soundM`);
* inside window `k` (`windowOk` on the centre hull ± `w`, `centreHull_sound`);
* every DC solution in the search box lies in one of them (`atree_cover`, delegating through
  `ttree_cover`; tags `E` by `exclStageG`, tags `F`/`K` by `fexclOk_sound`).
`point_of_regionsM` turns these into the per-point statement.
-/

namespace NetSound.States

open NetCheck NetCheck.States NetCheck.States3 Net Net.Excl Net.StatesLeaf
open NetCheck.Dev
open scoped Matrix

variable {n r nx : ℕ} {Md : DevModel} {C : DevCheckS} {Cd : DevCheck}

/-! ## Small facts -/

theorem zipWith_add_getD {a b : List ℤ} {i : ℕ} (ha : i < a.length) (hb : i < b.length) :
    (List.zipWith (· + ·) a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem hb]

theorem midOf_length (Y : List Iv) : (midOf Y).length = Y.length := by simp [midOf]
theorem radOf_length (Y : List Iv) : (radOf Y).length = Y.length := by simp [radOf]

theorem midOf_getD {Y : List Iv} {i : ℕ} (hi : i < Y.length) :
    (midOf Y).getD i 0 = ((Y.getD i (0, 0)).1 + (Y.getD i (0, 0)).2) / 2 := by
  simp [midOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem radOf_getD {Y : List Iv} {i : ℕ} (hi : i < Y.length) :
    (radOf Y).getD i 0 = max 1 ((Y.getD i (0, 0)).2 - ((Y.getD i (0, 0)).1 + (Y.getD i (0, 0)).2) / 2) := by
  simp [radOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- A point of `[lo, hi]` is within `rad` of `mid` (integers at scale `D`, `mid = (lo + hi) // 2`,
`rad = max 1 (hi − mid)`). -/
theorem mid_rad_bound (a b : ℤ) {y : ℝ} (h1 : ofFx a ≤ y) (h2 : y ≤ ofFx b) :
    |y - ofFx ((a + b) / 2)| ≤ ofFx (max 1 (b - (a + b) / 2)) := by
  have e1 : (a + b) / 2 - a ≤ max 1 (b - (a + b) / 2) := by omega
  have e2 : b - (a + b) / 2 ≤ max 1 (b - (a + b) / 2) := le_max_right _ _
  have f1 := ofFx_le.2 e1
  have f2 := ofFx_le.2 e2
  rw [ofFx_sub] at f1 f2
  rw [abs_le]
  constructor <;> linarith

/-! ## The centre hull of a leaf (`centreStage` from `LeafOK`) -/

theorem centreHull_sound {N : Netlist n r nx} {Bx : NetCheck.Box} {d : LeafData}
    (hL : LeafOK N Bx d) {p : Params nx} (hp : (ibox (7 + nx) Bx).toBox.Mem p.toVec) (i : Fin n) :
    ofFx ((centreHull Bx (leafTheta N Bx) d).1.getD i.val 0) ≤
        (leafCert N Bx d).centre N.T0 p i ∧
      (leafCert N Bx d).centre N.T0 p i ≤ ofFx ((centreHull Bx (leafTheta N Bx) d).2.getD i.val 0) := by
  have hBx := hL.box_length
  have hp' : NetSound.InBox Bx p := hp
  have hθ := thetaOf_mem hL hp'
  set th := leafTheta N Bx with hth
  set thm := (th.1 + th.2) / 2 with hthm
  have hS : (d.S.getD i.val []).length = 7 + nx + 1 := hL.S_row i.val i.isLt
  have hc0 : i.val < d.c0.length := by rw [hL.c0_length]; exact i.isLt
  have hSl : i.val < d.S.length := by rw [hL.S_length]; exact i.isLt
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
    constructor <;> trivial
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

/-! ## Centres of the box leaf data -/

/-- A tracked box's centre is the state's centre shifted by `mid`. -/
theorem centre_trackedLb {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData}
    (hc0 : L.c0.length = n) {Y : List Iv} (hY : Y.length = n) (tg : List UTag) (T0 : ℝ)
    (p : Params nx) :
    (leafCert N B (trackedLb L Y tg)).centre T0 p =
      (leafCert N B L).centre T0 p + fun i => ofFx ((midOf Y).getD i.val 0) := by
  funext i
  have h1 : i.val < L.c0.length := by rw [hc0]; exact i.isLt
  have h2 : i.val < (midOf Y).length := by rw [midOf_length, hY]; exact i.isLt
  simp only [leafCert, LeafCert.centre, LeafCert.ofData, trackedLb, Pi.add_apply]
  rw [zipWith_add_getD h1 h2, ofFx_add]
  ring

/-- An absolute box's centre is its constant `mid` (slope `0`). -/
theorem centre_absLb {N : Netlist n r nx} {B : NetCheck.Box} (Y : List Iv) (tg : List UTag)
    (T0 : ℝ) (p : Params nx) :
    (leafCert N B (absLb n (7 + nx) Y tg)).centre T0 p = fun i => ofFx ((midOf Y).getD i.val 0) := by
  funext i
  have hS : ∀ j : ℕ, ((List.replicate n (List.replicate (7 + nx + 1) (0 : ℤ))).getD i.val []).getD j 0 = 0 := by
    intro j
    have hi : i.val < (List.replicate n (List.replicate (7 + nx + 1) (0 : ℤ))).length := by simp
    rw [List.getD_eq_getElem _ [] hi, List.getElem_replicate]
    by_cases hj : j < 7 + nx + 1
    · rw [List.getD_eq_getElem _ _ (by simp only [List.length_replicate]; omega)]; simp
    · rw [List.getD_eq_default _ _ (by simp only [List.length_replicate]; omega)]
  simp only [leafCert, LeafCert.centre, LeafCert.ofData, absLb, Pi.add_apply, Matrix.mulVec,
    dotProduct, Pi.smul_apply, smul_eq_mul, hS, ofFx_zero, zero_mul, Finset.sum_const_zero,
    mul_zero, add_zero]

/-- The radii of a box leaf data in real numbers. -/
theorem w_boxLb {N : Netlist n r nx} {B : NetCheck.Box} (Lb : LeafData) (Y : List Iv)
    (hw : Lb.w = radOf Y) (i : Fin n) :
    (leafCert N B Lb).w i = ofFx ((radOf Y).getD i.val 0) := by
  simp [leafCert, LeafCert.ofData, hw]

/-- A point `c + y` with `y` in the y-box `Y` lies in the box tube of mid ± rad around `c`. -/
theorem sub_mid_mem_tube {Y : List Iv} (hY : Y.length = n) {y : Fin n → ℝ}
    (hy : InR (loF n Y) (hiF n Y) y) :
    (y - fun i => ofFx ((midOf Y).getD i.val 0)) ∈ tube (fun i : Fin n => ofFx ((radOf Y).getD i.val 0)) := by
  intro i
  have hi : i.val < Y.length := by rw [hY]; exact i.isLt
  show |y i - ofFx ((midOf Y).getD i.val 0)| ≤ ofFx ((radOf Y).getD i.val 0)
  rw [midOf_getD hi, radOf_getD hi]
  exact mid_rad_bound _ _ (hy i).1 (hy i).2

/-! ## Node trees: the cover -/

theorem inR_set_lo {Y : List Iv} {i : ℕ} (hin : i < n) (hiY : i < Y.length) {q : Iv}
    (hq : Y[i]? = some q) {c : ℤ} {y : Fin n → ℝ} (hy : InR (loF n Y) (hiF n Y) y)
    (hc : y ⟨i, hin⟩ ≤ ofFx c) :
    InR (loF n (Y.set i (q.1, c))) (hiF n (Y.set i (q.1, c))) y := by
  rw [loF_set Y hin hiY, hiF_set Y hin hiY]
  intro j
  by_cases hj : j = ⟨i, hin⟩
  · subst hj
    have eLo : loF n Y ⟨i, hin⟩ = ofFx q.1 := by simp [loF, List.getD_eq_getElem?_getD, hq]
    simp only [Function.update_self]
    exact ⟨eLo ▸ (hy _).1, hc⟩
  · simp only [Function.update_of_ne hj]
    exact hy j

theorem inR_set_hi {Y : List Iv} {i : ℕ} (hin : i < n) (hiY : i < Y.length) {q : Iv}
    (hq : Y[i]? = some q) {c : ℤ} {y : Fin n → ℝ} (hy : InR (loF n Y) (hiF n Y) y)
    (hc : ofFx c ≤ y ⟨i, hin⟩) :
    InR (loF n (Y.set i (c, q.2))) (hiF n (Y.set i (c, q.2))) y := by
  rw [loF_set Y hin hiY, hiF_set Y hin hiY]
  intro j
  by_cases hj : j = ⟨i, hin⟩
  · subst hj
    have eHi : hiF n Y ⟨i, hin⟩ = ofFx q.2 := by simp [hiF, List.getD_eq_getElem?_getD, hq]
    simp only [Function.update_self]
    exact ⟨hc, eHi ▸ (hy _).2⟩
  · simp only [Function.update_of_ne hj]
    exact hy j

/-- **A passing node tree covers its box**: every point of the root box lies in a leaf box whose
leaf check passes. -/
theorem checkXT_cover {α : Type} (ok : α → List Iv → Bool) :
    ∀ (f : ℕ) (t : XT α) (Y : List Iv), checkXT n ok f t Y = true → Y.length = n →
      ∀ y : Fin n → ℝ, InR (loF n Y) (hiF n Y) y →
        ∃ a Y', ok a Y' = true ∧ Y'.length = n ∧ InR (loF n Y') (hiF n Y') y
  | _, .leaf a, Y, h, hY, y, hy => ⟨a, Y, by simpa [checkXT] using h, hY, hy⟩
  | 0, .split _ _ _ _, _, h, _, _, _ => by simp [checkXT] at h
  | f + 1, .split i c lo hi, Y, h, hY, y, hy => by
    simp only [checkXT] at h
    split at h
    · rename_i q hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hin, -⟩, -⟩, hlo⟩, hhi⟩ := h
      have hiY : i < Y.length := (List.getElem?_eq_some_iff.1 hq).1
      rcases le_total (y ⟨i, hin⟩) (ofFx c) with hc | hc
      · exact checkXT_cover ok f lo _ hlo (by simp [hY]) y (inR_set_lo hin hiY hq hy hc)
      · exact checkXT_cover ok f hi _ hhi (by simp [hY]) y (inR_set_hi hin hiY hq hy hc)
    · exact absurd h (by simp)

/-! ## Leaf tags -/

theorem tubeIn_spec : ∀ (w : List ℤ) (Y : List Iv), tubeIn w Y = true →
    w.length = Y.length ∧ ∀ i (h0 : i < Y.length) (h1 : i < w.length), -w[i] ≤ Y[i].1 ∧ Y[i].2 ≤ w[i]
  | [], [], _ => ⟨rfl, fun i h0 _ => absurd h0 (by simp)⟩
  | a :: w, y :: Y, h => by
    simp only [tubeIn, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨hl, hi⟩ := tubeIn_spec w Y h3
    refine ⟨by simp [hl], fun i h0 h1' => ?_⟩
    cases i with
    | zero => exact ⟨h1, h2⟩
    | succ i => exact hi i (by simpa using h0) (by simpa using h1')
  | [], _ :: _, h => by simp [tubeIn] at h
  | _ :: _, [], h => by simp [tubeIn] at h

theorem delegOk_spec (a b wl wh : List ℤ) (Y : List Iv) (h : delegOk a b wl wh Y = true) :
    a.length = Y.length ∧ b.length = Y.length ∧ wl.length = Y.length ∧ wh.length = Y.length ∧
      ∀ i (h0 : i < Y.length) (h1 : i < a.length) (h2 : i < b.length) (h3 : i < wl.length)
        (h4 : i < wh.length), a[i] - wl[i] ≤ Y[i].1 ∧ Y[i].2 ≤ b[i] + wh[i] := by
  induction Y generalizing a b wl wh with
  | nil =>
    rcases a with _ | ⟨x, a⟩ <;> rcases b with _ | ⟨z, b⟩ <;> rcases wl with _ | ⟨u, wl⟩ <;>
      rcases wh with _ | ⟨u', wh⟩ <;> simp [delegOk] at h ⊢
  | cons t Y ih =>
    rcases a with _ | ⟨x, a⟩ <;> rcases b with _ | ⟨z, b⟩ <;> rcases wl with _ | ⟨u, wl⟩ <;>
      rcases wh with _ | ⟨u', wh⟩ <;> simp only [delegOk, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨la, lb, ll, lh, hi⟩ := ih a b wl wh h3
    refine ⟨by simp [la], by simp [lb], by simp [ll], by simp [lh], fun i h0 h1' h2' h3' h4' => ?_⟩
    cases i with
    | zero => exact ⟨h1, h2⟩
    | succ i =>
      exact hi i (by simpa using h0) (by simpa using h1') (by simpa using h2') (by simpa using h3')
        (by simpa using h4')

/-! ## One parameter point -/

section Point

/-- What a state's facts give at one point: the leaf, its hull and the centre in the hull. -/
structure StateAt (N : Netlist n r nx) (B : NetCheck.Box) (L : LeafData) (p : Params nx) : Prop where
  ok : LeafOK N B L
  hull : ∀ i : Fin n, ofFx ((hull3 N B L).cmin.getD i.val 0) ≤ (leafCert N B L).centre N.T0 p i ∧
    (leafCert N B L).centre N.T0 p i ≤ ofFx ((hull3 N B L).cmax.getD i.val 0)

theorem stateAt_of {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData}
    (h : tubeLeafOk Cd N B L = true) {p : Params nx} (hp : (ibox (7 + nx) B).toBox.Mem p.toVec) :
    StateAt N B L p := by
  simp only [tubeLeafOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hsh, hwp⟩, -⟩, hth⟩, hnet⟩, -⟩ := h
  have hL : LeafOK N B L := ⟨hsh, hwp, hth, hnet⟩
  exact ⟨hL, fun i => centreHull_sound hL hp i⟩

theorem hull3_length {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} (hL : LeafOK N B L) :
    (hull3 N B L).cmin.length = n ∧ (hull3 N B L).cmax.length = n := by
  have h1 := hL.c0_length
  have h2 := hL.S_length
  simp [hull3, centreHull, List.length_zipWith, h1, h2]

/-- **A tracked tree's exclusion leaf excludes.** A passing leaf other than `I` has no DC
solution `c(p) + y` with `y` in its y-box and the point in `Bs`. -/
theorem tleaf_ex_false (Kt : Contract Md Cd) {allowU : Bool} (hU : allowU = true → UnionOK Kt) {N : Netlist n r nx} {B : NetCheck.Box} {es : List (EG C n r)} {Bs : List Iv}
    (_hBs : Bs.length = n) {L : LeafData} {p : Params nx}
    (hp : (ibox (7 + nx) B).toBox.Mem p.toVec) (hS : StateAt N B L p)
    (hexcl : ∀ (Z : List Iv) (j : ℕ) (hj : j < n), Z.length = n → exclOkG C N B es Z j = true →
      ∀ v, InR (loF n Z) (hiF n Z) v → residualM Md N p v ⟨j, hj⟩ ≠ 0)
    (a : TLeaf) (ha : a ≠ .inside) (Y : List Iv) (hY : Y.length = n)
    (hok : tleafOk C Cd allowU N B es Bs L (hull3 N B L) a Y = true)
    (y : Fin n → ℝ) (hy : InR (loF n Y) (hiF n Y) y)
    (hvB : InR (loF n Bs) (hiF n Bs) ((leafCert N B L).centre N.T0 p + y))
    (hs : IsDCSolutionM Md N p ((leafCert N B L).centre N.T0 p + y)) :
    False := by
  have hp' : NetSound.InBox B p := hp
  cases a with
  | inside => exact absurd rfl ha
  | excl j =>
    simp only [tleafOk, Bool.or_eq_true] at hok
    set Z := absBox Bs (hull3 N B L).cmin (hull3 N B L).cmax Y with hZ
    have hZl : Z.length = n := by simp [hZ, absBox, hY]
    -- the point lies in the absolute box
    have hvZ : InR (loF n Z) (hiF n Z) ((leafCert N B L).centre N.T0 p + y) := by
      intro i
      have h0 : i.val < Y.length := by rw [hY]; exact i.isLt
      have hz : Z.getD i.val (0, 0) = (max (Bs.getD i.val (0, 0)).1
          ((hull3 N B L).cmin.getD i.val 0 + (Y.getD i.val (0, 0)).1),
          min (Bs.getD i.val (0, 0)).2 ((hull3 N B L).cmax.getD i.val 0 + (Y.getD i.val (0, 0)).2)) := by
        simp [hZ, absBox, List.getD_eq_getElem?_getD, h0]
      simp only [loF, hiF, hz]
      have hb := hvB i
      have hyi := hy i
      have hci := hS.hull i
      simp only [loF, hiF, Pi.add_apply] at hb hyi ⊢
      constructor
      · rcases max_choice (Bs.getD i.val (0, 0)).1
          ((hull3 N B L).cmin.getD i.val 0 + (Y.getD i.val (0, 0)).1) with hm | hm <;> rw [hm]
        · exact hb.1
        · rw [ofFx_add]; linarith [hci.1, hyi.1]
      · rcases min_choice (Bs.getD i.val (0, 0)).2
          ((hull3 N B L).cmax.getD i.val 0 + (Y.getD i.val (0, 0)).2) with hm | hm <;> rw [hm]
        · exact hb.2
        · rw [ofFx_add]; linarith [hci.2, hyi.2]
    rcases hok with hemp | hx
    · exfalso
      simp only [emptyBox, List.any_eq_true, decide_eq_true_eq] at hemp
      obtain ⟨q, hq, hlt⟩ := hemp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
      have hin : i < n := by rw [← hZl]; exact hi
      have := hvZ ⟨i, hin⟩
      simp only [loF, hiF, List.getD_eq_getElem _ _ hi] at this
      have := ofFx_le.1 (this.1.trans this.2)
      omega
    · exfalso
      have hj : j < n := by
        simp only [exclOkG, Bool.and_eq_true, decide_eq_true_eq] at hx; exact hx.1
      exact hexcl Z j hj hZl hx _ hvZ (congrFun ((isDCSolutionM_iff Md N p _).1 hs) ⟨j, hj⟩)
  | fx j tg =>
    exfalso
    simp only [tleafOk] at hok
    refine fexclOk_sound Kt hU hok hp' (y := y - fun i => ofFx ((midOf Y).getD i.val 0)) ?_ ?_
    · rw [show (leafCert N B (trackedLb L Y tg)).w = fun i => ofFx ((radOf Y).getD i.val 0) from
        funext (w_boxLb (N := N) (B := B) _ Y rfl)]
      exact sub_mid_mem_tube hY hy
    · rw [centre_trackedLb hS.ok.c0_length hY]
      convert hs using 1
      abel
  | kx i tg =>
    exfalso
    simp only [tleafOk] at hok
    refine fexclOk_sound Kt hU hok hp' (y := y - fun i => ofFx ((midOf Y).getD i.val 0)) ?_ ?_
    · rw [show (leafCert N B (trackedLb L Y tg)).w = fun i => ofFx ((radOf Y).getD i.val 0) from
        funext (w_boxLb (N := N) (B := B) _ Y rfl)]
      exact sub_mid_mem_tube hY hy
    · rw [centre_trackedLb hS.ok.c0_length hY]
      convert hs using 1
      abel
  | ux u tg =>
    exfalso
    simp only [tleafOk] at hok
    refine fexclOk_sound Kt hU hok hp' (y := y - fun i => ofFx ((midOf Y).getD i.val 0)) ?_ ?_
    · rw [show (leafCert N B (trackedLb L Y tg)).w = fun i => ofFx ((radOf Y).getD i.val 0) from
        funext (w_boxLb (N := N) (B := B) _ Y rfl)]
      exact sub_mid_mem_tube hY hy
    · rw [centre_trackedLb hS.ok.c0_length hY]
      convert hs using 1
      abel
  | fq _ tg | kq _ tg | uq _ tg =>
    exfalso
    simp only [tleafOk] at hok
    refine fexclQOk_sound Kt hU hok hp' (y := y - fun i => ofFx ((midOf Y).getD i.val 0)) ?_ ?_
    · rw [show (leafCert N B (trackedLb L Y tg)).w = fun i => ofFx ((radOf Y).getD i.val 0) from
        funext (w_boxLb (N := N) (B := B) _ Y rfl)]
      exact sub_mid_mem_tube hY hy
    · rw [centre_trackedLb hS.ok.c0_length hY]
      convert hs using 1
      abel

/-- **A tracked tree's leaf excludes, or puts the point in the tube.** For `y` in the leaf's
y-box with `c(p) + y` a DC solution in the search box, `y` lies in the tube of `L`. -/
theorem tleaf_sound (Kt : Contract Md Cd) {allowU : Bool} (hU : allowU = true → UnionOK Kt) {N : Netlist n r nx} {B : NetCheck.Box} {es : List (EG C n r)} {Bs : List Iv}
    (_hBs : Bs.length = n) {L : LeafData} {p : Params nx}
    (hp : (ibox (7 + nx) B).toBox.Mem p.toVec) (hS : StateAt N B L p)
    (hexcl : ∀ (Z : List Iv) (j : ℕ) (hj : j < n), Z.length = n → exclOkG C N B es Z j = true →
      ∀ v, InR (loF n Z) (hiF n Z) v → residualM Md N p v ⟨j, hj⟩ ≠ 0)
    (a : TLeaf) (Y : List Iv) (hY : Y.length = n)
    (hok : tleafOk C Cd allowU N B es Bs L (hull3 N B L) a Y = true)
    (y : Fin n → ℝ) (hy : InR (loF n Y) (hiF n Y) y)
    (hvB : InR (loF n Bs) (hiF n Bs) ((leafCert N B L).centre N.T0 p + y))
    (hs : IsDCSolutionM Md N p ((leafCert N B L).centre N.T0 p + y)) :
    y ∈ tube (leafCert N B L).w := by
  by_cases ha : a = .inside
  · subst ha
    obtain ⟨hl, hi⟩ := tubeIn_spec L.w Y hok
    intro i
    have h0 : i.val < Y.length := by rw [hY]; exact i.isLt
    have h1 : i.val < L.w.length := by rw [hl]; exact h0
    obtain ⟨c1, c2⟩ := hi i.val h0 h1
    have e1 : loF n Y i = ofFx Y[i.val].1 := by simp only [loF, List.getD_eq_getElem _ _ h0]
    have e2 : hiF n Y i = ofFx Y[i.val].2 := by simp only [hiF, List.getD_eq_getElem _ _ h0]
    have ew : (leafCert N B L).w i = ofFx L.w[i.val] := by
      simp only [leafCert, LeafCert.ofData, List.getD_eq_getElem _ _ h1]
    have f1 := ofFx_le.2 c1
    have f2 := ofFx_le.2 c2
    rw [show ofFx (-L.w[i.val]) = -ofFx L.w[i.val] by simp [ofFx_def, neg_div]] at f1
    rw [ew, abs_le]
    have := hy i
    rw [e1, e2] at this
    constructor <;> linarith [this.1, this.2]
  · exact (tleaf_ex_false Kt hU _hBs hp hS hexcl a ha Y hY hok y hy hvB hs).elim

/-- **A tracked tree covers its root** (`ttree_sound`): every DC solution `c(p) + y` in the search
box with `y` in the root y-box has `y` in the tube of `L`. -/
theorem ttree_cover (Kt : Contract Md Cd) {allowU : Bool} (hU : allowU = true → UnionOK Kt) {N : Netlist n r nx} {B : NetCheck.Box} {es : List (EG C n r)} {Bs : List Iv}
    (hBs : Bs.length = n) {L : LeafData} {p : Params nx}
    (hp : (ibox (7 + nx) B).toBox.Mem p.toVec) (hS : StateAt N B L p)
    (hexcl : ∀ (Z : List Iv) (j : ℕ) (hj : j < n), Z.length = n → exclOkG C N B es Z j = true →
      ∀ v, InR (loF n Z) (hiF n Z) v → residualM Md N p v ⟨j, hj⟩ ≠ 0)
    {t : XT TLeaf} {f : ℕ} {Y : List Iv} (hY : Y.length = n)
    (ht : checkXT n (tleafOk C Cd allowU N B es Bs L (hull3 N B L)) f t Y = true)
    (y : Fin n → ℝ) (hy : InR (loF n Y) (hiF n Y) y)
    (hvB : InR (loF n Bs) (hiF n Bs) ((leafCert N B L).centre N.T0 p + y))
    (hs : IsDCSolutionM Md N p ((leafCert N B L).centre N.T0 p + y)) :
    y ∈ tube (leafCert N B L).w := by
  obtain ⟨a, Y', hok, hY', hy'⟩ := checkXT_cover _ f t Y ht hY y hy
  exact tleaf_sound Kt hU hBs hp hS hexcl a Y' hY' hok y hy' hvB hs

/-- The root y-box holds `v − c(p)` for every `v` in the hull ± `wl` (`wl = w + ext`). -/
theorem inR_rootY {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {p : Params nx}
    {wl wh : List ℤ}
    (hS : StateAt N B L p) {Y : List Iv} {v : Fin n → ℝ} (hv : InR (loF n Y) (hiF n Y) v)
    (hd : delegOk (hull3 N B L).cmin (hull3 N B L).cmax wl wh Y = true) (hYl : Y.length = n) :
    InR (loF n (rootY wl wh (hull3 N B L).cmin (hull3 N B L).cmax))
      (hiF n (rootY wl wh (hull3 N B L).cmin (hull3 N B L).cmax))
      (v - (leafCert N B L).centre N.T0 p) := by
  obtain ⟨la, lb, lw, lh, hi⟩ := delegOk_spec _ _ _ _ Y hd
  intro i
  have h0 : i.val < Y.length := by rw [hYl]; exact i.isLt
  have h1 : i.val < (hull3 N B L).cmin.length := by rw [la]; exact h0
  have h2 : i.val < (hull3 N B L).cmax.length := by rw [lb]; exact h0
  have h3 : i.val < wl.length := by rw [lw]; exact h0
  have h4 : i.val < wh.length := by rw [lh]; exact h0
  obtain ⟨c1, c2⟩ := hi i.val h0 h1 h2 h3 h4
  have hr : (rootY wl wh (hull3 N B L).cmin (hull3 N B L).cmax).getD i.val (0, 0) =
      (-(wl.getD i.val 0 + ((hull3 N B L).cmax.getD i.val 0 - (hull3 N B L).cmin.getD i.val 0)),
        wh.getD i.val 0 + ((hull3 N B L).cmax.getD i.val 0 - (hull3 N B L).cmin.getD i.val 0)) := by
    simp [rootY, List.getD_eq_getElem?_getD, h3]
  have hvi := hv i
  have hci := hS.hull i
  simp only [loF, hiF, List.getD_eq_getElem _ _ h0] at hvi
  simp only [loF, hiF, hr, Pi.sub_apply]
  simp only [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2,
    List.getD_eq_getElem _ _ h3, List.getD_eq_getElem _ _ h4] at hci ⊢
  have f1 := ofFx_le.2 c1
  have f2 := ofFx_le.2 c2
  rw [ofFx_sub] at f1
  rw [ofFx_add] at f2
  constructor
  · rw [show ofFx (-(wl[i.val] + ((hull3 N B L).cmax[i.val] - (hull3 N B L).cmin[i.val]))) =
      -(ofFx wl[i.val] + (ofFx (hull3 N B L).cmax[i.val] - ofFx (hull3 N B L).cmin[i.val])) by
        simp [ofFx_def]; ring]
    linarith [hvi.1, hci.2]
  · rw [ofFx_add, ofFx_sub]
    linarith [hvi.2, hci.1]

/-- `rootIn` per index. -/
theorem rootIn_spec (q : List Iv) (a b : List ℤ) (Y : List Iv) (h : rootIn q a b Y = true) :
    q.length = Y.length ∧ a.length = Y.length ∧ b.length = Y.length ∧
      ∀ i (h0 : i < Y.length) (h1 : i < q.length) (h2 : i < a.length) (h3 : i < b.length),
        q[i].1 ≤ Y[i].1 + a[i] ∧ Y[i].2 + b[i] ≤ q[i].2 := by
  induction Y generalizing q a b with
  | nil =>
    rcases q with _ | ⟨x, q⟩ <;> rcases a with _ | ⟨z, a⟩ <;> rcases b with _ | ⟨u, b⟩ <;>
      simp [rootIn] at h ⊢
  | cons t Y ih =>
    rcases q with _ | ⟨x, q⟩ <;> rcases a with _ | ⟨z, a⟩ <;> rcases b with _ | ⟨u, b⟩ <;>
      simp only [rootIn, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨lq, la, lb, hi⟩ := ih q a b h3
    refine ⟨by simp [lq], by simp [la], by simp [lb], fun i h0 h1' h2' h3' => ?_⟩
    cases i with
    | zero => exact ⟨h1, h2⟩
    | succ i =>
      exact hi i (by simpa using h0) (by simpa using h1') (by simpa using h2') (by simpa using h3')

/-- `D k` of a shift tree: `y` in the y-box and `d` in the difference hull `[a, b]` put `y + d`
in the root `q`. -/
theorem inR_rootIn {q : List Iv} {a b : List ℤ} {Y : List Iv} (h : rootIn q a b Y = true)
    (hY : Y.length = n) {y d : Fin n → ℝ} (hy : InR (loF n Y) (hiF n Y) y)
    (hd : ∀ i : Fin n, ofFx (a.getD i.val 0) ≤ d i ∧ d i ≤ ofFx (b.getD i.val 0)) :
    InR (loF n q) (hiF n q) (y + d) ∧ q.length = n := by
  obtain ⟨lq, la, lb, hi⟩ := rootIn_spec q a b Y h
  refine ⟨fun i => ?_, by rw [lq, hY]⟩
  have h0 : i.val < Y.length := by rw [hY]; exact i.isLt
  have h1 : i.val < q.length := by rw [lq]; exact h0
  have h2 : i.val < a.length := by rw [la]; exact h0
  have h3 : i.val < b.length := by rw [lb]; exact h0
  obtain ⟨c1, c2⟩ := hi i.val h0 h1 h2 h3
  have hyi := hy i
  have hdi := hd i
  simp only [loF, hiF, List.getD_eq_getElem _ _ h0] at hyi
  simp only [List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ h3] at hdi
  simp only [loF, hiF, List.getD_eq_getElem _ _ h1, Pi.add_apply]
  have f1 := ofFx_le.2 c1
  have f2 := ofFx_le.2 c2
  rw [ofFx_add] at f1 f2
  constructor <;> linarith [hyi.1, hyi.2, hdi.1, hdi.2]

/-- The root of a shift tree over the absolute box `Z` holds `v − c` for every `v ∈ Z`, when `c`
lies in `[cmin, cmax]`. -/
theorem inR_rootZ {Z : List Iv} (hZ : Z.length = n) {cmin cmax : List ℤ} {c v : Fin n → ℝ}
    (hc : ∀ i : Fin n, ofFx (cmin.getD i.val 0) ≤ c i ∧ c i ≤ ofFx (cmax.getD i.val 0))
    (hv : InR (loF n Z) (hiF n Z) v) :
    InR (loF n (rootZ Z cmin cmax)) (hiF n (rootZ Z cmin cmax)) (v - c) ∧
      (rootZ Z cmin cmax).length = n := by
  refine ⟨fun i => ?_, by simp [rootZ, hZ]⟩
  have h0 : i.val < Z.length := by rw [hZ]; exact i.isLt
  have hr : (rootZ Z cmin cmax).getD i.val (0, 0) =
      ((Z.getD i.val (0, 0)).1 - cmax.getD i.val 0, (Z.getD i.val (0, 0)).2 - cmin.getD i.val 0) := by
    simp [rootZ, List.getD_eq_getElem?_getD, h0]
  have hvi := hv i
  have hci := hc i
  simp only [loF, hiF] at hvi
  simp only [loF, hiF, hr, Pi.sub_apply, ofFx_sub]
  constructor <;> linarith [hvi.1, hvi.2, hci.1, hci.2]

/-- The centre of a difference record is the difference of the centres. -/
theorem centre_diffLb {N : Netlist n r nx} {B : NetCheck.Box} {a b : LeafData}
    (ha : LeafOK N B a) (hb : LeafOK N B b) (T0 : ℝ) (p : Params nx) :
    (leafCert N B (diffLb n N.mosList.length a b)).centre T0 p =
      (leafCert N B a).centre T0 p - (leafCert N B b).centre T0 p := by
  have hc : ∀ i : Fin n, (List.zipWith (· - ·) a.c0 b.c0).getD i.val 0 =
      a.c0.getD i.val 0 - b.c0.getD i.val 0 := by
    intro i
    have h1 : i.val < a.c0.length := by rw [ha.c0_length]; exact i.isLt
    have h2 : i.val < b.c0.length := by rw [hb.c0_length]; exact i.isLt
    simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2]
  have hS : ∀ (i : Fin n) (j : ℕ), j < 7 + nx + 1 →
      ((List.zipWith (List.zipWith (· - ·)) a.S b.S).getD i.val []).getD j 0 =
        (a.S.getD i.val []).getD j 0 - (b.S.getD i.val []).getD j 0 := by
    intro i j hj
    have h1 : i.val < a.S.length := by rw [ha.S_length]; exact i.isLt
    have h2 : i.val < b.S.length := by rw [hb.S_length]; exact i.isLt
    have r1 := ha.S_row i.val i.isLt
    have r2 := hb.S_row i.val i.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at r1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at r2
    have j1 : j < a.S[i.val].length := by omega
    have j2 : j < b.S[i.val].length := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2, List.getElem?_eq_getElem j1, List.getElem?_eq_getElem j2]
  have hS' : ∀ (i : Fin n) (j : Fin (7 + nx)),
      ofFx (((List.zipWith (List.zipWith (· - ·)) a.S b.S).getD i.val []).getD j.val 0) =
        ofFx ((a.S.getD i.val []).getD j.val 0) - ofFx ((b.S.getD i.val []).getD j.val 0) :=
    fun i j => by rw [hS i j.val (by omega), ofFx_sub]
  funext i
  simp only [LeafCert.centre, leafCert, LeafCert.ofData, diffLb, shiftLb, Pi.add_apply,
    Pi.sub_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [hc i, ofFx_sub, hS i (7 + nx) (by omega), ofFx_sub]
  simp only [hS', sub_mul, Finset.sum_sub_distrib]
  ring

/-- **A shift tree's leaf** (spec §14.15.5, `X`): a DC solution `c_s(p) + y` in the search box
and in the `X` leaf's box `Z`, with `y` in the leaf's y-box, lies in the tube of some state
(`D k`), or the leaf excludes it. -/
theorem sleaf_sound (Kt : Contract Md Cd) {allowU : Bool} (hU : allowU = true → UnionOK Kt)
    {N : Netlist n r nx} {B : NetCheck.Box} {es : List (EG C n r)} {Bs : List Iv}
    (hBs : Bs.length = n) {recs : List LeafData} {extLo extHi : List (List ℤ)}
    {tts : List (XT TLeaf)} {p : Params nx}
    (hp : (ibox (7 + nx) B).toBox.Mem p.toVec)
    (hexcl : ∀ (Z : List Iv) (j : ℕ) (hj : j < n), Z.length = n → exclOkG C N B es Z j = true →
      ∀ v, InR (loF n Z) (hiF n Z) v → residualM Md N p v ⟨j, hj⟩ ≠ 0)
    (hrec : ∀ k (hk : k < recs.length), StateAt N B recs[k] p ∧
      checkXT n (tleafOk C Cd allowU N B es Bs recs[k] (hull3 N B recs[k])) Parse.maxSplits (ttAt3 tts k)
        (rootY (wext recs[k].w (extLo.getD k [])) (wext recs[k].w (extHi.getD k []))
          (hull3 N B recs[k]).cmin (hull3 N B recs[k]).cmax) = true)
    {Z : List Iv} (hZ : Z.length = n) {Ls : LeafData} (hS : StateAt N B Ls p)
    (a : SLeaf) (Y : List Iv) (hY : Y.length = n)
    (hok : sleafOk C Cd allowU N B es recs extLo extHi Z Ls (hull3 N B Ls) a Y = true)
    (y : Fin n → ℝ) (hy : InR (loF n Y) (hiF n Y) y)
    (hvZ : InR (loF n Z) (hiF n Z) ((leafCert N B Ls).centre N.T0 p + y))
    (hvB : InR (loF n Bs) (hiF n Bs) ((leafCert N B Ls).centre N.T0 p + y))
    (hs : IsDCSolutionM Md N p ((leafCert N B Ls).centre N.T0 p + y)) :
    ∃ k, ∃ hk : k < recs.length,
      (leafCert N B Ls).centre N.T0 p + y - (leafCert N B recs[k]).centre N.T0 p ∈
        tube (leafCert N B recs[k]).w := by
  have hx : ∀ a' : TLeaf, a' ≠ .inside →
      tleafOk C Cd allowU N B es Z Ls (hull3 N B Ls) a' Y = true → False :=
    fun a' ha' h => tleaf_ex_false Kt hU hZ hp hS hexcl a' ha' Y hY h y hy hvZ hs
  cases a with
  | out =>
    simp only [sleafOk] at hok
    exact (hx (.excl 0) (by simp) (by simp only [tleafOk, Bool.or_eq_true]; exact Or.inl hok)).elim
  | ex a' =>
    simp only [sleafOk, Bool.and_eq_true] at hok
    obtain ⟨h1, h2⟩ := hok
    refine (hx a' ?_ h2).elim
    rintro rfl
    simp at h1
  | kx k i tg =>
    simp only [sleafOk] at hok
    split at hok
    · exact (hx _ (by simp) hok).elim
    · exact absurd hok (by simp)
  | kq k i tg =>
    simp only [sleafOk] at hok
    split at hok
    · exact (hx _ (by simp) hok).elim
    · exact absurd hok (by simp)
  | deleg k =>
    simp only [sleafOk] at hok
    split at hok
    · rename_i L hL
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hL
      obtain ⟨hSk, ht⟩ := hrec k hk
      simp only [Bool.and_eq_true] at hok
      obtain ⟨⟨hsh, hwp⟩, hin⟩ := hok
      have hLd : LeafOK N B (diffLb n N.mosList.length Ls recs[k]) :=
        ⟨hsh, hwp, hS.ok.2.2.1, hS.ok.2.2.2⟩
      have hd : ∀ i : Fin n, ofFx ((centreHull B (leafTheta N B)
          (diffLb n N.mosList.length Ls recs[k])).1.getD i.val 0) ≤
            ((leafCert N B Ls).centre N.T0 p - (leafCert N B recs[k]).centre N.T0 p) i ∧
          ((leafCert N B Ls).centre N.T0 p - (leafCert N B recs[k]).centre N.T0 p) i ≤
            ofFx ((centreHull B (leafTheta N B)
              (diffLb n N.mosList.length Ls recs[k])).2.getD i.val 0) := by
        intro i
        rw [← centre_diffLb hS.ok hSk.ok]
        exact centreHull_sound hLd hp i
      obtain ⟨hroot, hrl⟩ := inR_rootIn hin hY hy hd
      have e : (leafCert N B recs[k]).centre N.T0 p +
          (y + ((leafCert N B Ls).centre N.T0 p - (leafCert N B recs[k]).centre N.T0 p)) =
            (leafCert N B Ls).centre N.T0 p + y := by abel
      refine ⟨k, hk, ?_⟩
      have := ttree_cover Kt hU hBs hp hSk hexcl hrl ht _ hroot (by rw [e]; exact hvB)
        (by rw [e]; exact hs)
      convert this using 1
      abel
    · exact absurd hok (by simp)

/-- **An absolute tree's leaf** (`atree_sound`): a DC solution `v` in the search box and in the
leaf box lies in the tube of some state. -/
theorem aleaf_sound (Kt : Contract Md Cd) {allowU : Bool} (hU : allowU = true → UnionOK Kt) {N : Netlist n r nx} {B : NetCheck.Box} {es : List (EG C n r)} {Bs : List Iv}
    (hBs : Bs.length = n) {recs : List LeafData} {extLo extHi : List (List ℤ)}
    {tts : List (XT TLeaf)}
    {p : Params nx}
    (hp : (ibox (7 + nx) B).toBox.Mem p.toVec)
    (hexcl : ∀ (Z : List Iv) (j : ℕ) (hj : j < n), Z.length = n → exclOkG C N B es Z j = true →
      ∀ v, InR (loF n Z) (hiF n Z) v → residualM Md N p v ⟨j, hj⟩ ≠ 0)
    (hrec : ∀ k (hk : k < recs.length), StateAt N B recs[k] p ∧
      checkXT n (tleafOk C Cd allowU N B es Bs recs[k] (hull3 N B recs[k])) Parse.maxSplits (ttAt3 tts k)
        (rootY (wext recs[k].w (extLo.getD k [])) (wext recs[k].w (extHi.getD k []))
          (hull3 N B recs[k]).cmin (hull3 N B recs[k]).cmax) = true)
    (a : ALeaf) (Y : List Iv) (hY : Y.length = n) (hok : aleafOk C Cd allowU N B es recs extLo extHi a Y = true)
    (v : Fin n → ℝ) (hv : InR (loF n Y) (hiF n Y) v) (hvB : InR (loF n Bs) (hiF n Bs) v)
    (hs : IsDCSolutionM Md N p v) :
    ∃ k, ∃ hk : k < recs.length,
      v - (leafCert N B recs[k]).centre N.T0 p ∈ tube (leafCert N B recs[k]).w := by
  have hp' : NetSound.InBox B p := hp
  cases a with
  | deleg k =>
    simp only [aleafOk] at hok
    split at hok
    · rename_i L hL
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hL
      obtain ⟨hS, ht⟩ := hrec k hk
      have hroot := inR_rootY hS hv hok hY
      have hrl : (rootY (wext recs[k].w (extLo.getD k [])) (wext recs[k].w (extHi.getD k []))
          (hull3 N B recs[k]).cmin (hull3 N B recs[k]).cmax).length = n := by
        obtain ⟨-, -, lw, -, -⟩ := delegOk_spec _ _ _ _ Y hok
        simp only [rootY, List.length_map, List.length_range]
        rw [lw, hY]
      have e : (leafCert N B recs[k]).centre N.T0 p + (v - (leafCert N B recs[k]).centre N.T0 p) = v := by
        abel
      refine ⟨k, hk, ttree_cover Kt hU hBs hp hS hexcl hrl ht _ hroot (by rw [e]; exact hvB)
        (by rw [e]; exact hs)⟩
    · exact absurd hok (by simp)
  | excl j =>
    exfalso
    simp only [aleafOk] at hok
    have hj : j < n := by
      simp only [exclOkG, Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.1
    exact hexcl Y j hj hY hok v hv (congrFun ((isDCSolutionM_iff Md N p v).1 hs) ⟨j, hj⟩)
  | fx j tg =>
    exfalso
    simp only [aleafOk] at hok
    refine fexclOk_sound Kt hU hok hp' (y := v - fun i => ofFx ((midOf Y).getD i.val 0)) ?_ ?_
    · rw [show (leafCert N B (absLb n (7 + nx) Y tg)).w = fun i => ofFx ((radOf Y).getD i.val 0) from
        funext (w_boxLb (N := N) (B := B) _ Y rfl)]
      exact sub_mid_mem_tube hY hv
    · rw [centre_absLb]
      convert hs using 1
      abel
  | kx k i tg =>
    exfalso
    simp only [aleafOk] at hok
    split at hok
    · refine fexclOk_sound Kt hU hok hp' (y := v - fun i => ofFx ((midOf Y).getD i.val 0)) ?_ ?_
      · rw [show (leafCert N B (absLb n (7 + nx) Y tg)).w = fun i => ofFx ((radOf Y).getD i.val 0) from
          funext (w_boxLb (N := N) (B := B) _ Y rfl)]
        exact sub_mid_mem_tube hY hv
      · rw [centre_absLb]
        convert hs using 1
        abel
    · exact absurd hok (by simp)
  | ux u tg =>
    exfalso
    simp only [aleafOk] at hok
    refine fexclOk_sound Kt hU hok hp' (y := v - fun i => ofFx ((midOf Y).getD i.val 0)) ?_ ?_
    · rw [show (leafCert N B (absLb n (7 + nx) Y tg)).w = fun i => ofFx ((radOf Y).getD i.val 0) from
        funext (w_boxLb (N := N) (B := B) _ Y rfl)]
      exact sub_mid_mem_tube hY hv
    · rw [centre_absLb]
      convert hs using 1
      abel
  | fq _ tg | uq _ tg =>
    exfalso
    simp only [aleafOk] at hok
    refine fexclQOk_sound Kt hU hok hp' (y := v - fun i => ofFx ((midOf Y).getD i.val 0)) ?_ ?_
    · rw [show (leafCert N B (absLb n (7 + nx) Y tg)).w = fun i => ofFx ((radOf Y).getD i.val 0) from
        funext (w_boxLb (N := N) (B := B) _ Y rfl)]
      exact sub_mid_mem_tube hY hv
    · rw [centre_absLb]
      convert hs using 1
      abel
  | kq k i tg =>
    exfalso
    simp only [aleafOk] at hok
    split at hok
    · refine fexclQOk_sound Kt hU hok hp' (y := v - fun i => ofFx ((midOf Y).getD i.val 0)) ?_ ?_
      · rw [show (leafCert N B (absLb n (7 + nx) Y tg)).w = fun i => ofFx ((radOf Y).getD i.val 0) from
          funext (w_boxLb (N := N) (B := B) _ Y rfl)]
        exact sub_mid_mem_tube hY hv
      · rw [centre_absLb]
        convert hs using 1
        abel
    · exact absurd hok (by simp)
  | shift c0 S t =>
    simp only [aleafOk, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨⟨hsh, hwp⟩, hth⟩, hnet⟩, ht⟩ := hok
    have hL : LeafOK N B (shiftLb n N.mosList.length c0 S) := ⟨hsh, hwp, hth, hnet⟩
    have hS : StateAt N B (shiftLb n N.mosList.length c0 S) p :=
      ⟨hL, fun i => centreHull_sound hL hp i⟩
    obtain ⟨hroot, hrl⟩ := inR_rootZ hY hS.hull hv
    obtain ⟨a, Y', hok', hY', hy'⟩ := checkXT_cover _ _ t _ ht hrl _ hroot
    have e : (leafCert N B (shiftLb n N.mosList.length c0 S)).centre N.T0 p +
        (v - (leafCert N B (shiftLb n N.mosList.length c0 S)).centre N.T0 p) = v := by abel
    obtain ⟨k, hk, hmem⟩ := sleaf_sound Kt hU hBs hp hexcl hrec hY hS a Y' hY' hok' _ hy'
      (by rw [e]; exact hv) (by rw [e]; exact hvB) (by rw [e]; exact hs)
    rw [e] at hmem
    exact ⟨k, hk, hmem⟩

/-- The search box in real numbers is the fixed-point one. -/
theorem inR_of_inBoxF {N : Netlist n r nx} {R : Ranges nx} {Bsr : List Interval}
    {W : List (List Interval)} (F : SFacts N R Bsr W) {v : Fin n → ℝ} (hv : Net.InBox (boxF n Bsr) v) :
    InR (loF n (Bsr.map ivFix)) (hiF n (Bsr.map ivFix)) v := by
  have hBlo : (fun i : Fin n => (((boxF n Bsr i).lo : ℚ) : ℝ)) = loF n (Bsr.map ivFix) := by
    funext i
    rw [boxF_eq F.blen i]
    simp only [loF, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [F.blen]; exact i.isLt), Option.map_some, Option.getD_some, ivFix]
    exact (ofFx_fixOf _ (exLo_of (F.bexact _ (List.getElem_mem _)))).symm
  have hBhi : (fun i : Fin n => (((boxF n Bsr i).hi : ℚ) : ℝ)) = hiF n (Bsr.map ivFix) := by
    funext i
    rw [boxF_eq F.blen i]
    simp only [hiF, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [F.blen]; exact i.isLt), Option.map_some, Option.getD_some, ivFix]
    exact (ofFx_fixOf _ (exHi_of (F.bexact _ (List.getElem_mem _)))).symm
  have := inR_of_inBox hv
  rw [hBlo, hBhi] at this
  exact this

/-- The window of state `k` holds its tube around the centre hull. -/
theorem window_of_hull {N : Netlist n r nx} {R : Ranges nx} {Bsr : List Interval}
    {W : List (List Interval)} (F : SFacts N R Bsr W) {B : NetCheck.Box} {L : LeafData}
    {p : Params nx} (hS : StateAt N B L p) (k : ℕ) (hkW : k < W.length)
    (hwin : windowOk ((W.map fun w => w.map ivFix).getD k []) (hull3 N B L).cmin (hull3 N B L).cmax
      L.w = true) (i : Fin n) :
    (((boxF n (W[k]'hkW) i).lo : ℚ) : ℝ) ≤ (leafCert N B L).centre N.T0 p i - (leafCert N B L).w i ∧
      (leafCert N B L).centre N.T0 p i + (leafCert N B L).w i ≤ (((boxF n (W[k]'hkW) i).hi : ℚ) : ℝ) := by
  have hwlen : (W[k]'hkW).length = n := F.wlen _ (List.getElem_mem _)
  have hg : (W.map fun w => w.map ivFix).getD k [] = (W[k]'hkW).map ivFix := by
    rw [List.getD_eq_getElem _ _ (by simpa using hkW)]; simp
  rw [hg] at hwin
  obtain ⟨la, lb, lw, hwi⟩ := windowOk_spec _ _ _ _ hwin
  have hv : i.val < ((W[k]'hkW).map ivFix).length := by simp [hwlen]
  have ha : i.val < (hull3 N B L).cmin.length := by rw [la]; exact hv
  have hb : i.val < (hull3 N B L).cmax.length := by rw [lb]; exact hv
  have hw : i.val < L.w.length := by rw [lw]; exact hv
  obtain ⟨c1, c2⟩ := hwi i.val hv ha hb hw
  simp only [List.getElem_map, ivFix] at c1 c2
  have hwe : ivExact ((W[k]'hkW)[i.val]'(by rw [hwlen]; exact i.isLt)) = true :=
    F.wexact _ (List.getElem_mem _) _ (List.getElem_mem _)
  have hci := hS.hull i
  rw [boxF_eq hwlen i]
  have ew : (leafCert N B L).w i = ofFx L.w[i.val] := by
    simp only [leafCert, LeafCert.ofData, List.getD_eq_getElem _ _ hw]
  rw [ew]
  simp only [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at hci
  constructor
  · rw [← ofFx_fixOf _ (exLo_of hwe)]
    have := ofFx_le.2 c1
    rw [ofFx_sub] at this
    linarith [hci.1]
  · rw [← ofFx_fixOf _ (exHi_of hwe)]
    have := ofFx_le.2 c2
    rw [ofFx_add] at this
    linarith [hci.2]

/-- **One parameter point of a passing v3 leaf** (`leaf3_sound`): the per-point part of
`AllStatesM`. -/
theorem leaf3_point (Kt : Contract Md Cd) (Ks : ContractS Md C) {allowU : Bool}
    (hU : allowU = true → UnionOK Kt) {N : Netlist n r nx} {R : Ranges nx} {Bsr : List Interval}
    {W : List (List Interval)} (F : SFacts N R Bsr W) (B : NetCheck.Box) (d : PLeaf3)
    (hmu : ∀ pol, 0 ≤ (B.getD (polBase pol) (0, 0)).1)
    (h : checkSLeaf3G C Cd allowU N (W.map fun w => w.map ivFix) (Bsr.map ivFix) B d = true)
    (p : Params nx) (hp : (ibox (7 + nx) B).toBox.Mem p.toVec) :
    (∀ v, Net.InBox (boxF n Bsr) v → IsDCSolutionM Md N p v → ∃ w ∈ winF n W, Net.InBox w v) ∧
      (∀ w ∈ winF n W, ∃! v, Net.InBox w v ∧ IsDCSolutionM Md N p v) := by
  have hp' : NetSound.InBox B p := hp
  simp only [checkSLeaf3G, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hpre, hlen⟩, htl⟩, hlo⟩, hel⟩, ⟨hdev, hall⟩, hat⟩ := h
  rw [List.length_map] at hlen htl hlo hel
  set es := prepG C N B (leafTheta N B)
  set Bs := Bsr.map ivFix
  have hBs : Bs.length = n := by simp [Bs, F.blen]
  have hexcl : ∀ (Z : List Iv) (j : ℕ) (hj : j < n), Z.length = n → exclOkG C N B es Z j = true →
      ∀ v, InR (loF n Z) (hiF n Z) v → residualM Md N p v ⟨j, hj⟩ ≠ 0 :=
    fun Z j hj hZ hx => exclStageG Ks N F.t0 hpre hp' hmu F.mos F.res hdev hZ hj hx
  have hrk : ∀ k (hk : k < d.recs.length), recAt3 d.recs k = d.recs[k] := fun k hk => by
    simp only [recAt3, List.getD_eq_getElem _ _ hk]
  have hst : ∀ k (hk : k < d.recs.length),
      tubeLeafOk Cd N B d.recs[k] = true ∧
      windowOk ((W.map fun w => w.map ivFix).getD k []) (hull3 N B d.recs[k]).cmin
        (hull3 N B d.recs[k]).cmax d.recs[k].w = true ∧
      checkXT n (tleafOk C Cd allowU N B es Bs d.recs[k] (hull3 N B d.recs[k])) Parse.maxSplits
        (ttAt3 d.tts k) (rootY (wext d.recs[k].w (d.extLo.getD k []))
          (wext d.recs[k].w (d.extHi.getD k [])) (hull3 N B d.recs[k]).cmin
          (hull3 N B d.recs[k]).cmax) = true := by
    intro k hk
    have := (hall k (by rw [List.length_map]; omega))
    rw [hrk k hk] at this
    simp only [stateOk3, Bool.and_eq_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hSt : ∀ k (hk : k < d.recs.length), StateAt N B d.recs[k] p := fun k hk =>
    stateAt_of (hst k hk).1 hp
  have hKW : (winF n W).length = d.recs.length := by rw [winF_length, hlen]
  let Reg : Fin (winF n W).length → Set (Fin n → ℝ) := fun k =>
    Excl.Reg ((leafCert N B (d.recs[k.val]'(hKW ▸ k.isLt))).centre N.T0 p)
      (leafCert N B (d.recs[k.val]'(hKW ▸ k.isLt))).w
  have huniq : ∀ k : Fin (winF n W).length, _ := fun k =>
    tube_unique_M Kt N (ibox (7 + nx) B).toBox _
      (tubeLeafOk_soundM Kt (hst k.val (hKW ▸ k.isLt)).1) p hp
  refine point_of_regionsM Md N p (boxF n Bsr) (winF n W) F.apart F.sub Reg
    (fun k v hv => ?_) (fun k => ?_) (fun k => ?_) (fun v hv hs => ?_)
  · -- the region lies in the window
    have hkW : k.val < W.length := by rw [← winF_length W]; exact k.isLt
    have eW : (winF n W)[k] = boxF n (W[k.val]'hkW) := by
      simp only [winF]; exact List.getElem_map (boxF n)
    rw [eW]
    exact inBox_of_reg (window_of_hull F (hSt k.val (hKW ▸ k.isLt)) k.val hkW
      (hst k.val (hKW ▸ k.isLt)).2.1) hv
  · -- existence
    obtain ⟨y, hy, hs, -, -⟩ := huniq k
    exact ⟨_ + y, by show _ + y - _ ∈ tube _; simpa using hy, hs⟩
  · -- uniqueness
    obtain ⟨y, -, -, -, hu⟩ := huniq k
    intro v hv v' hv' hs hs'
    have e : ∀ u, (leafCert N B (d.recs[k.val]'(hKW ▸ k.isLt))).centre N.T0 p +
        (u - (leafCert N B (d.recs[k.val]'(hKW ▸ k.isLt))).centre N.T0 p) = u := fun u => by abel
    have h1 := hu _ hv (by rw [e]; exact hs)
    have h2 := hu _ hv' (by rw [e]; exact hs')
    rw [← e v, ← e v', h1, h2]
  · -- the cover
    have hvR := inR_of_inBoxF F hv
    obtain ⟨a, Y, hok, hY, hvY⟩ := checkXT_cover _ _ d.atr Bs hat hBs v hvR
    obtain ⟨k, hk, hin⟩ := aleaf_sound Kt hU hBs hp hexcl
      (fun k hk => ⟨hSt k hk, (hst k hk).2.2⟩) a Y hY hok v hvY hvR hs
    exact ⟨⟨k, hKW ▸ hk⟩, hin⟩

/-! ## The parameter tree and the check -/

theorem checkSTree3G_cover (allowU : Bool) (N : Netlist n r nx) (Wx : List (List Iv)) (Bs : List Iv)
    (Lo : ℕ → ℤ) :
    ∀ (k : ℕ) (t : STree3) (B : NetCheck.Box), checkSTree3G C Cd allowU N Wx Bs k t B = true →
      B.length = 7 + nx → (∀ j, Lo j ≤ (B.getD j (0, 0)).1) → ∀ x, (ibox (7 + nx) B).toBox.Mem x →
      ∃ B' d, checkSLeaf3G C Cd allowU N Wx Bs B' d = true ∧ B'.length = 7 + nx ∧
        (∀ j, Lo j ≤ (B'.getD j (0, 0)).1) ∧ (ibox (7 + nx) B').toBox.Mem x
  | _, .leaf d, B, h, hl, hL, x, hx =>
    ⟨B, d, by simpa [checkSTree3G] using h, hl, hL, hx⟩
  | 0, .split _ _ _ _, _, h, _, _, _, _ => by simp [checkSTree3G] at h
  | k + 1, .split dim cut lo hi, B, h, hl, hL, x, hx => by
    simp only [checkSTree3G, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    have hdim : dim < 7 + nx := hl ▸ hd
    rcases le_total (x ⟨dim, hdim⟩) (ofFx cut) with hxt | hxt
    · refine checkSTree3G_cover allowU N Wx Bs Lo k lo _ hlo (by rw [lowerBox_length, hl])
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
    · refine checkSTree3G_cover allowU N Wx Bs Lo k hi _ hhi (by rw [upperBox_length, hl])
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

/-- **Soundness of `checkStates3G`** under a DC contract and a states contract at the same
model: `AllStatesM`. -/
theorem checkStates3G_soundM (Kt : Contract Md Cd) (Ks : ContractS Md C) {allowU : Bool}
    (hU : allowU = true → UnionOK Kt) (N : Netlist n r nx) (R : Ranges nx) (Bsr : List Interval)
    (W : List (List Interval)) (t : STree3) (h : checkStates3G C Cd allowU N R Bsr W t = true) :
    AllStatesM Md N R (boxF n Bsr) (winF n W) := by
  simp only [checkStates3G, Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, -⟩, hs⟩, ht⟩ := h
  have F := struct_facts hs
  refine ⟨F.apart, F.sub, exists_in_of_rangesOk F.ranges, F.bwf, fun p hp => ?_⟩
  obtain ⟨B', d, hc, hl, hL, hm⟩ := checkSTree3G_cover allowU N _ _
    (fun j => ((rootBox R).getD j (0, 0)).1) _ t (rootBox R) ht
    (rootBox_length F.ranges) (fun _ => le_rfl) p.toVec (rootBox_mem F.ranges p hp)
  exact leaf3_point Kt Ks hU F B' d (fun pol => (root_mu F pol).trans (hL _)) hc p hm

/-- **Soundness of the v3 text form** (`NS3`): a passing `checkSCert3G C Cd` gives `AllStatesM Md`
for every model `Md` with a DC contract against `Cd` and a states contract against `C`. -/
theorem checkSCert3G_soundM (Kt : Contract Md Cd) (Ks : ContractS Md C) {allowU : Bool}
    (hU : allowU = true → UnionOK Kt) (N : Netlist n r nx) (R : Ranges nx) (Bsr : List Interval)
    (W : List (List Interval)) (s : String) (h : checkSCert3G C Cd allowU N R Bsr W s = true) :
    AllStatesM Md N R (boxF n Bsr) (winF n W) := by
  unfold checkSCert3G at h
  split at h
  · exact checkStates3G_soundM Kt Ks hU N R Bsr W _ h
  · exact absurd h (by simp)

end Point

/-- **The v3 check on the reference model** (union tags allowed): `Net.AllStates`. -/
theorem checkSCert3_level1t_sound (N : Netlist n r nx) (R : Ranges nx) (Bsr : List Interval)
    (W : List (List Interval)) (s : String)
    (h : checkSCert3G level1tS level1t true N R Bsr W s = true) :
    AllStates N R (boxF n Bsr) (winF n W) :=
  (allStatesM_level1t N R _ _).1
    (checkSCert3G_soundM level1tContract level1tContractS (fun _ => unionOK_level1t) N R Bsr W s h)

end NetSound.States
