import AnalogLean.Net.Dev.StatesV3Leaf
import AnalogLean.Net.Dev.ConfineSem
import NetCheck.Dev.Confine

/-!
# Soundness of the confinement check

`checkCCertG_soundM Kt Ks hU`: for a model `Md` with a DC contract `Kt : Contract Md Cd` and a
states contract `Ks : ContractS Md C`, a passing `NetCheck.Dev.checkCCertG C Cd allowU` gives
`Net.ConfinedM Md` (union exclusion tags need `UnionOK Kt` through `hU`, as in v3). Reference
instance `checkCCert_sound`: `NetCheck.checkCCert` gives `Net.Confined`.

The proof is the v3 absolute-tree argument without state records: a node tree covers the search
box (`checkXT_cover`); a leaf `R` lies in the region (`confInOk_spec`); every other leaf is an
exclusion leaf of the absolute tree, and `aleaf_sound` with no records leaves no DC solution in it.
-/

namespace NetSound.States

open NetCheck NetCheck.States NetCheck.States3 Net Net.Excl Net.StatesLeaf
open NetCheck.Dev

variable {n r nx : ℕ} {Md : DevModel} {C : DevCheckS} {Cd : DevCheck}

theorem confInOk_spec : ∀ (g Y : List Iv), confInOk g Y = true →
    g.length = Y.length ∧ ∀ i (h0 : i < Y.length) (h1 : i < g.length), g[i].1 ≤ Y[i].1 ∧ Y[i].2 ≤ g[i].2
  | [], [], _ => ⟨rfl, fun i h0 _ => absurd h0 (by simp)⟩
  | a :: g, y :: Y, h => by
    simp only [confInOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨hl, hi⟩ := confInOk_spec g Y h3
    refine ⟨by simp [hl], fun i h0 h1' => ?_⟩
    cases i with
    | zero => exact ⟨h1, h2⟩
    | succ i => exact hi i (by simpa using h0) (by simpa using h1')
  | [], _ :: _, h => by simp [confInOk] at h
  | _ :: _, [], h => by simp [confInOk] at h

/-- A leaf box inside the (exact) region: its points lie in the region. -/
theorem inBox_of_confInOk {Rg : List Interval} (hl : Rg.length = n)
    (he : ∀ I ∈ Rg, ivExact I = true) {Y : List Iv} (hY : Y.length = n)
    (h : confInOk (Rg.map ivFix) Y = true) {v : Fin n → ℝ} (hv : InR (loF n Y) (hiF n Y) v) :
    Net.InBox (boxF n Rg) v := by
  obtain ⟨-, hi⟩ := confInOk_spec _ _ h
  intro i
  have h0 : i.val < Y.length := by rw [hY]; exact i.isLt
  have h1 : i.val < (Rg.map ivFix).length := by rw [List.length_map, hl]; exact i.isLt
  have h2 : i.val < Rg.length := by rw [hl]; exact i.isLt
  obtain ⟨c1, c2⟩ := hi i.val h0 h1
  simp only [List.getElem_map, ivFix] at c1 c2
  have hwe : ivExact (Rg[i.val]'h2) = true := he _ (List.getElem_mem _)
  have hvi := hv i
  simp only [loF, hiF, List.getD_eq_getElem _ _ h0] at hvi
  rw [boxF_eq hl i]
  constructor
  · rw [← ofFx_fixOf _ (exLo_of hwe)]
    exact (ofFx_le.2 c1).trans hvi.1
  · rw [← ofFx_fixOf _ (exHi_of hwe)]
    exact hvi.2.trans (ofFx_le.2 c2)

theorem checkCTreeG_cover (allowU : Bool) (N : Netlist n r nx) (Rg Bs : List Iv) (Lo : ℕ → ℤ) :
    ∀ (k : ℕ) (t : CTree) (B : NetCheck.Box), checkCTreeG C Cd allowU N Rg Bs k t B = true →
      B.length = 7 + nx → (∀ j, Lo j ≤ (B.getD j (0, 0)).1) → ∀ x, (ibox (7 + nx) B).toBox.Mem x →
      ∃ B' t', checkCLeafG C Cd allowU N Rg Bs B' t' = true ∧ B'.length = 7 + nx ∧
        (∀ j, Lo j ≤ (B'.getD j (0, 0)).1) ∧ (ibox (7 + nx) B').toBox.Mem x
  | _, .leaf t, B, h, hl, hL, x, hx =>
    ⟨B, t, by simpa [checkCTreeG] using h, hl, hL, hx⟩
  | 0, .split _ _ _ _, _, h, _, _, _, _ => by simp [checkCTreeG] at h
  | k + 1, .split dim cut lo hi, B, h, hl, hL, x, hx => by
    simp only [checkCTreeG, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    have hdim : dim < 7 + nx := hl ▸ hd
    rcases le_total (x ⟨dim, hdim⟩) (ofFx cut) with hxt | hxt
    · refine checkCTreeG_cover allowU N Rg Bs Lo k lo _ hlo (by rw [lowerBox_length, hl])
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
    · refine checkCTreeG_cover allowU N Rg Bs Lo k hi _ hhi (by rw [upperBox_length, hl])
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

/-- **One parameter point of a passing confinement leaf**: every DC solution in the search box
lies in the region. -/
theorem conf_point (Kt : Contract Md Cd) (Ks : ContractS Md C) {allowU : Bool}
    (hU : allowU = true → UnionOK Kt) {N : Netlist n r nx} {R : Ranges nx} {Bsr Rg : List Interval}
    (F : SFacts N R Bsr [Rg]) (B : NetCheck.Box) (t : XT CLeaf)
    (hmu : ∀ pol, 0 ≤ (B.getD (polBase pol) (0, 0)).1)
    (h : checkCLeafG C Cd allowU N (Rg.map ivFix) (Bsr.map ivFix) B t = true)
    (p : Params nx) (hp : (ibox (7 + nx) B).toBox.Mem p.toVec) (v : Fin n → ℝ)
    (hv : Net.InBox (boxF n Bsr) v) (hs : IsDCSolutionM Md N p v) :
    Net.InBox (boxF n Rg) v := by
  have hp' : NetSound.InBox B p := hp
  simp only [checkCLeafG, Bool.and_eq_true] at h
  obtain ⟨hpre, hdev, ht⟩ := h
  set es := prepG C N B (leafTheta N B)
  set Bs := Bsr.map ivFix
  have hBs : Bs.length = n := by simp [Bs, F.blen]
  have hexcl : ∀ (Z : List Iv) (j : ℕ) (hj : j < n), Z.length = n → exclOkG C N B es Z j = true →
      ∀ v, InR (loF n Z) (hiF n Z) v → residualM Md N p v ⟨j, hj⟩ ≠ 0 :=
    fun Z j hj hZ hx => exclStageG Ks N F.t0 hpre hp' hmu F.mos F.res hdev hZ hj hx
  have hvR := inR_of_inBoxF F hv
  obtain ⟨a, Y, hok, hY, hvY⟩ := checkXT_cover _ _ t Bs ht hBs v hvR
  cases a with
  | inside =>
    exact inBox_of_confInOk (F.wlen Rg (List.mem_singleton_self _))
      (F.wexact Rg (List.mem_singleton_self _)) hY hok hvY
  | ex a =>
    obtain ⟨k, hk, -⟩ := aleaf_sound (recs := []) (extLo := []) (extHi := []) (tts := []) Kt hU hBs hp hexcl
      (fun k hk => absurd hk (by simp)) a Y hY hok v hvY hvR hs
    exact absurd hk (by simp)

/-- The region facts of `confRgOk` on the statement's boxes. -/
theorem confRg_facts {Bsr Rg : List Interval} (hB : Bsr.length = n) (hR : Rg.length = n)
    (h : confRgOk Bsr Rg = true) :
    (∀ i, (boxF n Rg i).lo ≤ (boxF n Rg i).hi) ∧ ∃ i, boxF n Rg i ≠ boxF n Bsr i := by
  simp only [confRgOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at h
  obtain ⟨hw, q, hq, hne⟩ := h
  refine ⟨fun i => ?_, ?_⟩
  · rw [boxF_eq hR i]; exact hw _ (List.getElem_mem _)
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    have hkn : k < n := by simp [List.length_zip, hR, hB] at hk; omega
    refine ⟨⟨k, hkn⟩, ?_⟩
    rw [boxF_eq hR, boxF_eq hB]
    simpa [List.getElem_zip] using hne

/-- **Soundness of `checkConfG`** under a DC contract and a states contract at the same model:
`ConfinedM`. -/
theorem checkConfG_soundM (Kt : Contract Md Cd) (Ks : ContractS Md C) {allowU : Bool}
    (hU : allowU = true → UnionOK Kt) (N : Netlist n r nx) (R : Ranges nx) (Bsr Rg : List Interval)
    (t : CTree) (h : checkConfG C Cd allowU N R Bsr Rg t = true) :
    ConfinedM Md N R (boxF n Bsr) (boxF n Rg) := by
  simp only [checkConfG, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨-, -⟩, hs⟩, hrg⟩, ht⟩ := h
  have F := struct_facts hs
  obtain ⟨hwf, hne⟩ := confRg_facts F.blen (F.wlen Rg (List.mem_singleton_self _)) hrg
  refine ⟨exists_in_of_rangesOk F.ranges, F.bwf, hwf, F.sub _ (by simp [winF]), hne,
    fun p hp v hv hsol => ?_⟩
  obtain ⟨B', t', hc, -, hL, hm⟩ := checkCTreeG_cover allowU N _ _
    (fun j => ((rootBox R).getD j (0, 0)).1) _ t (rootBox R) ht
    (rootBox_length F.ranges) (fun _ => le_rfl) p.toVec (rootBox_mem F.ranges p hp)
  exact conf_point Kt Ks hU F B' t' (fun pol => (root_mu F pol).trans (hL _)) hc p hm v hv hsol

/-- **Soundness of the confinement text form** (`NCF`): a passing `checkCCertG C Cd` gives
`ConfinedM Md` for every model `Md` with a DC contract against `Cd` and a states contract
against `C`. -/
theorem checkCCertG_soundM (Kt : Contract Md Cd) (Ks : ContractS Md C) {allowU : Bool}
    (hU : allowU = true → UnionOK Kt) (N : Netlist n r nx) (R : Ranges nx) (Bsr Rg : List Interval)
    (s : String) (h : checkCCertG C Cd allowU N R Bsr Rg s = true) :
    ConfinedM Md N R (boxF n Bsr) (boxF n Rg) := by
  unfold checkCCertG at h
  split at h
  · exact checkConfG_soundM Kt Ks hU N R Bsr Rg _ h
  · exact absurd h (by simp)

/-- **The confinement check on the reference model** (union tags allowed): `Net.Confined`. -/
theorem checkCCert_sound (N : Netlist n r nx) (R : Ranges nx) (Bsr Rg : List Interval) (s : String)
    (h : checkCCert N R Bsr Rg s = true) : Confined N R (boxF n Bsr) (boxF n Rg) :=
  (confinedM_level1t N R _ _).1
    (checkCCertG_soundM level1tContract level1tContractS (fun _ => unionOK_level1t) N R Bsr Rg s h)

/-- **`AllStates` gives `Confined`** when every window lies in the region (a consistency check
between the two anchors). -/
theorem confined_of_allStates {N : Netlist n r nx} {R : Ranges nx} {B Rg : Fin n → Interval}
    {W : List (Fin n → Interval)} (h : AllStates N R B W) (hW : ∀ w ∈ W, BoxSub w Rg)
    (hwf : ∀ i, (Rg i).lo ≤ (Rg i).hi) (hsub : BoxSub Rg B) (hne : ∃ i, Rg i ≠ B i) :
    Confined N R B Rg := by
  obtain ⟨-, -, hex, hB, hall⟩ := h
  refine ⟨hex, hB, hwf, hsub, hne, fun p hp v hv hs => ?_⟩
  obtain ⟨w, hw, hvw⟩ := (hall p hp).1 v hv hs
  intro i
  obtain ⟨h1, h2⟩ := hvw i
  obtain ⟨s1, s2⟩ := hW w hw i
  exact ⟨le_trans (by exact_mod_cast s1) h1, le_trans h2 (by exact_mod_cast s2)⟩

end NetSound.States
