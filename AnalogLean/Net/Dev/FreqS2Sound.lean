import AnalogLean.Net.Dev.FreqS2Net
import AnalogLean.Net.Dev.FreqSound
import NetCheck.Dev.Freq

/-!
# The generic UGF check, stage S2, is sound under a device and a capacitance contract

`Sound/FreqS2.lean` over the record `Cd`, the device contract `Kt : Contract Md Cd` and the
capacitance contract `Kc : ContractC Kt Mc`: the slice arithmetic (`sliceA2_jok`, `sliceB_rok`,
`ugfOk_sound`, the slice list lemmas, `sliceOk2_spec`) is reused unchanged, fed by the broken
netlist's generic enclosures (`brkJac_enclM`, `extR_okM`); the capacitance box is the record's
(`capCR_okM`, `capAdmM_boxM`, `capAdmM_nonemptyM`).
-/

namespace NetSound

open NetCheck Net Matrix NetCheck.Dev

variable {n r nx : ℕ} {Md : DevModel} {Cd : DevCheck} (Kt : Contract Md Cd) {Mc : CapModel Md}
  (Kc : ContractC Kt Mc)

theorem checkUTree2_allLeavesD (Cd : DevCheck) (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n)
    (U : UgfSpec) :
    ∀ (k : ℕ) (t : UTree) (B : NetCheck.Box), Dev.checkUTree2 Cd N Sp G U k t B = true →
      B.length = 7 + nx →
      UTree.AllLeaves (fun IB d g ws => Dev.checkULeaf2 Cd N (boxOf IB) d Sp G U g ws = true) t
        (ibox (7 + nx) B)
  | _, .leaf d g ws, B, h, hl => by
    simp only [UTree.AllLeaves, boxOf_ibox hl]
    simpa [Dev.checkUTree2] using h
  | 0, .split _ _ _ _, _, h, _ => by simp [Dev.checkUTree2] at h
  | k + 1, .split dim cut lo hi, B, h, hl => by
    simp only [Dev.checkUTree2, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    refine ⟨hl ▸ hd, ?_, ?_⟩
    · rw [← ibox_lowerBox B dim cut hd]
      exact checkUTree2_allLeavesD Cd N Sp G U k lo _ hlo (by rw [lowerBox_length, hl])
    · rw [← ibox_upperBox B dim cut hd]
      exact checkUTree2_allLeavesD Cd N Sp G U k hi _ hhi (by rw [upperBox_length, hl])

/-- **S2 slice soundness.** A passing S2 slice `[wa, wb]` with the checker's `(Cc, Cr)` equal to
`(Ccr, Crr)` meets `FreqLeafSem2` with the box `Ccr ± Crr`. -/
theorem sliceOk2_soundM {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData}
    (hL : LeafOK N B L) {dev : String} {g : Fin n} (hb : N.brkGate dev = some g)
    {Cc Cr : List (List ℚ)} {Ccr Crr : Matrix (Fin n) (Fin n) ℝ}
    (hCc : ∀ i k : Fin n, (((Cc.getD i.val []).getD k.val 0 : ℚ) : ℝ) = Ccr i k)
    (hCr : ∀ i k : Fin n, (((Cr.getD i.val []).getD k.val 0 : ℚ) : ℝ) = Crr i k)
    {wa wb : ℕ} (hab : wa < wb)
    (h : sliceOk2 n (tubeLt N) g.val (-1) (Dev.brkJac Cd N dev g.val B L) (Dev.brkR Cd N dev g.val B L) Cc Cr
      wa wb = true) :
    FreqLeafSem2M Kt N dev (ibox (7 + nx) B).toBox (leafCert N B L)
      (sliceCert2 n (tubeLt N) (Dev.brkJac Cd N dev g.val B L) (Dev.brkR Cd N dev g.val B L) Cc Cr wa wb)
      Ccr Crr := by
  set Lt := tubeLt N
  set M := Dev.brkJac Cd N dev g.val B L
  set R := Dev.brkR Cd N dev g.val B L
  set gd := sliceData2 n Lt M R Cc Cr wa wb with hgd
  set A := sliceA2 n Lt M Cc Cr wa wb
  obtain ⟨hwl, hwp, hrows, hugf⟩ := sliceOk2_spec h
  have hrow := gainRowsOk_spec hrows
  obtain ⟨hBq, hself⟩ := gainRows_sound (n := n + n) (Lt + 1) gd A _ hwl hrow
  refine ⟨gainW_pos (n := n + n) gd hwp, by show (9 / 10 : ℝ) < 1; norm_num,
    bmOf (n + n) (Lt + 1) gd.C A, rOf (gainRg (n + n) (Lt + 1) gd A (sliceB Lt R)), hBq, hself,
    g, hb, ?_, ?_⟩
  · have hu0 : 0 ≤ gd.w.getD g.val 0 := (hwp g.val (by omega)).le
    have hu1 : 0 ≤ gd.w.getD (n + g.val) 0 := (hwp (n + g.val) (by omega)).le
    have := ugfOk_sound hu0 hu1 hugf
    simp only [sliceCert2, GainCert.ofData, reIx, imIx, Fin.val_castAdd, Fin.val_natAdd]
    exact this
  · intro p hp y hy ω hlo hhi Cm hCm
    obtain ⟨σ', hσ', -, hJ, hP⟩ := brkJac_enclM Kt hL hp hy dev g
    have hRk := extR_okM Kt hP (Fin.last nx) (extFree_breakAt_last N dev)
    set wc : ℚ := ((wa + wb : ℕ) : ℚ) / 2
    set wr : ℚ := ((wb - wa : ℕ) : ℚ) / 2
    have hlo' : (wa : ℝ) ≤ ω := by simpa [sliceCert2] using hlo
    have hhi' : ω ≤ (wb : ℝ) := by simpa [sliceCert2] using hhi
    have hwr : (0 : ℝ) < (wr : ℝ) := by
      simp only [wr]; push_cast
      have : (wa : ℝ) < wb := by exact_mod_cast hab
      rw [Nat.cast_sub hab.le]; linarith
    set ε : ℝ := (ω - (wc : ℝ)) / (wr : ℝ)
    have hε1 : |ε| ≤ 1 := by
      rw [abs_le, le_div_iff₀ hwr, div_le_iff₀ hwr]
      simp only [wc, wr]; push_cast; rw [Nat.cast_sub hab.le]
      constructor <;> linarith
    set σ'' := Function.update σ' Lt ε
    have hσ'' : Val σ'' := by
      intro i
      by_cases hi : i = Lt
      · subst hi; simp [σ'', hε1]
      · simp [σ'', hi, hσ' i]
    have hag : ∀ i < Lt, σ'' i = σ' i := fun i hi => by simp [σ'', hi.ne]
    have hσL : σ'' Lt = ε := Function.update_self Lt ε σ'
    have hJA := sliceA2_jok hJ hCc hCr hCm wa wb hab ω hag hσL (by rw [hσL]; exact hε1)
    have hRB := sliceB_rok hRk hag
    refine ⟨fun i k => ?_, fun i => ?_⟩
    · exact bm_bound (n := n + n) hσ'' gd hJA i k
    · exact gainRg_sound (n := n + n) hσ'' gd hJA hRB i

/-! ## The leaf, S2 -/

include Kt Kc in
/-- **S2 UGF leaf soundness**: the DC and gain contracts and S2 slice contracts with the box
`capCc ± capCr` of the leaf's tags. -/
theorem checkULeaf2_soundM {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {Sp : Spec n}
    {G : GainSpec n} {U : UgfSpec} {gd : GainData} {ws : List ℕ} {dev : String}
    (hk : G.kind = .loop dev) (hinv : G.inverting = false)
    (h : Dev.checkULeaf2 Cd N B L Sp G U gd ws = true) :
    LeafSemM Kt N Sp (ibox (7 + nx) B).toBox (leafCert N B L) ∧
      GainLeafSemM Kt N G (ibox (7 + nx) B).toBox (leafCert N B L) (GainCert.ofData gd) ∧
      ∃ (S : List (FreqCert n)) (ωe : ℝ),
        (∀ Fc ∈ S, FreqLeafSem2M Kt N dev (ibox (7 + nx) B).toBox (leafCert N B L) Fc
          (capCcD Cd N L.regions) (capCrD Cd N L.regions)) ∧
        SliceChain 0 (S.map fun Fc => (Fc.lo, Fc.hi)) ωe ∧
        2 * (3.1416 : ℝ) * (U.f : ℝ) ≤ ωe := by
  simp only [Dev.checkULeaf2, Dev.checkUgfLeaf2, Bool.and_eq_true] at h
  obtain ⟨hg, hsl, hpass⟩ := h
  obtain ⟨hdc, hgain⟩ := checkGLeaf_soundM Kt (by simp only [Dev.gainModelOk, hk]) hg
  have hst : structureOk N B L Sp = true := by
    simp only [Dev.checkGLeaf, Dev.checkLeaf, Bool.and_eq_true] at hg; exact hg.1.1
  have hL := LeafOK.of_structureOk hst
  have hspec : gainSpecOk N G = true := by
    simp only [Dev.checkGLeaf, Dev.checkGainLeaf, Bool.and_eq_true] at hg
    exact (gainStructureOk_spec hg.2.1.1).2.2
  obtain ⟨g, hb⟩ := gainSpecOk_loop hk hspec
  have hM : Dev.gainM Cd N G B L = Dev.brkJac Cd N dev g.val B L := by simp only [Dev.gainM, hk, hb]
  have hR : Dev.gainR Cd N G B L = Dev.brkR Cd N dev g.val B L := by simp only [Dev.gainR, hk, hb]
  have hO : gainOut N G = g.val := by simp only [gainOut, hk, hb]
  have hS : gainSg G = -1 := by simp [gainSg, hk, NetCheck.gainSign, hinv]
  rw [hM, hR, hO, hS] at hpass
  obtain ⟨w, ws', rfl, hrise, hend⟩ := slicesOk_spec hsl
  set Lt := tubeLt N
  have hCR := capCR_okM Kc N L.regions
  refine ⟨hdc, hgain, (slicePairs 0 (w :: ws')).map (fun pr =>
      sliceCert2 n Lt (Dev.brkJac Cd N dev g.val B L) (Dev.brkR Cd N dev g.val B L)
        (Dev.capCR Cd N L.regions).1 (Dev.capCR Cd N L.regions).2 pr.1 pr.2),
    _, ?_, ?_, hend⟩
  · intro Fc hFc
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hFc
    exact sliceOk2_soundM Kt hL hb (fun i k => (hCR i k).1) (fun i k => (hCR i k).2)
      (risingFrom_lt 0 _ hrise pr hpr) (slicesPass2_all 0 _ hpass pr hpr)
  · rw [List.map_map]
    have := slicePairs_chain 0 w ws' _ (le_refl _)
    simpa [Function.comp_def, sliceCert2] using this

/-! ## The tree, the cover and the final theorems, S2 -/

include Kt Kc in
/-- One leaf: the DC solution of `gain_of_leaf` also meets the S2 UGF spec. -/
theorem gain_ugf2_of_leafM (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n) (dev : String)
    (B : Box (7 + nx)) (L : LeafCert n nx) (Gc : GainCert n) (h : LeafSemM Kt N Sp B L)
    (hg : GainLeafSemM Kt N G B L Gc) (S : List (FreqCert n))
    (hS : ∀ Fc ∈ S, FreqLeafSem2M Kt N dev B L Fc (capCcD Cd N L.regs) (capCrD Cd N L.regs))
    (ωe f : ℝ) (hf : 0 < f) (hchain : SliceChain 0 (S.map fun Fc => (Fc.lo, Fc.hi)) ωe)
    (hend : 2 * (3.1416 : ℝ) * f ≤ ωe) (hX : ∀ e ∈ N.elems, XNonneg N e) (p : Params nx)
    (hp : B.Mem p.toVec) :
    ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v ∧
      (∀ v', IsDCSolutionM Md N p v' → (∀ i, |v' i - v i| ≤ ((Sp.rad i : ℚ) : ℝ)) → v' = v) ∧
      MeetsGainM Md N G p v ∧ MeetsUGF2M Md Mc N p v dev f := by
  obtain ⟨y, hy, hsol, hin, huniq⟩ := leaf_unique_in_tubeM Kt N Sp B L h p hp
  obtain ⟨-, -, -, -, hrad, Bm, ρ, -, -, hall⟩ := h
  have hty := (hall p hp).2 y hy
  refine ⟨L.centre N.T0 p + y, hsol, hty.2.1, fun v' hv' hnear => ?_,
    meetsGainM_of_leaf Kt N G B L Gc hg p hp y hy hty.1,
    meetsUGF2M_of_slices Kt Mc N dev B L (capCcD Cd N L.regs) (capCrD Cd N L.regs) S hS ωe f hf hchain hend p hp
      y hy hty.1 (fun C hC => capAdmM_boxM Kc N p L.regs _ hty.1 C hC)
      (capAdmM_nonemptyM Kc N p _ hX)⟩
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

theorem checkULeaf2_leafOKD {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {Sp : Spec n}
    {G : GainSpec n} {U : UgfSpec} {gd : GainData} {ws : List ℕ}
    (h : Dev.checkULeaf2 Cd N B L Sp G U gd ws = true) : LeafOK N B L := by
  simp only [Dev.checkULeaf2, Dev.checkGLeaf, Dev.checkLeaf, Bool.and_eq_true] at h
  exact LeafOK.of_structureOk h.1.1.1

include Kt Kc in
/-- **The S2 UGF checker is sound** (cover form). -/
theorem checkCoverUgf2_soundM (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (G : GainSpec n)
    (U : UgfSpec) (dev : String) (hk : G.kind = .loop dev)
    (t : UTree) (h : Dev.checkCoverUgf2 Cd N R Sp G U t = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v ∧
      (∀ v', IsDCSolutionM Md N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGainM Md N G p v ∧ MeetsUGF2M Md Mc N p v dev (U.f : ℝ) := by
  simp only [Dev.checkCoverUgf2, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, hmo⟩, hst⟩, hR⟩, ht⟩ := h
  obtain ⟨hinv, hf, hn, hcp⟩ := ugfStructureOk2_spec hst
  refine ⟨exists_in_of_rangesOk hR, fun p hp => ?_⟩
  obtain ⟨IB, d, g, ws, hc, hmem⟩ := UTree.cover _ t _
    (checkUTree2_allLeavesD Cd N Sp G U _ t _ ht (rootBox_length hR)) p.toVec (rootBox_mem hR p hp)
  have hX := xNonneg_of_leaf (checkULeaf2_leafOKD hc) hn hcp
  obtain ⟨hL, hG, S, ωe, hS, hch, hend⟩ := checkULeaf2_soundM Kt Kc hk hinv hc
  rw [ibox_boxOf] at hL hG hS
  exact gain_ugf2_of_leafM Kt Kc N Sp G dev IB.toBox _ _ hL hG S hS ωe _ hf hch hend hX p hmem

include Kt Kc in
/-- **The S2 UGF checker is sound** (certificate text `NC4`). -/
theorem checkUCert2_soundM (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (G : GainSpec n)
    (U : UgfSpec) (dev : String) (hk : G.kind = .loop dev)
    (s : String) (h : Dev.checkUCert2 Cd N R Sp G U s = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v ∧
      (∀ v', IsDCSolutionM Md N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGainM Md N G p v ∧ MeetsUGF2M Md Mc N p v dev (U.f : ℝ) := by
  unfold Dev.checkUCert2 at h
  split at h
  · exact checkCoverUgf2_soundM Kt Kc N R Sp G U dev hk _ h
  · exact absurd h (by simp)

end NetSound
