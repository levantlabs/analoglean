import AnalogLean.Net.Dev.FreqNet
import AnalogLean.Net.Dev.GainSound
import AnalogLean.Net.Sound.Freq
import NetCheck.Dev.Freq

/-!
# The generic UGF check (S1) is sound under a device contract

`Sound/Freq.lean` over the record `Cd` and a contract `Kt : Contract Md Cd`: the slice stage is
the original model-free slice arithmetic (`sliceA_jok`, `sliceB_rok`, `ugfOk_sound`, the slice
list lemmas) fed by the broken netlist's generic enclosures (`brkJac_enclM`, `extR_okM`).
-/

namespace NetSound

open NetCheck Net Matrix NetCheck.Dev

variable {n r nx : ℕ} {Md : DevModel} {Cd : DevCheck}

section

variable (Kt : Contract Md Cd)

theorem sliceOk_soundM {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData}
    (hL : LeafOK N B L) {dev : String} {g : Fin n} (hb : N.brkGate dev = some g)
    {C : List (List ℚ)} (hC : CapOK N C) {wa wb : ℕ} (hab : wa < wb)
    (h : sliceOk n (tubeLt N) g.val (-1) (Dev.brkJac Cd N dev g.val B L)
      (Dev.brkR Cd N dev g.val B L) C wa wb = true) :
    FreqLeafSemM Kt N dev (ibox (7 + nx) B).toBox (leafCert N B L)
      (sliceCert n (tubeLt N) (Dev.brkJac Cd N dev g.val B L) (Dev.brkR Cd N dev g.val B L) C
        wa wb) := by
  set Lt := tubeLt N
  set M := Dev.brkJac Cd N dev g.val B L
  set R := Dev.brkR Cd N dev g.val B L
  set gd := sliceData n Lt M R C wa wb with hgd
  set A := sliceA n Lt M C wa wb
  obtain ⟨hwl, hwp, hrows, hugf⟩ := sliceOk_spec h
  have hrow := gainRowsOk_spec hrows
  obtain ⟨hBq, hself⟩ := gainRows_sound (n := n + n) (Lt + 1) gd A _ hwl hrow
  refine ⟨gainW_pos (n := n + n) gd hwp, by show (9 / 10 : ℝ) < 1; norm_num,
    bmOf (n + n) (Lt + 1) gd.C A, rOf (gainRg (n + n) (Lt + 1) gd A (sliceB Lt R)), hBq, hself,
    g, hb, ?_, ?_⟩
  · have hu0 : 0 ≤ gd.w.getD g.val 0 := (hwp g.val (by omega)).le
    have hu1 : 0 ≤ gd.w.getD (n + g.val) 0 := (hwp (n + g.val) (by omega)).le
    have := ugfOk_sound hu0 hu1 hugf
    simp only [sliceCert, GainCert.ofData, reIx, imIx, Fin.val_castAdd, Fin.val_natAdd]
    exact this
  · intro p hp y hy ω hlo hhi
    obtain ⟨σ', hσ', -, hJ, hP⟩ := brkJac_enclM Kt hL hp hy dev g
    have hRk := extR_okM Kt hP (Fin.last nx) (extFree_breakAt_last N dev)
    set wc : ℚ := ((wa + wb : ℕ) : ℚ) / 2
    set wr : ℚ := ((wb - wa : ℕ) : ℚ) / 2
    have hlo' : (wa : ℝ) ≤ ω := by simpa [sliceCert] using hlo
    have hhi' : ω ≤ (wb : ℝ) := by simpa [sliceCert] using hhi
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
    have hJA := sliceA_jok hJ hC wa wb hab ω hag hσL (by rw [hσL]; exact hε1)
    have hRB := sliceB_rok hRk hag
    refine ⟨fun i k => ?_, fun i => ?_⟩
    · exact bm_bound (n := n + n) hσ'' gd hJA i k
    · exact gainRg_sound (n := n + n) hσ'' gd hJA hRB i

theorem checkULeaf_soundM {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {Sp : Spec n}
    {G : GainSpec n} {U : UgfSpec} {gd : GainData} {ws : List ℕ} {dev : String}
    (hk : G.kind = .loop dev) (hinv : G.inverting = false) (hC : CapOK N (capC N))
    (h : Dev.checkULeaf Cd N B L Sp G U gd ws = true) :
    LeafSemM Kt N Sp (ibox (7 + nx) B).toBox (leafCert N B L) ∧
      GainLeafSemM Kt N G (ibox (7 + nx) B).toBox (leafCert N B L) (GainCert.ofData gd) ∧
      ∃ (S : List (FreqCert n)) (ωe : ℝ),
        (∀ Fc ∈ S, FreqLeafSemM Kt N dev (ibox (7 + nx) B).toBox (leafCert N B L) Fc) ∧
        SliceChain 0 (S.map fun Fc => (Fc.lo, Fc.hi)) ωe ∧
        2 * (3.1416 : ℝ) * (U.f : ℝ) ≤ ωe := by
  simp only [Dev.checkULeaf, Dev.checkUgfLeaf, Bool.and_eq_true] at h
  obtain ⟨hg, hsl, hpass⟩ := h
  obtain ⟨hdc, hgain⟩ := checkGLeaf_soundM Kt (by simp only [Dev.gainModelOk, hk]) hg
  have hst : structureOk N B L Sp = true := by
    simp only [Dev.checkGLeaf, Dev.checkLeaf, Bool.and_eq_true] at hg; exact hg.1.1
  have hL := LeafOK.of_structureOk hst
  have hspec : gainSpecOk N G = true := by
    simp only [Dev.checkGLeaf, Dev.checkGainLeaf, Bool.and_eq_true] at hg
    exact (gainStructureOk_spec hg.2.1.1).2.2
  obtain ⟨g, hb⟩ := gainSpecOk_loop hk hspec
  have hM : Dev.gainM Cd N G B L = Dev.brkJac Cd N dev g.val B L := by
    simp only [Dev.gainM, hk, hb]
  have hR : Dev.gainR Cd N G B L = Dev.brkR Cd N dev g.val B L := by
    simp only [Dev.gainR, hk, hb]
  have hO : gainOut N G = g.val := by simp only [gainOut, hk, hb]
  have hS : gainSg G = -1 := by simp [gainSg, hk, NetCheck.gainSign, hinv]
  rw [hM, hR, hO, hS] at hpass
  obtain ⟨w, ws', rfl, hrise, hend⟩ := slicesOk_spec hsl
  set Lt := tubeLt N
  refine ⟨hdc, hgain, (slicePairs 0 (w :: ws')).map (fun pr =>
      sliceCert n Lt (Dev.brkJac Cd N dev g.val B L) (Dev.brkR Cd N dev g.val B L) (capC N)
        pr.1 pr.2), _, ?_, ?_, hend⟩
  · intro Fc hFc
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hFc
    exact sliceOk_soundM Kt hL hb hC (risingFrom_lt 0 _ hrise pr hpr)
      (slicesPass_all 0 _ hpass pr hpr)
  · rw [List.map_map]
    have := slicePairs_chain 0 w ws' _ (le_refl _)
    simpa [Function.comp_def, sliceCert] using this

end

theorem checkUTree_allLeavesD (Cd : DevCheck) (N : Netlist n r nx) (Sp : Spec n)
    (G : GainSpec n) (U : UgfSpec) :
    ∀ (k : ℕ) (t : UTree) (B : NetCheck.Box), Dev.checkUTree Cd N Sp G U k t B = true →
      B.length = 7 + nx →
      UTree.AllLeaves (fun IB d g ws => Dev.checkULeaf Cd N (boxOf IB) d Sp G U g ws = true) t
        (ibox (7 + nx) B)
  | _, .leaf d g ws, B, h, hl => by
    simp only [UTree.AllLeaves, boxOf_ibox hl]
    simpa [Dev.checkUTree] using h
  | 0, .split _ _ _ _, _, h, _ => by simp [Dev.checkUTree] at h
  | k + 1, .split dim cut lo hi, B, h, hl => by
    simp only [Dev.checkUTree, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    refine ⟨hl ▸ hd, ?_, ?_⟩
    · rw [← ibox_lowerBox B dim cut hd]
      exact checkUTree_allLeavesD Cd N Sp G U k lo _ hlo (by rw [lowerBox_length, hl])
    · rw [← ibox_upperBox B dim cut hd]
      exact checkUTree_allLeavesD Cd N Sp G U k hi _ hhi (by rw [upperBox_length, hl])

theorem checkCoverUgf_soundM (Kt : Contract Md Cd) (N : Netlist n r nx)
    (R : Ranges nx) (Sp : Spec n) (G : GainSpec n) (U : UgfSpec) (dev : String)
    (hk : G.kind = .loop dev) (t : UTree) (h : Dev.checkCoverUgf Cd N R Sp G U t = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v ∧
      (∀ v', IsDCSolutionM Md N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGainM Md N G p v ∧ MeetsUGFM Md N p v dev (U.f : ℝ) := by
  simp only [Dev.checkCoverUgf, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hst⟩, hR⟩, ht⟩ := h
  obtain ⟨hinv, hf⟩ := ugfStructureOk_spec hst
  refine ⟨exists_in_of_rangesOk hR, fun p hp => ?_⟩
  obtain ⟨IB, d, g, ws, hc, hmem⟩ := UTree.cover _ t _
    (checkUTree_allLeavesD Cd N Sp G U _ t _ ht (rootBox_length hR)) p.toVec
    (rootBox_mem hR p hp)
  obtain ⟨hL, hG, S, ωe, hS, hch, hend⟩ := checkULeaf_soundM Kt hk hinv (capC_ok N) hc
  rw [ibox_boxOf] at hL hG hS
  exact gain_ugf_of_leafM Kt N Sp G dev IB.toBox _ _ hL hG S hS ωe _ hf hch hend p hmem

/-- **The generic UGF check (S1) is sound under the contract.** -/
theorem checkUCert_soundM (Kt : Contract Md Cd) (N : Netlist n r nx)
    (R : Ranges nx) (Sp : Spec n) (G : GainSpec n) (U : UgfSpec) (dev : String)
    (hk : G.kind = .loop dev) (s : String) (h : Dev.checkUCert Cd N R Sp G U s = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v ∧
      (∀ v', IsDCSolutionM Md N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGainM Md N G p v ∧ MeetsUGFM Md N p v dev (U.f : ℝ) := by
  unfold Dev.checkUCert at h
  split at h
  · exact checkCoverUgf_soundM Kt N R Sp G U dev hk _ h
  · exact absurd h (by simp)

end NetSound
