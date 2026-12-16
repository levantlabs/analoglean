import AnalogLean.Net.Dev.GainXNet

/-!
# The gain check with offsets is sound under a device contract (spec §16.9)

`NetCheck.Dev.checkGCertX Cd` over a netlist with vt0 and gain-factor offsets (no ranged
resistor, no diode) gives, at every parameter point of the ranges, a DC solution of
`IsDCSolutionX` meeting `MeetsSpecX`, locally unique, at which `MeetsGainX` holds
(`checkGCertX_soundM`, `checkGCertX_soundM_nonvacuous`). The leaf: the DC part is
`checkLeafX_sound`; the gain part encloses the X residual's derivative by the tube pass with each
device on its own inputs (`jacX_encl_parts`), the source derivative by `extRX_ok`
(`residualX_ext_hasDerivAt`: the source occurs in no offset expression, `gainOffOk`), and the
broken netlist the same way at the test voltage (`guardsX_breakAt`, `offUses_breakAt_last`).
-/

namespace NetSound

open NetCheck Net Matrix NetCheck.Dev

variable {n r nx : ℕ} {Md : DevModel} {Cd : DevCheck}

theorem tubeLtX_nil {N : Netlist n r nx} (hdi : N.diodes = []) : tubeLtX N = tubeLt N := by
  simp [tubeLtX, hdi]

theorem circuitFormsX_jac_nil {N : Netlist n r nx} (hrx : N.resx = []) (hdi : N.diodes = [])
    (B : NetCheck.Box) (L : LeafData) :
    (Dev.circuitFormsX Cd N B L).1.jac =
      Dev.jacOfX Cd N (tubeL0 n nx) (tubeLtX N) (Dev.gainInputsX N B L) L.regions := by
  simp [Dev.circuitFormsX, Dev.jacOfX, Dev.gainInputsX, branchStampsJ, branchesJ, dioStampsJ,
    dioBranchesJ, hrx, hdi]

/-- The region guards of a passing X leaf hold at every tube point, each device at its own
point. -/
theorem guardsX_of_leaf (Kt : Contract Md Cd) {N : Netlist n r nx} {B : NetCheck.Box}
    {L : LeafData} (hL : LeafOK N B L)
    (hg : ∀ x ∈ Dev.regionGuards Cd L.regions
      (Dev.devFormsX Cd (tubeAr (tubeL0 n nx) (tubeLtX N)) N
        (tubeInputs N B L (tubeLtX N))), 0 < x)
    {p : Params nx} (hp : InBox B p) {y : Fin n → ℝ} (hy : y ∈ tube (leafCert N B L).w) :
    GuardsX Kt N p L.regions (ctr N B L p + y) := by
  have hPt : 4 < (tubeInputs N B L (tubeLtX N)).P.length := by
    rw [tubeInputs_P_length hL]; omega
  exact guardsX_of_inputs Kt (tubeVal_val hL hp hy) (tubeInputs_ok hL hp hy (tubeLtX N)) hPt
    (fun M hM => hL.mosOk hM) hL.regions_length hg

/-- **Gain leaf soundness with offsets.** -/
theorem checkGainLeafX_sound (Kt : Contract Md Cd) {N : Netlist n r nx} {G : GainSpec n}
    {B : NetCheck.Box} {L : LeafData} {gd : GainData} (hL : LeafOK N B L)
    (hrx : N.resx = []) (hdi : N.diodes = [])
    (hguard : ∀ p : Params nx, InBox B p → ∀ y ∈ tube (leafCert N B L).w,
      GuardsX Kt N p L.regions (ctr N B L p + y))
    (hm : Dev.gainModelOk Cd N G = true) (ho : Dev.gainOffOk N G = true)
    (h : Dev.checkGainLeafX Cd N G B L gd = true) :
    GainLeafSemX Md N G (ibox (7 + nx) B).toBox (leafCert N B L) (GainCert.ofData gd) := by
  simp only [Dev.checkGainLeafX, Bool.and_eq_true] at h
  obtain ⟨⟨hst, hrows⟩, hmin⟩ := h
  obtain ⟨hwl, hwp, hspec⟩ := gainStructureOk_spec hst
  have hmin' := of_decide_eq_true hmin
  have hrow := gainRowsOk_spec hrows
  have hmos : ∀ M ∈ N.mosList, mosOk M = true := fun M hM => hL.mosOk hM
  have hLt : tubeL0 n nx ≤ tubeLtX N := by unfold tubeLtX tubeLt; omega
  have hPt : 4 < (tubeInputs N B L (tubeLtX N)).P.length := by
    rw [tubeInputs_P_length hL]; omega
  cases hk : G.kind with
  | transfer src o =>
    obtain ⟨hsrc, hlam0⟩ := gainSpecOk_transfer hk hspec
    have hlam : ExtFree Md N src :=
      extFree_of Kt hlam0 (by simpa only [Dev.gainModelOk, hk] using hm)
    have hoff : N.offUses src = false := by
      simpa only [Dev.gainOffOk, hk, Bool.not_eq_true'] using ho
    have hM : Dev.gainMX Cd N G B L =
        Dev.jacOfX Cd N (tubeL0 n nx) (tubeLtX N) (Dev.gainInputsX N B L) L.regions := by
      simp only [Dev.gainMX, hk, circuitFormsX_jac_nil hrx hdi]
    have hR : Dev.gainRX Cd N G B L = Dev.srcRX Cd N src B L := by simp only [Dev.gainRX, hk]
    rw [hM, hR] at hrow
    simp only [gainBound, gainSg, gainOut, hk] at hmin'
    obtain ⟨hBq, hself⟩ := gainRows_sound (tubeLtX N) gd _ _ hwl hrow
    refine ⟨gainW_pos gd hwp, by show (9 / 10 : ℝ) < 1; norm_num, _, rOf _, hBq, hself, ?_⟩
    simp only [hk]
    refine ⟨hsrc, ?_, fun p hp y hy => ?_⟩
    · have h := gainMin_sound hmin'
      simp only [ofFx] at h
      push_cast at h
      rw [gainSign_cast] at h
      simp only [GainCert.ofData, ofFx]
      linarith
    · have hp' : InBox B p := hp
      have hG := hguard p hp' y hy
      obtain ⟨σ', hσ', -, hJ, hP⟩ := jacX_encl_parts Kt (tubeVal_val hL hp' hy)
        (tubeInputs_ok hL hp' hy (tubeLtX N)) hLt hPt hmos L.regions
      refine ⟨_, _, residualX_hasFDerivAt_nil Kt _ hrx hdi p L.regions _ hG,
        residualX_ext_hasDerivAt Kt _ hrx hdi p L.regions ⟨src, hsrc⟩ hlam hoff _ hG,
        fun i k => bm_bound hσ' gd hJ i k, fun i => ?_⟩
      exact gainRg_sound hσ' gd hJ (extRX_ok Kt hP ⟨src, hsrc⟩) i
  | loop dev =>
    obtain ⟨g, hb⟩ := gainSpecOk_loop hk hspec
    have hM : Dev.gainMX Cd N G B L = Dev.brkJacX Cd N dev g.val B L := by
      simp only [Dev.gainMX, hk, hb]
    have hR : Dev.gainRX Cd N G B L = Dev.brkRX Cd N dev g.val B L := by
      simp only [Dev.gainRX, hk, hb]
    rw [hM, hR] at hrow
    simp only [gainBound, gainSg, gainOut, hk, hb] at hmin'
    obtain ⟨hBq, hself⟩ := gainRows_sound (tubeLtX N) gd _ _ hwl hrow
    refine ⟨gainW_pos gd hwp, by show (9 / 10 : ℝ) < 1; norm_num, _, rOf _, hBq, hself, ?_⟩
    simp only [hk]
    refine ⟨g, hb, ?_, fun p hp y hy => ?_⟩
    · have h := gainMin_sound hmin'
      simp only [ofFx] at h
      push_cast at h
      rw [gainSign_cast] at h
      simp only [GainCert.ofData, ofFx]
      linarith
    · have hp' : InBox B p := hp
      have hG := hguard p hp' y hy
      set x := (leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p + y
      have hσ := tubeVal_val hL hp' hy
      have hI := tubeInputs_ok hL hp' hy (tubeLtX N)
      have hI' := inputsOK_breakAt hI (tubeInputs_P_length hL (tubeLtX N))
        (tubeAr_ok hσ (tubeL0 n nx) (tubeLtX N)).zero dev g _ (hI.X g)
      have hPl' : 4 < (brkInputs (tubeL0 n nx) (Dev.gainInputsX N B L) g.val).P.length := by
        simp only [brkInputs, List.length_append, List.length_singleton]
        have := hPt
        simp only [tubeInputs] at this
        simp only [Dev.gainInputsX]
        omega
      obtain ⟨σ', hσ', -, hJ, hP⟩ := jacX_encl_parts Kt hσ hI' hLt hPl'
        (mosOk_breakAt dev hmos) L.regions
      have hG' := guardsX_breakAt Kt hb p L.regions x hG
      refine ⟨_, _, residualX_hasFDerivAt_nil Kt _ (breakAt_resx_nil hrx dev)
          (breakAt_diodes_nil hdi dev) _ L.regions _ hG',
        residualX_ext_hasDerivAt Kt _ (breakAt_resx_nil hrx dev) (breakAt_diodes_nil hdi dev)
          _ L.regions (Fin.last nx) (extFree_breakAt_last N dev) (offUses_breakAt_last N dev) _
          hG',
        fun i k => bm_bound hσ' gd hJ i k, fun i => ?_⟩
      exact gainRg_sound hσ' gd hJ (extRX_ok Kt hP (Fin.last nx)) i

/-- The leaf check with gain and offsets. -/
theorem checkGLeafX_sound (Kt : Contract Md Cd) {N : Netlist n r nx}
    {B : NetCheck.Box} {L : LeafData} {Sp : Spec n} {G : GainSpec n} {gd : GainData}
    (hrx : N.resx = []) (hdi : N.diodes = [])
    (hm : Dev.gainModelOk Cd N G = true) (ho : Dev.gainOffOk N G = true)
    (h : Dev.checkGLeafX Cd N B L Sp G gd = true) :
    LeafSemX Md N Sp (ibox (7 + nx) B).toBox (leafCert N B L) ∧
      GainLeafSemX Md N G (ibox (7 + nx) B).toBox (leafCert N B L) (GainCert.ofData gd) := by
  simp only [Dev.checkGLeafX, Bool.and_eq_true] at h
  obtain ⟨hdc, hg⟩ := h
  have hdio : ∀ d ∈ N.diodes, Dev.shockleyDio.valsOk d.vals = true := by simp [hdi]
  refine ⟨checkLeafX_sound Kt hdc hdio, ?_⟩
  have hdc' := hdc
  simp only [Dev.checkLeafX, Bool.and_eq_true] at hdc'
  obtain ⟨hst, hstg⟩ := hdc'
  have hL := LeafOK.of_structureOk hst
  simp only [Dev.leafStagesOkX, Bool.and_eq_true] at hstg
  obtain ⟨⟨⟨⟨hgd, -⟩, -⟩, -⟩, -⟩ := hstg
  simp only [Dev.guardsOkX, List.all_eq_true, decide_eq_true_eq, List.mem_append] at hgd
  exact checkGainLeafX_sound Kt hL hrx hdi
    (fun p hp y hy => guardsX_of_leaf Kt hL (fun x hx => hgd x (Or.inl hx)) hp hy) hm ho hg

theorem checkGTreeX_allLeaves (Cd : DevCheck) (N : Netlist n r nx) (Sp : Spec n)
    (G : GainSpec n) :
    ∀ (k : ℕ) (t : GTree) (B : NetCheck.Box), Dev.checkGTreeX Cd N Sp G k t B = true →
      B.length = 7 + nx →
      GTree.AllLeaves (fun IB d g => Dev.checkGLeafX Cd N (boxOf IB) d Sp G g = true) t
        (ibox (7 + nx) B)
  | _, .leaf d g, B, h, hl => by
    simp only [GTree.AllLeaves, boxOf_ibox hl]
    simpa [Dev.checkGTreeX] using h
  | 0, .split _ _ _ _, _, h, _ => by simp [Dev.checkGTreeX] at h
  | k + 1, .split dim cut lo hi, B, h, hl => by
    simp only [Dev.checkGTreeX, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    refine ⟨hl ▸ hd, ?_, ?_⟩
    · rw [← ibox_lowerBox B dim cut hd]
      exact checkGTreeX_allLeaves Cd N Sp G k lo _ hlo (by rw [lowerBox_length, hl])
    · rw [← ibox_upperBox B dim cut hd]
      exact checkGTreeX_allLeaves Cd N Sp G k hi _ hhi (by rw [upperBox_length, hl])

theorem checkCoverGainX_soundM (Kt : Contract Md Cd) (N : Netlist n r nx)
    (R : Ranges nx) (Sp : Spec n) (G : GainSpec n) (t : GTree)
    (h : Dev.checkCoverGainX Cd N R Sp G t = true) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionX Md Net.Dev.Shockley.model N p v ∧
      MeetsSpecX Md Net.Dev.Shockley.model N Sp p v ∧
      (∀ v', IsDCSolutionX Md Net.Dev.Shockley.model N p v' →
        (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGainX Md Net.Dev.Shockley.model N G p v := by
  simp only [Dev.checkCoverGainX, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hrx⟩, hdi⟩, -⟩, -⟩, -⟩, hm⟩, ho⟩, hR⟩, ht⟩ := h
  have hrx' : N.resx = [] := List.isEmpty_iff.mp hrx
  have hdi' : N.diodes = [] := List.isEmpty_iff.mp hdi
  refine dc_gain_of_checkX Md N R Sp G
    (fun IB d g => Dev.checkGLeafX Cd N (boxOf IB) d Sp G g)
    (fun IB d g hc => ?_) (ibox (7 + nx) (rootBox R)) (rootBox_mem hR) t
    (checkGTreeX_allLeaves Cd N Sp G _ t _ ht (rootBox_length hR))
  have := checkGLeafX_sound Kt hrx' hdi' hm ho hc
  rw [ibox_boxOf] at this
  exact ⟨_, _, this⟩

/-- **The gain certificate check with offsets is sound under the contract.** -/
theorem checkGCertX_soundM (Kt : Contract Md Cd) (N : Netlist n r nx)
    (R : Ranges nx) (Sp : Spec n) (G : GainSpec n) (s : String)
    (h : Dev.checkGCertX Cd N R Sp G s = true) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionX Md Net.Dev.Shockley.model N p v ∧
      MeetsSpecX Md Net.Dev.Shockley.model N Sp p v ∧
      (∀ v', IsDCSolutionX Md Net.Dev.Shockley.model N p v' →
        (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGainX Md Net.Dev.Shockley.model N G p v := by
  unfold Dev.checkGCertX at h
  split at h
  · exact checkCoverGainX_soundM Kt N R Sp G _ h
  · exact absurd h (by simp)

/-- `checkGCertX_soundM` with non-emptiness of the ranges in the conclusion. -/
theorem checkGCertX_soundM_nonvacuous (Kt : Contract Md Cd) (N : Netlist n r nx)
    (R : Ranges nx) (Sp : Spec n) (G : GainSpec n) (s : String)
    (h : Dev.checkGCertX Cd N R Sp G s = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionX Md Net.Dev.Shockley.model N p v ∧
      MeetsSpecX Md Net.Dev.Shockley.model N Sp p v ∧
      (∀ v', IsDCSolutionX Md Net.Dev.Shockley.model N p v' →
        (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGainX Md Net.Dev.Shockley.model N G p v := by
  refine ⟨?_, checkGCertX_soundM Kt N R Sp G s h⟩
  unfold Dev.checkGCertX at h
  split at h
  · simp only [Dev.checkCoverGainX, Bool.and_eq_true] at h
    exact exists_in_of_rangesOk h.1.2
  · exact absurd h (by simp)

end NetSound
