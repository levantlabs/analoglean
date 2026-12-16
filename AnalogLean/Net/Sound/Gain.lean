import AnalogLean.Net.Sound.Leaf
import AnalogLean.Net.Sound.GainRHS

/-!
# Soundness of the gain checker (spec §9): the final theorems

* `checkGainLeaf_sound`: a leaf whose DC structure stage passed (`LeafOK`) and whose gain stage
  passes (`checkGainLeaf`) meets the gain contract `Net.GainLeafSem` for the leaf's DC
  certificate and the real gain certificate of its gain data.
* `checkGLeaf_sound`: the DC contract and the gain contract of one leaf from `checkGLeaf`.
* `checkCoverGain_sound`, `checkGCert_sound`: the final theorems. If the gain cover check passes
  (on a tree, or on the certificate text of spec §8.4), every parameter point in the ranges
  has a DC solution meeting the specs, isolated within `Sp.rad`, that meets the gain spec.
-/

namespace NetSound

open NetCheck Net Matrix

variable {n r nx : ℕ}

/-! ## The structure checks of the gain stage -/

theorem gainStructureOk_spec {N : Netlist n r nx} {G : GainSpec n} {B : NetCheck.Box}
    {gd : GainData} (h : gainStructureOk N G B gd = true) :
    gd.w.length = n ∧ (∀ i < n, 0 < gd.w.getD i 0) ∧ gainSpecOk N G = true := by
  simp only [gainStructureOk, gainShapeOk, gainWPosOk, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, ⟨⟨-, -⟩, -⟩, hw⟩, hpos⟩, hspec⟩ := h
  refine ⟨hw, fun i hi => ?_, hspec⟩
  have hi' : i < gd.w.length := hw ▸ hi
  rw [List.getD_eq_getElem _ _ hi']
  exact hpos _ (List.getElem_mem hi')

/-- `gainSpecOk` of a transfer spec: the source is an external parameter, not a ranged `λ0`. -/
theorem gainSpecOk_transfer {N : Netlist n r nx} {G : GainSpec n} {src : ℕ} {o : Fin n}
    (hk : G.kind = .transfer src o) (h : gainSpecOk N G = true) :
    src < nx ∧ lamExt N src = false := by
  simp only [gainSpecOk, hk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1, h.1.2⟩

/-- `gainSpecOk` of a loop spec: the device's gate is a free node (`brkGate`). -/
theorem gainSpecOk_loop {N : Netlist n r nx} {G : GainSpec n} {dev : String}
    (hk : G.kind = .loop dev) (h : gainSpecOk N G = true) : ∃ g, N.brkGate dev = some g := by
  simp only [gainSpecOk, hk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Option.isSome_iff_exists.mp h.1

theorem gainRowsOk_spec {n : ℕ} {Bg2 : List (List ℤ)} {Rg w : List ℤ}
    (h : gainRowsOk n Bg2 Rg w = true) :
    ∀ i < n, contractionAt Bg2 w i = true ∧
      bw3 (Bg2.getD i []) w + Rg.getD i 0 ≤ w.getD i 0 * (NetCheck.D * NetCheck.D) := by
  simp only [gainRowsOk, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  intro i hi
  obtain ⟨h1, h2⟩ := h i hi
  exact ⟨h1, of_decide_eq_true h2⟩

/-! ## The leaf -/

/-- **Gain leaf soundness**: the DC structure facts and a passing gain stage give the gain
contract for the leaf's DC certificate and the real gain certificate of the data. -/
theorem checkGainLeaf_sound {N : Netlist n r nx} {G : GainSpec n} {B : NetCheck.Box}
    {L : LeafData} {gd : GainData} (hL : LeafOK N B L) (h : checkGainLeaf N G B L gd = true) :
    GainLeafSem N G (ibox (7 + nx) B).toBox (leafCert N B L) (GainCert.ofData gd) := by
  simp only [checkGainLeaf, Bool.and_eq_true] at h
  obtain ⟨⟨hst, hrows⟩, hmin⟩ := h
  obtain ⟨hwl, hwp, hspec⟩ := gainStructureOk_spec hst
  have hmin' := of_decide_eq_true hmin
  have hrow := gainRowsOk_spec hrows
  cases hk : G.kind with
  | transfer src o =>
    obtain ⟨hsrc, hlam⟩ := gainSpecOk_transfer hk hspec
    have hM : gainM N G B L = (circuitForms N B L).jac := by simp only [gainM, hk]
    have hR : gainR N G B L = srcR N src B L := by simp only [gainR, hk]
    rw [hM, hR] at hrow
    simp only [gainBound, gainSg, gainOut, hk] at hmin'
    refine gainLeafSem_transfer hL G hk hsrc gd _ hwl hwp hrow hmin' fun p hp y hy i => ?_
    obtain ⟨σ', hσ', -, hJ, hP⟩ := jacParts_encl hL hp hy
    exact gainRg_sound hσ' gd hJ (extR_ok hP ⟨src, hsrc⟩ hlam) i
  | loop dev =>
    obtain ⟨g, hb⟩ := gainSpecOk_loop hk hspec
    have hM : gainM N G B L = brkJac N dev g.val B L := by simp only [gainM, hk, hb]
    have hR : gainR N G B L = brkR N dev g.val B L := by simp only [gainR, hk, hb]
    rw [hM, hR] at hrow
    simp only [gainBound, gainSg, gainOut, hk, hb] at hmin'
    refine gainLeafSem_loop hL G hk hb gd _ hwl hwp hrow hmin' fun p hp y hy i => ?_
    obtain ⟨σ', hσ', -, hJ, hP⟩ := brkJac_encl hL hp hy dev g
    exact gainRg_sound hσ' gd hJ (extR_ok hP (Fin.last nx) (lamExt_breakAt_last N dev)) i

/-- **Leaf soundness with gain**: a passing `checkGLeaf` gives the DC contract and the gain
contract of the leaf for the same DC certificate. -/
theorem checkGLeaf_sound {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {Sp : Spec n}
    {G : GainSpec n} {gd : GainData} (h : checkGLeaf N B L Sp G gd = true) :
    LeafSem N Sp (ibox (7 + nx) B).toBox (leafCert N B L) ∧
      GainLeafSem N G (ibox (7 + nx) B).toBox (leafCert N B L) (GainCert.ofData gd) := by
  simp only [checkGLeaf, Bool.and_eq_true] at h
  obtain ⟨hdc, hg⟩ := h
  have hst : structureOk N B L Sp = true := by
    simp only [checkLeaf, Bool.and_eq_true] at hdc; exact hdc.1
  exact ⟨checkLeaf_sound hdc, checkGainLeaf_sound (LeafOK.of_structureOk hst) hg⟩

/-! ## The tree and the final theorems -/

/-- Every leaf reached by a passing `checkGTree` passes `checkGLeaf` on its box. -/
theorem checkGTree_allLeaves (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n) :
    ∀ (k : ℕ) (t : GTree) (B : NetCheck.Box), checkGTree N Sp G k t B = true →
      B.length = 7 + nx →
      GTree.AllLeaves (fun IB d g => checkGLeaf N (boxOf IB) d Sp G g = true) t
        (ibox (7 + nx) B)
  | _, .leaf d g, B, h, hl => by
    simp only [GTree.AllLeaves, boxOf_ibox hl]
    simpa [checkGTree] using h
  | 0, .split _ _ _ _, _, h, _ => by simp [checkGTree] at h
  | k + 1, .split dim cut lo hi, B, h, hl => by
    simp only [checkGTree, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    refine ⟨hl ▸ hd, ?_, ?_⟩
    · rw [← ibox_lowerBox B dim cut hd]
      exact checkGTree_allLeaves N Sp G k lo _ hlo (by rw [lowerBox_length, hl])
    · rw [← ibox_upperBox B dim cut hd]
      exact checkGTree_allLeaves N Sp G k hi _ hhi (by rw [upperBox_length, hl])

/-- **The gain checker is sound**: if the gain cover check passes, then for every parameter
point in the ranges there is a DC solution of the netlist that meets the specs (windows,
overdrive and headroom), is the only DC solution within `Sp.rad i` of it at every node, and
meets the gain spec `G` (`Net.MeetsGain`: the transfer gain or loop gain exists, with an
invertible (broken) Jacobian, and its signed value is `≥ G.min`). -/
theorem checkCoverGain_sound (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (t : GTree) (h : checkCoverGain N R Sp G t = true) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGain N G p v := by
  simp only [checkCoverGain, Bool.and_eq_true] at h
  obtain ⟨⟨-, hR⟩, ht⟩ := h
  refine dc_gain_of_check N R Sp G (fun IB d g => checkGLeaf N (boxOf IB) d Sp G g)
    (fun IB d g hc => ?_) (ibox (7 + nx) (rootBox R)) (rootBox_mem hR) t
    (checkGTree_allLeaves N Sp G _ t _ ht (rootBox_length hR))
  have := checkGLeaf_sound hc
  rw [ibox_boxOf] at this
  exact ⟨_, _, this⟩

/-- The final theorem from a gain certificate text (spec §8.4): `checkGCert` parses the text
and checks the tree; a text that does not parse fails, so the parser needs no soundness. -/
theorem checkGCert_sound (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (G : GainSpec n)
    (s : String) (h : checkGCert N R Sp G s = true) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGain N G p v := by
  unfold checkGCert at h
  split at h
  · exact checkCoverGain_sound N R Sp G _ h
  · exact absurd h (by simp)

end NetSound
