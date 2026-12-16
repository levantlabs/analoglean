import AnalogLean.Net.Dev.LeafX
import NetCheck.Dev.DiffX

/-!
# The DC check with difference windows is sound

`NetSound.checkCertXW_soundM`: for any MOS model `Md` with a contract `Kt : Contract Md Cd`, a
passing `NetCheck.Dev.checkCertXW Cd NetCheck.Dev.shockleyDio N R Sp W` gives, at every parameter
point of the ranges, a DC solution of `Net.IsDCSolutionX Md Net.Dev.Shockley.model` (vt0 offsets,
ranged resistors, Shockley diodes) that meets `Net.MeetsSpecX` and `Net.MeetsDiff N W` and is the
only one within `Sp.rad` of it. Each leaf's windows hold on its whole tube (`diffsOk_sound`), so
they hold at the leaf's solution (`leaf_soundXQ`).
-/

namespace NetSound

open NetCheck Net NetCheck.Dev

variable {n r nx : ℕ} {Md : DevModel} {Cd : DevCheck}

/-- `leaf_soundX` carrying a property of every tube point to the leaf's solution. -/
theorem leaf_soundXQ (Md : DevModel) (N : Netlist n r nx) (Sp : Spec n) (B : Box (7 + nx))
    (L : LeafCert n nx) (h : LeafSemX Md N Sp B L) (Q : (Fin n → ℝ) → Prop) (p : Params nx)
    (hp : B.Mem p.toVec) (hQ : ∀ y ∈ tube L.w, Q (L.centre N.T0 p + y)) :
    ∃ v, IsDCSolutionX Md Net.Dev.Shockley.model N p v ∧
      MeetsSpecX Md Net.Dev.Shockley.model N Sp p v ∧ Q v ∧
      ∀ v', IsDCSolutionX Md Net.Dev.Shockley.model N p v' →
        (∀ i, |v' i - v i| ≤ ((Sp.rad i : ℚ) : ℝ)) → v' = v := by
  obtain ⟨hw, hq, hη, -, hrad, Bm, ρ, hBq, hself, hall⟩ := h
  obtain ⟨hres, htube⟩ := hall p hp
  have hJ : ∀ y ∈ tube L.w, HasFDerivAt
      (fun y => residualX Md Net.Dev.Shockley.model N p (L.centre N.T0 p + y))
      (fderiv ℝ (residualX Md Net.Dev.Shockley.model N p) (L.centre N.T0 p + y)) y := by
    intro y hy
    have h1 := (htube y hy).1.hasFDerivAt
    have h2 := h1.comp y ((hasFDerivAt_id y).const_add (L.centre N.T0 p))
    simpa using h2
  obtain ⟨y, hy, hG, hin, huniq⟩ := leaf_core
    (fun y => residualX Md Net.Dev.Shockley.model N p (L.centre N.T0 p + y)) L.C Bm L.w ρ
    hw L.q L.η hq hη _ hJ (fun y hy => (htube y hy).2.2) (by simpa using hres) hBq hself
  refine ⟨L.centre N.T0 p + y, (isDCSolutionX_iff _ _ _ _ _).mpr hG, (htube y hy).2.1, hQ y hy,
    fun v' hv' hnear => ?_⟩
  have hy' : v' - L.centre N.T0 p ∈ tube L.w := by
    refine mem_tube_of_near L.w y (v' - L.centre N.T0 p) L.η hin fun i => ?_
    have := hnear i
    simp only [Pi.add_apply] at this
    simp only [Pi.sub_apply]
    calc |v' i - L.centre N.T0 p i - y i| = |v' i - (L.centre N.T0 p i + y i)| := by ring_nf
      _ ≤ ((Sp.rad i : ℚ) : ℝ) := this
      _ ≤ L.η * L.w i := hrad i
  have := huniq _ hy' (by simpa using (isDCSolutionX_iff _ _ _ _ _).mp hv')
  rw [← this]; simp

/-- A passing `diffsOk` bounds every window on the leaf's whole tube. -/
theorem diffsOk_sound {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData}
    {W : List (DiffWin n r)} (hL : LeafOK N B L) (h : diffsOk N B L W = true) {p : Params nx}
    (hp : InBox B p) {y : Fin n → ℝ} (hy : y ∈ tube (leafCert N B L).w) :
    ∀ w ∈ W, ((w.lo : ℚ) : ℝ) ≤ volt N p (ctr N B L p + y) w.a - volt N p (ctr N B L p + y) w.b ∧
      volt N p (ctr N B L p + y) w.a - volt N p (ctr N B L p + y) w.b ≤ ((w.hi : ℚ) : ℝ) := by
  intro w hw
  have hw' := List.all_eq_true.mp h w hw
  have hσ := tubeVal_val hL hp hy
  have hI := tubeInputs_ok hL hp hy (tubeLtX N)
  have hok := tubeAr_ok hσ (tubeL0 n nx) (tubeLtX N)
  have hd := hok.sub (nodeForm_ok hok hI w.a) (nodeForm_ok hok hI w.b)
  exact windowAt_sound (I := ⟨w.lo, w.hi⟩) hσ hd.1 hw'

theorem isFree_spec {a : Node n r} (h : a.isFree = true) : ∃ i, a = .free i := by
  cases a with
  | free i => exact ⟨i, rfl⟩
  | _ => simp [Node.isFree] at h

theorem proper_of_diffWinOk {w : DiffWin n r} (h : diffWinOk w = true) : w.Proper := by
  simp only [diffWinOk, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true] at h
  exact ⟨h.1.1, h.1.2.imp isFree_spec isFree_spec⟩

theorem checkTreeXW_allLeaves (Cd : DevCheck) (N : Netlist n r nx) (Sp : Spec n)
    (W : List (DiffWin n r)) :
    ∀ (k : ℕ) (t : Tree) (B : NetCheck.Box), Dev.checkTreeXW Cd N Sp W k t B = true →
      B.length = 7 + nx →
      Tree.AllLeaves (fun IB d => Dev.checkLeafXW Cd N (boxOf IB) d Sp W = true) t
        (ibox (7 + nx) B)
  | _, .leaf d, B, h, hl => by
    simp only [Tree.AllLeaves, boxOf_ibox hl]
    simpa [Dev.checkTreeXW] using h
  | 0, .split _ _ _ _, _, h, _ => by simp [Dev.checkTreeXW] at h
  | k + 1, .split dim cut lo hi, B, h, hl => by
    simp only [Dev.checkTreeXW, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    refine ⟨hl ▸ hd, ?_, ?_⟩
    · rw [← ibox_lowerBox B dim cut hd]
      exact checkTreeXW_allLeaves Cd N Sp W k lo _ hlo (by rw [lowerBox_length, hl])
    · rw [← ibox_upperBox B dim cut hd]
      exact checkTreeXW_allLeaves Cd N Sp W k hi _ hhi (by rw [upperBox_length, hl])

/-- **The cover check with difference windows is sound.** -/
theorem checkCoverXW_soundM (Kt : Contract Md Cd) (N : Netlist n r nx) (R : Ranges nx)
    (Sp : Spec n) (W : List (DiffWin n r)) (t : Tree)
    (h : Dev.checkCoverXW Cd Dev.shockleyDio N R Sp W t = true) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionX Md Net.Dev.Shockley.model N p v ∧
      MeetsSpecX Md Net.Dev.Shockley.model N Sp p v ∧ MeetsDiff N W p v ∧
      ∀ v', IsDCSolutionX Md Net.Dev.Shockley.model N p v' →
        (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v := by
  simp only [Dev.checkCoverXW, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
    at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hne, hwin⟩, -⟩, -⟩, -⟩, hdio⟩, -⟩, hR⟩, ht⟩ := h
  have hdio' : ∀ d ∈ N.diodes, Dev.shockleyDio.valsOk d.vals = true := List.all_eq_true.mp hdio
  have hprop : ∀ w ∈ W, w.Proper := fun w hw =>
    proper_of_diffWinOk (List.all_eq_true.mp hwin w hw)
  intro p hp
  obtain ⟨IB, d, hL, hmem⟩ := Tree.cover _ t (ibox (7 + nx) (rootBox R))
    (checkTreeXW_allLeaves Cd N Sp W _ t _ ht (rootBox_length hR)) p.toVec (rootBox_mem hR p hp)
  simp only [Dev.checkLeafXW, Bool.and_eq_true] at hL
  obtain ⟨hX, hD⟩ := hL
  have hLo : LeafOK N (boxOf IB) d := by
    simp only [Dev.checkLeafX, Bool.and_eq_true] at hX
    exact LeafOK.of_structureOk hX.1
  have hp' : InBox (boxOf IB) p := by
    have : (ibox (7 + nx) (boxOf IB)).toBox.Mem p.toVec := by rw [ibox_boxOf]; exact hmem
    exact this
  have hS := checkLeafX_sound (Md := Md) Kt hX hdio'
  rw [ibox_boxOf] at hS
  exact leaf_soundXQ Md N Sp _ _ hS (MeetsDiff N W p) p hmem fun y hy =>
    ⟨hne, fun w hw => ⟨hprop w hw, diffsOk_sound hLo hD hp' hy w hw⟩⟩

/-- **The certificate check with difference windows is sound.** -/
theorem checkCertXW_soundM (Kt : Contract Md Cd) (N : Netlist n r nx) (R : Ranges nx)
    (Sp : Spec n) (W : List (DiffWin n r)) (s : String)
    (h : Dev.checkCertXW Cd Dev.shockleyDio N R Sp W s = true) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionX Md Net.Dev.Shockley.model N p v ∧
      MeetsSpecX Md Net.Dev.Shockley.model N Sp p v ∧ MeetsDiff N W p v ∧
      ∀ v', IsDCSolutionX Md Net.Dev.Shockley.model N p v' →
        (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v := by
  unfold Dev.checkCertXW at h
  split at h
  · exact checkCoverXW_soundM Kt N R Sp W _ h
  · exact absurd h (by simp)

theorem checkCertXW_nonempty {N : Netlist n r nx} {R : Ranges nx} {Sp : Spec n}
    {W : List (DiffWin n r)} {s : String}
    (h : Dev.checkCertXW Cd Dev.shockleyDio N R Sp W s = true) : ∃ p : Params nx, p.In R := by
  unfold Dev.checkCertXW at h
  split at h
  · simp only [Dev.checkCoverXW, Bool.and_eq_true] at h
    exact exists_in_of_rangesOk h.1.2
  · exact absurd h (by simp)

/-- `checkCertXW_soundM` with non-emptiness of the ranges in the conclusion. -/
theorem checkCertXW_soundM_nonvacuous (Kt : Contract Md Cd) (N : Netlist n r nx)
    (R : Ranges nx) (Sp : Spec n) (W : List (DiffWin n r)) (s : String)
    (h : Dev.checkCertXW Cd Dev.shockleyDio N R Sp W s = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionX Md Net.Dev.Shockley.model N p v ∧
      MeetsSpecX Md Net.Dev.Shockley.model N Sp p v ∧ MeetsDiff N W p v ∧
      ∀ v', IsDCSolutionX Md Net.Dev.Shockley.model N p v' →
        (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v :=
  ⟨checkCertXW_nonempty h, checkCertXW_soundM Kt N R Sp W s h⟩

end NetSound
