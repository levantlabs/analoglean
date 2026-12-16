import AnalogLean.Net.Dev.StatesV3Leaf
import AnalogLean.Net.Dev.Level1TUnion
import NetCheck.Dev.States3Shard

/-!
# Soundness of the sharded v3 states check (spec §14.15.8)

`checkSShards3G_soundM`: a passing `NetCheck.Dev.checkSShards3G C Cd allowU` gives
`Net.AllStatesM Md` (under the same contracts as `checkSCert3G_soundM`); reference instance
`checkSShards3_sound` gives `Net.AllStates`. The skeleton covers the root parameter box with the
shard boxes (`skelBoxes_cover`); each shard's parameter tree covers its box
(`checkSTree3G_cover`); a parameter leaf gives the per-point claim (`leaf3_point`).
-/

namespace NetSound.States

open NetCheck NetCheck.States NetCheck.States3 Net Net.Excl Net.StatesLeaf
open NetCheck.Dev

variable {n r nx : ℕ} {Md : DevModel} {C : DevCheckS} {Cd : DevCheck}

/-- The skeleton's shard boxes cover its box, each keeping the length and the lower bounds. -/
theorem skelBoxes_cover (Lo : ℕ → ℤ) :
    ∀ (k : ℕ) (sk : PSkel) (B : NetCheck.Box) (pbs : List NetCheck.Box),
      skelBoxes k sk B = some pbs → B.length = 7 + nx → (∀ j, Lo j ≤ (B.getD j (0, 0)).1) →
      ∀ x, (ibox (7 + nx) B).toBox.Mem x →
      ∃ i, ∃ hi : i < pbs.length, pbs[i].length = 7 + nx ∧
        (∀ j, Lo j ≤ (pbs[i].getD j (0, 0)).1) ∧ (ibox (7 + nx) pbs[i]).toBox.Mem x
  | _, .shard, B, pbs, h, hl, hL, x, hx => by
    simp only [skelBoxes, Option.some.injEq] at h
    subst h
    exact ⟨0, by simp, hl, hL, hx⟩
  | 0, .split _ _ _ _, _, _, h, _, _, _, _ => by simp [skelBoxes] at h
  | k + 1, .split dim cut lo hi, B, pbs, h, hl, hL, x, hx => by
    simp only [skelBoxes] at h
    split at h
    · rename_i hs
      split at h
      · rename_i a b ha hb
        simp only [Option.some.injEq] at h
        subst h
        have hd := splitOk_dim hs
        have hdim : dim < 7 + nx := hl ▸ hd
        rcases le_total (x ⟨dim, hdim⟩) (ofFx cut) with hxt | hxt
        · obtain ⟨i, hi, h1, h2, h3⟩ := skelBoxes_cover Lo k lo _ a ha
            (by rw [lowerBox_length, hl]) (fun j => by rw [lowerBox_lo]; exact hL j) x (by
              rw [ibox_lowerBox B dim cut hd]
              intro j
              by_cases hj : j.val = dim
              · have hj' : j = ⟨dim, hdim⟩ := Fin.ext hj
                subst hj'
                simp only [IBox.toBox, IBox.lower]
                exact ⟨(hx _).1, by simpa using hxt⟩
              · simp only [IBox.toBox, IBox.lower, hj, ↓reduceIte]
                exact hx j)
          refine ⟨i, by simp; omega, ?_⟩
          rw [List.getElem_append_left hi]
          exact ⟨h1, h2, h3⟩
        · obtain ⟨i, hi, h1, h2, h3⟩ := skelBoxes_cover Lo k hi _ b hb
            (by rw [upperBox_length, hl]) (fun j => (hL j).trans (upperBox_lo hs j)) x (by
              rw [ibox_upperBox B dim cut hd]
              intro j
              by_cases hj : j.val = dim
              · have hj' : j = ⟨dim, hdim⟩ := Fin.ext hj
                subst hj'
                simp only [IBox.toBox, IBox.upper]
                exact ⟨by simpa using hxt, (hx _).2⟩
              · simp only [IBox.toBox, IBox.upper, hj, ↓reduceIte]
                exact hx j)
          refine ⟨a.length + i, by simp; omega, ?_⟩
          rw [List.getElem_append_right (by omega)]
          simp only [Nat.add_sub_cancel_left]
          exact ⟨h1, h2, h3⟩
      · exact absurd h (by simp)
    · exact absurd h (by simp)

/-- The shards from `k` on: shard `k + i` passes for every `i` below the list's length. -/
theorem shardsFrom3_spec (allowU : Bool) (N : Netlist n r nx) (B : List Interval)
    (W : List (List Interval)) (pbs : List NetCheck.Box) :
    ∀ (k : ℕ) (ss : List String), shardsFrom3 C Cd allowU N B W pbs k ss = true →
      ∀ i (hi : i < ss.length), checkSShardAt3G C Cd allowU N B W pbs (k + i) ss[i] = true
  | _, [], _, i, hi => absurd hi (by simp)
  | k, s :: ss, h, i, hi => by
    simp only [shardsFrom3, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := shardsFrom3_spec allowU N B W pbs (k + 1) ss h.2 i (by simpa using hi)
      rw [show k + (i + 1) = k + 1 + i by omega]
      simpa using this

/-- **Soundness of the sharded v3 check** (`checkSShards3G`): `AllStatesM`. -/
theorem checkSShards3G_soundM (Kt : Contract Md Cd) (Ks : ContractS Md C) {allowU : Bool}
    (hU : allowU = true → UnionOK Kt) (N : Netlist n r nx) (R : Ranges nx) (Bsr : List Interval)
    (W : List (List Interval)) (skel : String) (pbs : List NetCheck.Box) (ss : List String)
    (h : checkSShards3G C Cd allowU N R Bsr W skel pbs ss = true) :
    AllStatesM Md N R (boxF n Bsr) (winF n W) := by
  unfold checkSShards3G at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hsk, hlen⟩, hsh⟩ := h
  split at hsk
  · rename_i sk _
    simp only [checkSSkel3G, Bool.and_eq_true, beq_iff_eq] at hsk
    obtain ⟨⟨⟨-, -⟩, hs⟩, hbx⟩ := hsk
    have F := struct_facts hs
    refine ⟨F.apart, F.sub, exists_in_of_rangesOk F.ranges, F.bwf, fun p hp => ?_⟩
    obtain ⟨i, hi, hl, hL, hm⟩ := skelBoxes_cover (fun j => ((rootBox R).getD j (0, 0)).1) _ sk
      _ pbs hbx (rootBox_length F.ranges) (fun _ => le_rfl) p.toVec (rootBox_mem F.ranges p hp)
    have hsi := shardsFrom3_spec allowU N Bsr W pbs 0 ss hsh i (by omega)
    simp only [Nat.zero_add, checkSShardAt3G] at hsi
    split at hsi
    · rw [List.getD_eq_getElem _ _ hi] at hsi
      obtain ⟨B', d, hc, -, hL', hm'⟩ := checkSTree3G_cover allowU N _ _
        (fun j => ((rootBox R).getD j (0, 0)).1) _ _ _ hsi hl hL p.toVec hm
      exact leaf3_point Kt Ks hU F B' d (fun pol => (root_mu F pol).trans (hL' _)) hc p hm'
    · exact absurd hsi (by simp)
  · exact absurd hsk (by simp)

/-- **The sharded v3 check on the reference model**: `Net.AllStates`. -/
theorem checkSShards3_sound (N : Netlist n r nx) (R : Ranges nx) (Bsr : List Interval)
    (W : List (List Interval)) (skel : String) (pbs : List NetCheck.Box) (ss : List String)
    (h : checkSShards3 N R Bsr W skel pbs ss = true) : AllStates N R (boxF n Bsr) (winF n W) :=
  (allStatesM_level1t N R _ _).1
    (checkSShards3G_soundM level1tContract level1tContractS (fun _ => unionOK_level1t) N R Bsr W
      skel pbs ss h)

end NetSound.States
