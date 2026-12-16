import NetCheck.Freq
import NetCheck.FreqPM

/-!
# Sign-off and sharding lemmas for the S2 UGF and S3 PM checkers (core only)

These play the role of `NetCheck/Join.lean` for `checkUTree2`/`checkCoverUgf2` (S2) and
`checkPTree2`/`checkCoverPM2` (S3). Each lemma rebuilds a checker value from its parts by
unfolding, so a large certificate can be checked in pieces:

* **sharding**: shard module `i` proves `checkPTree2 N Sp G P d_i t_i B_i = true` (evaluated
  by `native_decide`) for the subtree `t_i` at the literal box `B_i`, with
  `d_i = maxSplits − depth`.
  A join module rebuilds the root check with `ptree2_split` (one per skeleton node; each
  `B_i = lowerBox/upperBox …` by `decide`) and `coverPM2`, then applies
  `NetSound.checkCoverPM2_sound` / `checkCoverPMUgf2_sound`;
* **kernel sign-off**: the leaf from the gain leaf and every slice (`pmleaf2_of_parts`,
  `omegaPass2_cons`, `muPass2_cons`).

Separate from `Join.lean` so that adding it changes no existing olean. -/

namespace NetCheck.JoinPM

variable {n r nx : Nat} {N : Netlist n r nx} {Sp : Spec n} {G : GainSpec n}
  {R : Ranges nx} {k dim : Nat} {cut : Int} {B : Box} {d : LeafData} {g : GainData}

/-! ## S2 UGF (`checkUTree2`, `checkCoverUgf2`) -/

theorem utree2_leaf {U : UgfSpec} {ws : List Nat} (h : checkULeaf2 N B d Sp G U g ws = true) :
    checkUTree2 N Sp G U k (.leaf d g ws) B = true := by
  cases k <;> exact h

theorem utree2_split {U : UgfSpec} {lo hi : UTree} (hs : splitOk B dim cut = true)
    (hlo : checkUTree2 N Sp G U k lo (lowerBox B dim cut) = true)
    (hhi : checkUTree2 N Sp G U k hi (upperBox B dim cut) = true) :
    checkUTree2 N Sp G U (k + 1) (.split dim cut lo hi) B = true := by
  simp only [checkUTree2, hs, hlo, hhi, Bool.and_self]

theorem coverUgf2 {U : UgfSpec} {t : UTree} (hSg : specSignsOk N Sp = true) (hGm : decide (0 < G.min.num) = true)
    (hP : N.plainVals = true)
    (hS : ugfStructureOk2 N G U = true)
    (hR : rangesOk R = true) (ht : checkUTree2 N Sp G U Parse.maxSplits t (rootBox R) = true) :
    checkCoverUgf2 N R Sp G U t = true := by
  simp only [hSg, hGm, hP, checkCoverUgf2, hS, hR, ht, Bool.and_self]

theorem slicesPass2_nil {m Lt o : Nat} {σ : Int} {M : List (Nat × Nat × Form)}
    {rr : List (Nat × Form)} {Cc Cr : List (List Rat)} {p : Nat} :
    slicesPass2 m Lt o σ M rr Cc Cr p [] = true := rfl

theorem slicesPass2_cons {m Lt o : Nat} {σ : Int} {M : List (Nat × Nat × Form)}
    {rr : List (Nat × Form)} {Cc Cr : List (List Rat)} {p w : Nat} {ws : List Nat}
    (h : sliceOk2 m Lt o σ M rr Cc Cr p w = true)
    (t : slicesPass2 m Lt o σ M rr Cc Cr w ws = true) :
    slicesPass2 m Lt o σ M rr Cc Cr p (w :: ws) = true := by
  simp only [slicesPass2, h, t, Bool.and_self]

/-- The S2 UGF leaf check from the gain leaf check, the slice list check and every slice. -/
theorem uleaf2_of_parts {U : UgfSpec} {ws : List Nat} (hg : checkGLeaf N B d Sp G g = true)
    (hs : slicesOk U.f ws = true)
    (hp : slicesPass2 n (tubeLt N) (gainOut N G) (gainSg G) (gainM N G B d) (gainR N G B d)
      (capCR N d.regions).1 (capCR N d.regions).2 0 ws = true) :
    checkULeaf2 N B d Sp G U g ws = true := by
  simp only [checkULeaf2, checkUgfLeaf2, hg, hs, hp, Bool.and_self]

/-! ## S3 PM (`checkPTree2`, `checkCoverPM2`) -/

theorem ptree2_leaf {P : PMSpec} {ws mus : List Nat}
    (h : checkPMLeaf2 N B d Sp G P g ws mus = true) :
    checkPTree2 N Sp G P k (.leaf d g ws mus) B = true := by
  cases k <;> exact h

theorem ptree2_split {P : PMSpec} {lo hi : PTree} (hs : splitOk B dim cut = true)
    (hlo : checkPTree2 N Sp G P k lo (lowerBox B dim cut) = true)
    (hhi : checkPTree2 N Sp G P k hi (upperBox B dim cut) = true) :
    checkPTree2 N Sp G P (k + 1) (.split dim cut lo hi) B = true := by
  simp only [checkPTree2, hs, hlo, hhi, Bool.and_self]

theorem coverPM2 {P : PMSpec} {t : PTree} (hSg : specSignsOk N Sp = true) (hGm : decide (0 < G.min.num) = true)
    (hP : N.plainVals = true)
    (hS : pmStructureOk2 N G P = true)
    (hR : rangesOk R = true) (ht : checkPTree2 N Sp G P Parse.maxSplits t (rootBox R) = true) :
    checkCoverPM2 N R Sp G P t = true := by
  simp only [hSg, hGm, hP, checkCoverPM2, hS, hR, ht, Bool.and_self]

theorem omegaPass2_nil {m Lt o : Nat} {σ : Int} {P : PMSpec} {M : List (Nat × Nat × Form)}
    {rr : List (Nat × Form)} {Cc Cr : List (List Rat)} {p : Nat} :
    omegaPass2 m Lt o σ P M rr Cc Cr p [] = true := rfl

theorem omegaPass2_cons {m Lt o : Nat} {σ : Int} {P : PMSpec} {M : List (Nat × Nat × Form)}
    {rr : List (Nat × Form)} {Cc Cr : List (List Rat)} {p w : Nat} {ws : List Nat}
    (h : pmSliceOk m Lt o σ P.t (match P.f with | some f => inUgfPrefix f p | none => false)
      (sliceA2 m Lt M Cc Cr p w) (sliceB Lt rr) = true)
    (t : omegaPass2 m Lt o σ P M rr Cc Cr w ws = true) :
    omegaPass2 m Lt o σ P M rr Cc Cr p (w :: ws) = true := by
  simp only [omegaPass2, Bool.and_eq_true]
  exact ⟨h, t⟩

theorem muPass2_nil {m Lt o : Nat} {σ : Int} {t : Rat} {M : List (Nat × Nat × Form)}
    {rr : List (Nat × Form)} {Cc Cr : List (List Rat)} {p : Nat} :
    muPass2 m Lt o σ t M rr Cc Cr p [] = true := rfl

theorem muPass2_cons {m Lt o : Nat} {σ : Int} {t : Rat} {M : List (Nat × Nat × Form)}
    {rr : List (Nat × Form)} {Cc Cr : List (List Rat)} {p w : Nat} {ws : List Nat}
    (h : pmSliceOk m Lt o σ t false (muA2 m Lt M Cc Cr p w) (muB m Lt rr p w) = true)
    (tl : muPass2 m Lt o σ t M rr Cc Cr w ws = true) :
    muPass2 m Lt o σ t M rr Cc Cr p (w :: ws) = true := by
  simp only [muPass2, h, tl, Bool.and_self]

/-- The PM leaf check from the gain leaf check, the list checks and both slice passes. -/
theorem pmleaf2_of_parts {P : PMSpec} {ws mus : List Nat} (hg : checkGLeaf N B d Sp G g = true)
    (hl : pmSlicesOk ws mus = true)
    (hf : (match P.f with | some f => slicesOk f ws | none => true) = true)
    (hω : omegaPass2 n (tubeLt N) (gainOut N G) (gainSg G) P (gainM N G B d) (gainR N G B d)
      (capCR N d.regions).1 (capCR N d.regions).2 0 ws = true)
    (hμ : muPass2 n (tubeLt N) (gainOut N G) (gainSg G) P.t (gainM N G B d) (gainR N G B d)
      (capCR N d.regions).1 (capCR N d.regions).2 0 mus = true) :
    checkPMLeaf2 N B d Sp G P g ws mus = true := by
  simp only [checkPMLeaf2, pmLeafOk2, Bool.and_eq_true]
  exact ⟨hg, ⟨⟨hl, hf⟩, hω⟩, hμ⟩

end NetCheck.JoinPM
