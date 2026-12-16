import NetCheck.States

/-!
# Sign-off lemmas for the states checkers (core only)

These play the role of `NetCheck/Join.lean` for `checkSTree`/`checkStates` (spec §14, v1) and
`checkSTree2`/`checkStates2` (§14.14, v2). Each lemma rebuilds a checker value from its parts by
unfolding: `gen.net.signoff` proves every parameter leaf (`checkSLeaf`, `checkSLeaf2`) as its own
`decide +kernel` fact in a shard file, rebuilds the tree with `stree_split`/`stree2_split` (one per
split node, `splitOk` by `decide +kernel`) and the root with `states_cover`/`states2_cover`, and
`Final` applies `NetSound.States.checkStates_sound`/`checkStates2_sound`.

Separate from `Join.lean` so that adding it changes no existing olean. -/

namespace NetCheck.JoinStates

open NetCheck.States

variable {n r nx : Nat} {N : Netlist n r nx} {Sp : Spec n} {R : Ranges nx}
  {W : List (List Iv)} {Bx : List Iv} {k dim : Nat} {cut : Int} {B : Box} {x : NTree}

/-! ## v1 (`checkSTree`, `checkStates`) -/

theorem stree_leaf {recs : List SRec} (h : checkSLeaf N Sp W Bx B recs x = true) :
    checkSTree N Sp W Bx k (.leaf recs x) B = true := by
  cases k <;> exact h

theorem stree_split {lo hi : STree} (hs : splitOk B dim cut = true)
    (hlo : checkSTree N Sp W Bx k lo (lowerBox B dim cut) = true)
    (hhi : checkSTree N Sp W Bx k hi (upperBox B dim cut) = true) :
    checkSTree N Sp W Bx (k + 1) (.split dim cut lo hi) B = true := by
  simp only [checkSTree, hs, hlo, hhi, Bool.and_self]

theorem states_cover {Bs : List Interval} {Ws : List (List Interval)} {t : STree}
    (hS : structOk N R Bs Ws = true)
    (ht : checkSTree N (minSpec N Bs) (Ws.map fun w => w.map ivFix) (Bs.map ivFix)
      Parse.maxSplits t (rootBox R) = true) :
    checkStates N R Bs Ws t = true := by
  simp only [checkStates, hS, ht, Bool.and_self]

/-! ## v2 (`checkSTree2`, `checkStates2`) -/

theorem stree2_leaf {recs : List SRec2} (h : checkSLeaf2 N W Bx B recs x = true) :
    checkSTree2 N W Bx k (.leaf recs x) B = true := by
  cases k <;> exact h

theorem stree2_split {lo hi : STree2} (hs : splitOk B dim cut = true)
    (hlo : checkSTree2 N W Bx k lo (lowerBox B dim cut) = true)
    (hhi : checkSTree2 N W Bx k hi (upperBox B dim cut) = true) :
    checkSTree2 N W Bx (k + 1) (.split dim cut lo hi) B = true := by
  simp only [checkSTree2, hs, hlo, hhi, Bool.and_self]

theorem states2_cover {Bs : List Interval} {Ws : List (List Interval)} {t : STree2}
    (hS : structOk N R Bs Ws = true)
    (ht : checkSTree2 N (Ws.map fun w => w.map ivFix) (Bs.map ivFix)
      Parse.maxSplits t (rootBox R) = true) :
    checkStates2 N R Bs Ws t = true := by
  simp only [checkStates2, hS, ht, Bool.and_self]

/-! ## Inside a v2 leaf: the node tree in parts

For a parameter leaf whose node tree is too large for one `decide +kernel` fact: the records once
(`checkRecs2 … = some hs` with the hulls `hs` as a literal), then subtrees of the node tree as
separate facts on their own boxes, joined by `ntree_split` up to the root. -/

deriving instance DecidableEq for States.Hull

theorem ntree_split {es : List (ENum n r)} {hs : List Hull} {f i : Nat} {c : Int}
    {lo hi : NTree} {Y : List Iv} {p : Iv} (hY : Y[i]? = some p)
    (hg : (decide (i < n) && decide (p.1 ≤ c) && decide (c ≤ p.2)) = true)
    (hlo : checkNTree N B es hs f lo (Y.set i (p.1, c)) = true)
    (hhi : checkNTree N B es hs f hi (Y.set i (c, p.2)) = true) :
    checkNTree N B es hs (f + 1) (.split i c lo hi) Y = true := by
  simp only [checkNTree, hY]
  simp only [Bool.and_eq_true] at hg
  simp only [hg.1.1, hg.1.2, hg.2, hlo, hhi, Bool.and_self]

theorem sleaf2_of_parts {recs : List SRec2} {hs : List Hull} (hpre : leafPre N B = true)
    (hlen : (recs.length == W.length) = true) (hdev : devsOk (prep N B (leafTheta N B)) = true)
    (hrec : checkRecs2 N B (prep N B (leafTheta N B)) recs W [] = some hs)
    (hx : checkNTree N B (prep N B (leafTheta N B)) hs Parse.maxSplits x Bx = true) :
    checkSLeaf2 N W Bx B recs x = true := by
  simp only [checkSLeaf2, hpre, hlen, hdev, hrec, hx, Bool.and_self]

end NetCheck.JoinStates
