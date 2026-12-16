import NetCheck.Dev.States2

/-!
# Bridge: the generic v2 states check at the reference record is `checkSCert2`

`checkSCert2_level1tS : checkSCert2G level1tS N R B W s = checkSCert2 N R B W s`. The generic
element list of a leaf is today's mapped by `conv` (the numbers of `devOf` without the
terminals), and every generic stage equals today's on such a list.
-/

namespace NetCheck.Dev

open NetCheck.States

variable {n r nx : Nat}

/-- Today's leaf element as a generic one under `level1tS`. -/
def conv : ENum n r → EG level1tS n r
  | .mos dv => .mos dv.pol dv.d dv.g dv.s dv.b
      ({ k := dv.k, lam := dv.lam, vt := dv.vt, eta := dv.eta, K := dv.K } : L1Num)
  | .res a b g => .res a b g
  | .isrc a b c => .isrc a b c
  | .other => .other

theorem lamT_techS (B : Box) (l : Rat) (v : SrcVal nx) : lamT l (techS B v) = lamIv B l v := by
  cases v <;> rfl

theorem prepG_level1tS (N : Netlist n r nx) (B : Box) (th : Iv) :
    prepG level1tS N B th = (prep N B th).map conv := by
  simp only [prepG, prep, List.map_map]
  congr 1
  funext e
  cases e with
  | mos _ _ pol d g s b wl l =>
      simp only [Function.comp, conv, devOf, level1tS, l1num, devInS, lamT_techS]
      rfl
  | res => rfl
  | isrc => rfl
  | cap => rfl

theorem rowTermG_conv (N : Netlist n r nx) (B : Box) (Y : List Iv) (i : Nat) (acc : Iv)
    (e : ENum n r) : rowTermG level1tS N B Y i acc (conv e) = rowTerm N B Y i acc e := by
  cases e with
  | mos dv => cases hp : dv.pol <;> simp only [conv, rowTermG, rowTerm, drainCurG, drainCur, norm, normG, hp] <;> rfl
  | res => rfl
  | isrc => rfl
  | other => rfl

theorem foldl_rowTermG (N : Netlist n r nx) (B : Box) (Y : List Iv) (i : Nat) :
    ∀ (es : List (ENum n r)) (acc : Iv),
      (es.map conv).foldl (rowTermG level1tS N B Y i) acc = es.foldl (rowTerm N B Y i) acc
  | [], _ => rfl
  | e :: es, acc => by
      simp only [List.map_cons, List.foldl_cons, rowTermG_conv]
      exact foldl_rowTermG N B Y i es _

theorem rowIvG_conv (N : Netlist n r nx) (B : Box) (es : List (ENum n r)) (Y : List Iv) (i : Nat) :
    rowIvG level1tS N B (es.map conv) Y i = rowIv N B es Y i :=
  foldl_rowTermG N B Y i es (0, 0)

theorem exclOkG_conv (N : Netlist n r nx) (B : Box) (es : List (ENum n r)) (Y : List Iv)
    (i : Nat) : exclOkG level1tS N B (es.map conv) Y i = exclOk N B es Y i := by
  simp only [exclOkG, exclOk, rowIvG_conv]

theorem slopeOneG_conv (N : Netlist n r nx) (B : Box) (H : List Iv) (e : ENum n r) :
    slopeOneG level1tS N B H (conv e) = slopeOne N B H e := by
  cases e with
  | mos dv => cases hp : dv.pol <;> simp only [conv, slopeOneG, slopeOne, norm, normG, hp] <;> rfl
  | res => rfl
  | isrc => rfl
  | other => rfl

theorem slopeElemsG_conv (N : Netlist n r nx) (B : Box) (H : List Iv) :
    ∀ es : List (ENum n r), slopeElemsG level1tS N B H (es.map conv) = slopeElems N B H es
  | [] => rfl
  | e :: es => by
      simp only [List.map_cons, slopeElemsG, slopeElems, slopeOneG_conv, slopeElemsG_conv N B H es]
      cases slopeOne N B H e <;> cases slopeElems N B H es <;> rfl

theorem devsOkG_conv (es : List (ENum n r)) : devsOkG level1tS (es.map conv) = devsOk es := by
  simp only [devsOkG, devsOk, List.all_map]
  congr 1
  funext e
  cases e <;> rfl

theorem residualBoundG_conv (N : Netlist n r nx) (B : Box) (es : List (ENum n r))
    (Cm : List (List Int)) (c0 : List Int) :
    residualBoundG level1tS N B (es.map conv) Cm c0 = residualBound N B es Cm c0 := by
  simp only [residualBoundG, residualBound, rowIvG_conv]

theorem stateOk2G_conv (N : Netlist n r nx) (B : Box) (es : List (ENum n r)) (rc : SRec2)
    (win : List Iv) : stateOk2G level1tS N B (es.map conv) rc win = stateOk2 N B es rc win := by
  simp only [stateOk2G, stateOk2, slopeElemsG_conv, residualBoundG_conv]
  cases slopeElems N B (regionBox rc.c0 rc.c0 rc.wide) es with
  | none => rfl
  | some ss => cases residualBound N B es rc.C rc.c0 <;> rfl

theorem checkRecs2G_conv (N : Netlist n r nx) (B : Box) (es : List (ENum n r)) :
    ∀ (recs : List SRec2) (W : List (List Iv)) (acc : List Hull),
      checkRecs2G level1tS N B (es.map conv) recs W acc = checkRecs2 N B es recs W acc
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | rc :: recs, win :: ws, acc => by
      simp only [checkRecs2G, checkRecs2, stateOk2G_conv, checkRecs2G_conv N B es recs ws]

theorem checkNTreeG_conv (N : Netlist n r nx) (B : Box) (es : List (ENum n r)) (hs : List Hull) :
    ∀ (k : Nat) (t : NTree) (Y : List Iv),
      checkNTreeG level1tS N B (es.map conv) hs k t Y = checkNTree N B es hs k t Y
  | k, .excl i, Y => by cases k <;> exact exclOkG_conv N B es Y i
  | k, .inside j, _ => by cases k <;> (simp only [checkNTreeG, checkNTree]; cases hs[j]? <;> rfl)
  | 0, .split _ _ _ _, _ => rfl
  | f + 1, .split i c lo hi, Y => by
      simp only [checkNTreeG, checkNTree, checkNTreeG_conv N B es hs f lo,
        checkNTreeG_conv N B es hs f hi]
      cases Y[i]? <;> rfl

theorem checkSLeaf2G_level1tS (N : Netlist n r nx) (W : List (List Iv)) (Bx : List Iv) (B : Box)
    (recs : List SRec2) (x : NTree) :
    checkSLeaf2G level1tS N W Bx B recs x = checkSLeaf2 N W Bx B recs x := by
  simp only [checkSLeaf2G, checkSLeaf2, prepG_level1tS, devsOkG_conv, checkRecs2G_conv,
    checkNTreeG_conv]
  cases checkRecs2 N B (prep N B (leafTheta N B)) recs W [] <;> rfl

theorem checkSTree2G_level1tS (N : Netlist n r nx) (W : List (List Iv)) (Bx : List Iv) :
    ∀ (k : Nat) (t : STree2) (B : Box),
      checkSTree2G level1tS N W Bx k t B = checkSTree2 N W Bx k t B
  | k, .leaf recs x, B => by cases k <;> exact checkSLeaf2G_level1tS N W Bx B recs x
  | 0, .split _ _ _ _, _ => rfl
  | k + 1, .split dim cut lo hi, B => by
      simp only [checkSTree2G, checkSTree2, checkSTree2G_level1tS N W Bx k]

theorem checkStates2G_level1tS (N : Netlist n r nx) (R : Ranges nx) (B : List Interval)
    (W : List (List Interval)) (t : STree2) :
    checkStates2G level1tS N R B W t = checkStates2 N R B W t := by
  simp only [checkStates2G, checkStates2, checkSTree2G_level1tS]
  rfl

/-- **Bridge**: the generic v2 states check at the reference record is `checkSCert2`. -/
theorem checkSCert2_level1tS (N : Netlist n r nx) (R : Ranges nx) (B : List Interval)
    (W : List (List Interval)) (s : String) :
    checkSCert2G level1tS N R B W s = checkSCert2 N R B W s := by
  simp only [checkSCert2G, checkSCert2]
  cases parseSCert2 s with
  | none => rfl
  | some t => exact checkStates2G_level1tS N R B W t

end NetCheck.Dev
