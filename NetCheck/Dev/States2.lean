import NetCheck.States

/-!
# States v2 over a device-model record (core only)

The generic form of `checkSCert2` (spec §14.14): the per-device leaf numbers, the corner current
interval and the per-terminal slope intervals come from a checker record `DevCheckS` instead of
`Level1T`'s formulas. Everything above the device (statement values, `structOk`, parameter and
node trees, resistors, current sources, the slope matrix, contraction, residual bound, self-map,
inside tags) calls the existing definitions of `NetCheck/States.lean` or mirrors them line by
line with the device functions replaced.

What a device sees on a parameter leaf (`DevInS`): its polarity, the leaf intervals of its
polarity's process slots `µCox, vt0, η`, of `T`, the leaf's θ bounds, `T0` (fixed point), its
tech values (`κ` exact, `λ0` and the model's `nq` model parameters each exact or a leaf interval),
`W/L` and `L`. The record turns them into its own numbers (`Num`, computed once per leaf), checks
them (`ok`, §14.3 item 6), and from the NMOS-normalised terminal intervals `(d, g, s, b)` on a
node box gives the channel-current interval (`cur`, §14.6) and the `(drain, gate, source)` slope
intervals (`slope`, §14.8.3; `none` rejects).

`level1tS` is the reference record: today's `devOf`, `devsOk`, `corner` and `mvt`. The bridge
`checkSCert2_level1tS : checkSCert2G level1tS = checkSCert2` says the generic check at the
reference record is today's.
-/

namespace NetCheck.Dev

open NetCheck.States

/-- A tech value on a parameter leaf: exact, or the leaf interval of a ranged parameter. -/
inductive TechS where
  | q (x : Rat)
  | iv (I : Iv)

/-- What a device's leaf numbers are computed from (module docstring). -/
structure DevInS where
  pol : Pol
  /-- leaf intervals of `µCox, vt0, η` -/
  slots : List Iv
  T : Iv
  th : Iv
  T0 : Int
  kappa : Rat
  lam0 : TechS
  /-- the model's `nq` model parameters -/
  mp : List TechS
  wl : Rat
  l : Rat

/-- A states checker record. -/
structure DevCheckS where
  /-- model parameters per polarity read from `modelN`/`modelP` -/
  nq : Nat
  /-- the per-device leaf numbers -/
  Num : Type
  num : DevInS → Num
  /-- §14.3 item 6 on the leaf numbers -/
  ok : Num → Bool
  /-- NMOS-normalised channel-current interval on terminal intervals `(d, g, s, b)` -/
  cur : Num → Iv → Iv → Iv → Iv → Iv
  /-- `(drain, gate, source)` slope intervals on terminal intervals `(d, g, s, b)` -/
  slope : Num → Iv → Iv → Iv → Iv → Option (Iv × Iv × Iv)

variable {n r nx : Nat}

/-- A source value as a leaf tech value. -/
def techS (B : Box) : SrcVal nx → TechS
  | .const c => .q c
  | .ext k => .iv (boxAt B (7 + k.val))

/-- The leaf input of a MOS of polarity `pol`, `W/L = wl`, `L = l` for a record reading `nq`
model parameters. -/
def devInS (nq : Nat) (N : Netlist n r nx) (B : Box) (th : Iv) (pol : Pol) (wl l : Rat) :
    DevInS :=
  let base := polBase pol
  { pol := pol, slots := [boxAt B base, boxAt B (base + 1), boxAt B (base + 2)], T := boxT B,
    th := th, T0 := t0Fx N, kappa := (N.tech pol).kappa, lam0 := techS B (N.tech pol).lambda0,
    mp := ((N.model pol).take nq).map (techS B), wl := wl, l := l }

/-- An element with its leaf numbers under record `C`. -/
inductive EG (C : DevCheckS) (n r : Nat)
  | mos (pol : Pol) (d g s b : Node n r) (nm : C.Num)
  | res (a b : Node n r) (g : Rat)
  | isrc (a b : Node n r) (c : Iv)
  | other

variable (C : DevCheckS)

/-- The elements of the netlist, in order, with their leaf numbers (`prep`). -/
def prepG (N : Netlist n r nx) (B : Box) (th : Iv) : List (EG C n r) :=
  N.elems.map fun e =>
    match e with
    | .mos _ _ pol d g s b wl l => .mos pol d g s b (C.num (devInS C.nq N B th pol wl l))
    | .res _ a b g => .res a b g
    | .isrc _ a b v => .isrc a b (srcIv B v)
    | .cap _ _ _ _ => .other

/-- §14.3 item 6 (`devsOk`). -/
def devsOkG (es : List (EG C n r)) : Bool :=
  es.all fun e =>
    match e with
    | .mos _ _ _ _ _ nm => C.ok nm
    | _ => true

/-- NMOS-normalised `(d, g, s, b)` intervals (`norm`). -/
def normG (N : Netlist n r nx) (B : Box) (Y : List Iv) (pol : Pol) (d g s b : Node n r) :
    Iv × Iv × Iv × Iv :=
  let f : Node n r → Iv := fun t =>
    match pol with
    | .n => tv N B Y t
    | .p => negIv (tv N B Y t)
  (f d, f g, f s, f b)

/-- Drain current interval on the node box (`drainCur`). -/
def drainCurG (N : Netlist n r nx) (B : Box) (Y : List Iv) (pol : Pol) (d g s b : Node n r)
    (nm : C.Num) : Iv :=
  let t := normG N B Y pol d g s b
  let c := C.cur nm t.1 t.2.1 t.2.2.1 t.2.2.2
  match pol with
  | .n => c
  | .p => negIv c

/-- One element's term of KCL row `i` (`rowTerm`). -/
def rowTermG (N : Netlist n r nx) (B : Box) (Y : List Iv) (i : Nat) (acc : Iv) :
    EG C n r → Iv
  | .mos pol d g s b nm =>
      if onI d i == onI s i then acc else rowAdd acc (drainCurG C N B Y pol d g s b nm) d s i
  | .res a b g => if onI a i == onI b i then acc else rowAdd acc (resCur N B Y a b g) a b i
  | .isrc a b c => rowAdd acc c a b i
  | .other => acc

/-- The interval of KCL row `i` (`rowIv`). -/
def rowIvG (N : Netlist n r nx) (B : Box) (es : List (EG C n r)) (Y : List Iv) (i : Nat) : Iv :=
  es.foldl (rowTermG C N B Y i) (0, 0)

/-- §14.7 (`exclOk`). -/
def exclOkG (N : Netlist n r nx) (B : Box) (es : List (EG C n r)) (Y : List Iv) (i : Nat) :
    Bool :=
  decide (i < n) &&
    (let row := rowIvG C N B es Y i
     decide (0 < row.1) || decide (row.2 < 0))

/-- One element's slope data (`slopeOne`). -/
def slopeOneG (N : Netlist n r nx) (B : Box) (H : List Iv) : EG C n r → Option (SNum n r)
  | .mos pol d g s b nm =>
    let t := normG N B H pol d g s b
    match C.slope nm t.1 t.2.1 t.2.2.1 t.2.2.2 with
    | some p => some (.mos d g s p.1 p.2.1 p.2.2)
    | none => none
  | .res a b g => some (.res a b g)
  | _ => some .other

/-- The slope data of every element (`slopeElems`). -/
def slopeElemsG (N : Netlist n r nx) (B : Box) (H : List Iv) :
    List (EG C n r) → Option (List (SNum n r))
  | [] => some []
  | e :: es =>
    match slopeOneG C N B H e, slopeElemsG N B H es with
    | some x, some xs => some (x :: xs)
    | _, _ => none

/-- §14.14.2 (`residualBound`). -/
def residualBoundG (N : Netlist n r nx) (B : Box) (es : List (EG C n r)) (Cm : List (List Int))
    (c0 : List Int) : Option (List Int) :=
  resBound Cm ((List.range n).map fun j => rowIvG C N B es (thinBox c0) j)

/-- §14.14.3 for one state (`stateOk2`). -/
def stateOk2G (N : Netlist n r nx) (B : Box) (es : List (EG C n r)) (rc : SRec2)
    (win : List Iv) : Bool :=
  widePos rc.wide && windowOk win rc.c0 rc.c0 rc.wide &&
    match slopeElemsG C N B (regionBox rc.c0 rc.c0 rc.wide) es with
    | some ss =>
      let S := slopeMat ss
      contractOk n rc.C S rc.wide &&
        match residualBoundG C N B es rc.C rc.c0 with
        | some R => selfmapOk n rc.C S R rc.wide
        | none => false
    | none => false

/-- The records against the windows (`checkRecs2`). -/
def checkRecs2G (N : Netlist n r nx) (B : Box) (es : List (EG C n r)) :
    List SRec2 → List (List Iv) → List Hull → Option (List Hull)
  | [], [], acc => some acc.reverse
  | rc :: recs, win :: ws, acc =>
    if shape2 n rc && stateOk2G C N B es rc win then
      checkRecs2G N B es recs ws (⟨rc.c0, rc.c0, rc.wide⟩ :: acc)
    else none
  | _, _, _ => none

/-- The node tree (`checkNTree`). -/
def checkNTreeG (N : Netlist n r nx) (B : Box) (es : List (EG C n r)) (hs : List Hull) :
    Nat → NTree → List Iv → Bool
  | _, .excl i, Y => exclOkG C N B es Y i
  | _, .inside k, Y =>
    match hs[k]? with
    | some h => insideOk h.cmin h.cmax h.wide Y
    | none => false
  | 0, .split _ _ _ _, _ => false
  | f + 1, .split i c lo hi, Y =>
    match Y[i]? with
    | some p =>
      decide (i < n) && decide (p.1 ≤ c) && decide (c ≤ p.2) &&
        checkNTreeG N B es hs f lo (Y.set i (p.1, c)) &&
        checkNTreeG N B es hs f hi (Y.set i (c, p.2))
    | none => false

/-- One parameter leaf (`checkSLeaf2`). -/
def checkSLeaf2G (N : Netlist n r nx) (W : List (List Iv)) (Bx : List Iv) (B : Box)
    (recs : List SRec2) (x : NTree) : Bool :=
  leafPre N B && recs.length == W.length &&
    (let es := prepG C N B (leafTheta N B)
     devsOkG C es &&
     match checkRecs2G C N B es recs W [] with
     | some hs => checkNTreeG C N B es hs Parse.maxSplits x Bx
     | none => false)

/-- The parameter tree (`checkSTree2`). -/
def checkSTree2G (N : Netlist n r nx) (W : List (List Iv)) (Bx : List Iv) :
    Nat → STree2 → Box → Bool
  | _, .leaf recs x, B => checkSLeaf2G C N W Bx B recs x
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkSTree2G N W Bx k lo (lowerBox B dim cut) &&
      checkSTree2G N W Bx k hi (upperBox B dim cut)

/-- The layout the generic check implements: exactly `nq` model parameters per polarity when
`nq > 0`. The soundness proof does not use it: the leaf input reads the first `nq` entries of
`modelN`/`modelP` exactly as the semantics' `techVals` does, so a shorter list gives both the same
shorter list. It is there for a record with `nq > 0` (none yet; `level1tS` has `nq = 0`, where it is
`true`): it rejects a netlist that does not state every model parameter, instead of letting the
model read its default for a missing one. -/
def layoutOkS (N : Netlist n r nx) : Bool :=
  C.nq == 0 || (N.modelN.length == C.nq && N.modelP.length == C.nq)

/-- **The generic v2 states check** (`checkStates2` with the record's device functions). -/
def checkStates2G (N : Netlist n r nx) (R : Ranges nx) (B : List Interval)
    (W : List (List Interval)) (t : STree2) : Bool :=
  layoutOkS C N && States.structOk N R B W &&
    checkSTree2G C N (W.map fun w => w.map States.ivFix) (B.map States.ivFix)
      Parse.maxSplits t (rootBox R)

/-- The generic v2 certificate check (`checkSCert2`). -/
def checkSCert2G (N : Netlist n r nx) (R : Ranges nx) (B : List Interval)
    (W : List (List Interval)) (s : String) : Bool :=
  match NetCheck.parseSCert2 s with
  | some t => checkStates2G C N R B W t
  | none => false

/-! ## The reference record -/

/-- `Level1T`'s leaf numbers (the fields of `Dev` without the terminals). -/
structure L1Num where
  k : Iv
  lam : Iv
  vt : Iv
  eta : Iv
  K : Iv

/-- `λ` of a device of length `l` (`lamIv`). -/
def lamT (l : Rat) : TechS → Iv
  | .q a =>
    (floorDiv (a.num * l.den * D) (a.den * l.num), ceilDiv (a.num * l.den * D) (a.den * l.num))
  | .iv L => (floorDiv (L.1 * l.den) l.num, ceilDiv (L.2 * l.den) l.num)

/-- `devOf`'s numbers from a leaf input. -/
def l1num (di : DevInS) : L1Num :=
  let mu := di.slots.getD 0 (0, 0)
  { k := (floorDiv (mu.1 * di.wl.num * di.th.1) (di.wl.den * D),
          ceilDiv (mu.2 * di.wl.num * di.th.2) (di.wl.den * D)),
    lam := lamT di.l di.lam0,
    vt := di.slots.getD 1 (0, 0),
    eta := di.slots.getD 2 (0, 0),
    K := kDelta di.kappa di.T.1 di.T.2 di.T0 }

/-- The numbers as a `Dev` (terminals unused by `corner` and `mvt`). -/
def l1dev (nm : L1Num) : Dev 0 0 :=
  { pol := .n, d := .gnd, g := .gnd, s := .gnd, b := .gnd, k := nm.k, lam := nm.lam,
    vt := nm.vt, eta := nm.eta, K := nm.K }

/-- The reference record: today's `devOf`, `devsOk`, `corner`, `mvt`. -/
def level1tS : DevCheckS where
  nq := 0
  Num := L1Num
  num := l1num
  ok nm := decide (0 ≤ nm.k.1) && decide (0 ≤ nm.lam.1) && decide (0 ≤ nm.eta.1)
  cur nm := corner (l1dev nm)
  slope nm := mvt (l1dev nm)

end NetCheck.Dev
