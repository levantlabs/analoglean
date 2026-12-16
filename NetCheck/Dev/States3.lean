import NetCheck.Dev.States2
import NetCheck.StatesV3

/-!
# States v3 over a device record (spec §14.15)

`NetCheck.Dev.checkSCert3G C Cd`: the v3 states check with the §14.7 interval rows from the
states record `C : DevCheckS` (tags `E`) and the §6 forms from the DC record `Cd : DevCheck`
(the state leaves `L_k` and the form exclusion tags `F`, `K`).

* Per state `k`: `L_k` passes §6.2–§6.6 (`tubeLeafOk`) and its tube around the centre hull lies in
  window `k` (`windowOk` on `[cmin − w, cmax + w]`).
* Per state `k`: a tracked tree `T_k` over the y-box root
  `[−(w + extLo + cmax − cmin), w + extHi + cmax − cmin]`, leaves `I`, `E j`
  (on the absolute box `[max(BL, cmin + yL), min(BH, cmax + yH)]`, or that box empty), `F j tg`,
  `K i tg`, `U u tg` (§14.15.3 on the box `c_k(p) + mid ± rB`).
* One absolute tree `A` over the search box, leaves `D k`
  (`[cmin − w − extLo, cmax + w + extHi]`), `E j`, `F j tg`,
  `K k i tg`, `U u tg` (§14.15.3 on
  the constant box `mid ± rB`).
-/

namespace NetCheck

/-- A node tree with leaves in `α`: a split of free node `node` at `cut` (children `[lo, cut]`,
`[cut, hi]`), or a leaf. -/
inductive XT (α : Type) where
  | split (node : Nat) (cut : Int) (lo hi : XT α)
  | leaf (a : α)
  deriving Repr

/-- Leaf tags of a tracked tree (§14.15.4). -/
inductive TLeaf where
  | inside
  | excl (node : Nat)
  | fx (node : Nat) (tg : List UTag)
  | kx (row : Nat) (tg : List UTag)
  | ux (u : List Int) (tg : List UTag)
  /-- `F`, `K`, `U` with the row test in the quadratic arithmetic (`fexclQOk`). -/
  | fq (node : Nat) (tg : List UTag)
  | kq (row : Nat) (tg : List UTag)
  | uq (u : List Int) (tg : List UTag)
  deriving Repr

/-- Leaf tags of a shift tree (an `X` leaf of the absolute tree): `O` (nothing of the A-leaf
box there), a tracked tree's exclusion leaf `E`/`F`/`U`/`FQ`/`UQ` on the shift record (`I`, `K`,
`KQ` not used), `K k row tg` / `KQ k row tg` (the row of state record `k`'s `C`), and `D k`
(delegated to state `k`'s tracked tree through the difference of the two centres). -/
inductive SLeaf where
  | out
  | ex (a : TLeaf)
  | kx (k row : Nat) (tg : List UTag)
  | kq (k row : Nat) (tg : List UTag)
  | deleg (k : Nat)
  deriving Repr

/-- Leaf tags of the absolute tree (§14.15.5). `X c0 S t`: the leaf box in the coordinates of a
shift record (centre `c0 + S·p`, no tube, no DC leaf) and its shift tree `t`. -/
inductive ALeaf where
  | deleg (k : Nat)
  | excl (node : Nat)
  | fx (node : Nat) (tg : List UTag)
  | kx (k row : Nat) (tg : List UTag)
  | ux (u : List Int) (tg : List UTag)
  | fq (node : Nat) (tg : List UTag)
  | kq (k row : Nat) (tg : List UTag)
  | uq (u : List Int) (tg : List UTag)
  | shift (c0 : List Int) (S : List (List Int)) (t : XT SLeaf)
  deriving Repr

/-- The data of a v3 parameter leaf: one DC leaf and one tracked tree per window, one absolute
tree. -/
structure PLeaf3 where
  recs : List LeafData
  /-- The lower margin `extLo_k` of each state (`n` naturals, scale `D`). -/
  extLo : List (List Int)
  /-- The upper margin `extHi_k` of each state (`n` naturals, scale `D`). -/
  extHi : List (List Int)
  -- Soundness holds for any integer margins (the root and `D k` use the same ones), so the
  -- checker does not test their sign.
  tts : List (XT TLeaf)
  atr : XT ALeaf
  deriving Repr

/-- Parameter tree of a v3 certificate (§7 splits). -/
inductive STree3 where
  | split (dim : Nat) (cut : Int) (lo hi : STree3)
  | leaf (d : PLeaf3)
  deriving Repr

namespace States3

open States

/-- A node tree check: each split valid (`i < n`, cut inside the box), each leaf `ok`. -/
def checkXT {α : Type} (n : Nat) (ok : α → List Iv → Bool) : Nat → XT α → List Iv → Bool
  | _, .leaf a, Y => ok a Y
  | 0, .split _ _ _ _, _ => false
  | f + 1, .split i c lo hi, Y =>
    match Y[i]? with
    | some q =>
      decide (i < n) && decide (q.1 ≤ c) && decide (c ≤ q.2) &&
        checkXT n ok f lo (Y.set i (q.1, c)) && checkXT n ok f hi (Y.set i (c, q.2))
    | none => false

/-- Box centres `(lo + hi) // 2`. -/
def midOf (Y : List Iv) : List Int := Y.map fun q => (q.1 + q.2) / 2

/-- Box radii `max 1 (hi − mid)`. -/
def radOf (Y : List Iv) : List Int := Y.map fun q => max 1 (q.2 - (q.1 + q.2) / 2)

/-- `−w_i ≤ yL_i` and `yH_i ≤ w_i` for every `i` (tag `I`). -/
def tubeIn : List Int → List Iv → Bool
  | w :: ws, y :: ys => decide (-w ≤ y.1) && decide (y.2 ≤ w) && tubeIn ws ys
  | [], [] => true
  | _, _ => false

/-- `cmin_i − wl_i ≤ YL_i` and `YH_i ≤ cmax_i + wh_i` for every `i` (tag `D k`; called with
`wl = w + extLo`, `wh = w + extHi`). -/
def delegOk : List Int → List Int → List Int → List Int → List Iv → Bool
  | a :: as, b :: bs, l :: ls, h :: hs, y :: ys =>
    decide (a - l ≤ y.1) && decide (y.2 ≤ b + h) && delegOk as bs ls hs ys
  | [], [], [], [], [] => true
  | _, _, _, _, _ => false

/-- The absolute box `[max(BL, cmin + yL), min(BH, cmax + yH)]` of a tracked y-box. -/
def absBox (Bs : List Iv) (cmin cmax : List Int) (Y : List Iv) : List Iv :=
  (List.range Y.length).map fun i =>
    (max (Bs.getD i (0, 0)).1 (cmin.getD i 0 + (Y.getD i (0, 0)).1),
     min (Bs.getD i (0, 0)).2 (cmax.getD i 0 + (Y.getD i (0, 0)).2))

/-- Some side of the box is empty. -/
def emptyBox (Z : List Iv) : Bool := Z.any fun q => decide (q.2 < q.1)

/-- The root y-box of a tracked tree: `[−(wl + cmax − cmin), wh + cmax − cmin]` (called with
`wl = w + extLo`, `wh = w + extHi`). -/
def rootY (wl wh cmin cmax : List Int) : List Iv :=
  (List.range wl.length).map fun i =>
    (-(wl.getD i 0 + (cmax.getD i 0 - cmin.getD i 0)), wh.getD i 0 + (cmax.getD i 0 - cmin.getD i 0))

/-- Tube half-widths widened by the margin: `w + ext`. -/
def wext (w ext : List Int) : List Int := List.zipWith (· + ·) w ext

/-- The box leaf data of a tracked y-box: centre `c0 + mid`, slope `S`, radii `rB`, tags `tg`. -/
def trackedLb (L : LeafData) (Y : List Iv) (tg : List UTag) : LeafData :=
  ⟨List.zipWith (· + ·) L.c0 (midOf Y), L.S, L.C, radOf Y, tg.map UTag.rep⟩

/-- The box leaf data of an absolute box: centre `mid`, slope `0`, radii `rB`, tags `tg`. -/
def absLb (n m : Nat) (Y : List Iv) (tg : List UTag) : LeafData :=
  ⟨midOf Y, List.replicate n (List.replicate (m + 1) 0), List.replicate n (List.replicate n 0),
    radOf Y, tg.map UTag.rep⟩

/-- A shift record as leaf data: centre `c0`, slope `S`; `C = 0`, `w = 1`, regions cutoff
(shape only: read by no pass but the structure items). -/
def shiftLb (n nmos : Nat) (c0 : List Int) (S : List (List Int)) : LeafData :=
  ⟨c0, S, List.replicate n (List.replicate n 0), List.replicate n 1, List.replicate nmos .cutoff⟩

/-- The difference of two centres as a shift record: `c0_a − c0_b`, `S_a − S_b`. -/
def diffLb (n nmos : Nat) (a b : LeafData) : LeafData :=
  shiftLb n nmos (List.zipWith (· - ·) a.c0 b.c0) (List.zipWith (List.zipWith (· - ·)) a.S b.S)

/-- The root y-box of a shift tree over the absolute box `Z`: `[ZL − cmax, ZH − cmin]`. -/
def rootZ (Z : List Iv) (cmin cmax : List Int) : List Iv :=
  (List.range Z.length).map fun i =>
    ((Z.getD i (0, 0)).1 - cmax.getD i 0, (Z.getD i (0, 0)).2 - cmin.getD i 0)

/-- `R_i.lo ≤ YL_i + a_i` and `YH_i + b_i ≤ R_i.hi` for every `i` (tag `D k` of a shift tree:
`Y` shifted by the difference hull `[a, b]` lies in the root `R`). -/
def rootIn : List Iv → List Int → List Int → List Iv → Bool
  | q :: qs, a :: as, b :: bs, y :: ys =>
    decide (q.1 ≤ y.1 + a) && decide (y.2 + b ≤ q.2) && rootIn qs as bs ys
  | [], [], [], [] => true
  | _, _, _, _ => false

end States3

namespace Dev

open States States3

variable {n r nx : Nat}

variable (C : DevCheckS) (Cd : DevCheck) (allowU : Bool)

/-- The hull data of state leaf `L` on the parameter box `B`: `(cmin, cmax, w)`. -/
def hull3 (N : Netlist n r nx) (B : Box) (L : LeafData) : Hull :=
  ⟨(centreHull B (leafTheta N B) L).1, (centreHull B (leafTheta N B) L).2, L.w⟩

/-- §14.15.2 for one state against its window. -/
def stateOk3 (N : Netlist n r nx) (B : Box) (L : LeafData) (win : List Iv) : Bool :=
  tubeLeafOk Cd N B L && windowOk win (hull3 N B L).cmin (hull3 N B L).cmax L.w

/-- A tracked tree's leaf (§14.15.4). -/
def tleafOk (N : Netlist n r nx) (B : Box) (es : List (EG C n r)) (Bs : List Iv) (L : LeafData)
    (h : Hull) : TLeaf → List Iv → Bool
  | .inside, Y => tubeIn L.w Y
  | .excl j, Y =>
    let Z := absBox Bs h.cmin h.cmax Y
    emptyBox Z || exclOkG C N B es Z j
  | .fx j tg, Y => fexclOk Cd allowU N B (trackedLb L Y tg) tg (unitRow j)
  | .kx i tg, Y => fexclOk Cd allowU N B (trackedLb L Y tg) tg (L.C.getD i [])
  | .ux u tg, Y => fexclOk Cd allowU N B (trackedLb L Y tg) tg u
  | .fq j tg, Y => fexclQOk Cd allowU N B (trackedLb L Y tg) tg (unitRow j)
  | .kq i tg, Y => fexclQOk Cd allowU N B (trackedLb L Y tg) tg (L.C.getD i [])
  | .uq u tg, Y => fexclQOk Cd allowU N B (trackedLb L Y tg) tg u

/-- A shift tree's leaf on the absolute box `Z` of its `X` leaf, shift record `Ls` with hull `h`. -/
def sleafOk (N : Netlist n r nx) (B : Box) (es : List (EG C n r)) (recs : List LeafData)
    (extLo extHi : List (List Int)) (Z : List Iv) (Ls : LeafData) (h : Hull) :
    SLeaf → List Iv → Bool
  | .out, Y => emptyBox (absBox Z h.cmin h.cmax Y)
  | .ex a, Y =>
    (match a with | .inside => false | _ => true) && tleafOk C Cd allowU N B es Z Ls h a Y
  | .kx k i tg, Y =>
    match recs[k]? with
    | some L => tleafOk C Cd allowU N B es Z Ls h (.ux (L.C.getD i []) tg) Y
    | none => false
  | .kq k i tg, Y =>
    match recs[k]? with
    | some L => tleafOk C Cd allowU N B es Z Ls h (.uq (L.C.getD i []) tg) Y
    | none => false
  | .deleg k, Y =>
    match recs[k]? with
    | some L =>
      let Ld := diffLb n N.mosList.length Ls L
      let hd := centreHull B (leafTheta N B) Ld
      shapeOk N B Ld && wPosOk Ld &&
        rootIn (rootY (wext L.w (extLo.getD k [])) (wext L.w (extHi.getD k []))
          (hull3 N B L).cmin (hull3 N B L).cmax) hd.1 hd.2 Y
    | none => false

/-- The absolute tree's leaf (§14.15.5). -/
def aleafOk (N : Netlist n r nx) (B : Box) (es : List (EG C n r)) (recs : List LeafData)
    (extLo extHi : List (List Int)) :
    ALeaf → List Iv → Bool
  | .deleg k, Y =>
    match recs[k]? with
    | some L =>
      delegOk (hull3 N B L).cmin (hull3 N B L).cmax (wext L.w (extLo.getD k []))
        (wext L.w (extHi.getD k [])) Y
    | none => false
  | .excl j, Y => exclOkG C N B es Y j
  | .fx j tg, Y => fexclOk Cd allowU N B (absLb n (7 + nx) Y tg) tg (unitRow j)
  | .kx k i tg, Y =>
    match recs[k]? with
    | some L => fexclOk Cd allowU N B (absLb n (7 + nx) Y tg) tg (L.C.getD i [])
    | none => false
  | .ux u tg, Y => fexclOk Cd allowU N B (absLb n (7 + nx) Y tg) tg u
  | .fq j tg, Y => fexclQOk Cd allowU N B (absLb n (7 + nx) Y tg) tg (unitRow j)
  | .kq k i tg, Y =>
    match recs[k]? with
    | some L => fexclQOk Cd allowU N B (absLb n (7 + nx) Y tg) tg (L.C.getD i [])
    | none => false
  | .uq u tg, Y => fexclQOk Cd allowU N B (absLb n (7 + nx) Y tg) tg u
  | .shift c0 S t, Y =>
    let Ls := shiftLb n N.mosList.length c0 S
    shapeOk N B Ls && wPosOk Ls && thetaOk N B && netOk N B &&
      checkXT n (sleafOk C Cd allowU N B es recs extLo extHi Y Ls (hull3 N B Ls)) Parse.maxSplits t
        (rootZ Y (hull3 N B Ls).cmin (hull3 N B Ls).cmax)

/-- The default leaf data and tree (never read on a passing leaf). -/
def recAt3 (recs : List LeafData) (k : Nat) : LeafData := recs.getD k ⟨[], [], [], [], []⟩

def ttAt3 (tts : List (XT TLeaf)) (k : Nat) : XT TLeaf := tts.getD k (.leaf .inside)

/-- §14.15.6: one v3 parameter leaf. -/
def checkSLeaf3G (N : Netlist n r nx) (W : List (List Iv)) (Bs : List Iv) (B : Box)
    (d : PLeaf3) : Bool :=
  leafPre N B && d.recs.length == W.length && d.tts.length == W.length &&
    d.extLo.length == W.length && d.extHi.length == W.length &&
    (let es := prepG C N B (leafTheta N B)
     devsOkG C es &&
       (List.range W.length).all (fun k =>
         stateOk3 Cd N B (recAt3 d.recs k) (W.getD k []) &&
           checkXT n (tleafOk C Cd allowU N B es Bs (recAt3 d.recs k) (hull3 N B (recAt3 d.recs k)))
             Parse.maxSplits (ttAt3 d.tts k)
             (rootY (wext (recAt3 d.recs k).w (d.extLo.getD k []))
               (wext (recAt3 d.recs k).w (d.extHi.getD k [])) (hull3 N B (recAt3 d.recs k)).cmin
               (hull3 N B (recAt3 d.recs k)).cmax)) &&
       checkXT n (aleafOk C Cd allowU N B es d.recs d.extLo d.extHi) Parse.maxSplits d.atr Bs)

/-- The v3 parameter tree. -/
def checkSTree3G (N : Netlist n r nx) (W : List (List Iv)) (Bs : List Iv) :
    Nat → STree3 → Box → Bool
  | _, .leaf d, B => checkSLeaf3G C Cd allowU N W Bs B d
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkSTree3G N W Bs k lo (lowerBox B dim cut) &&
      checkSTree3G N W Bs k hi (upperBox B dim cut)

/-- **The generic v3 states check.** -/
def checkStates3G (N : Netlist n r nx) (R : Ranges nx) (B : List Interval)
    (W : List (List Interval)) (t : STree3) : Bool :=
  layoutOkS C N && layoutOk Cd N && States.structOk N R B W &&
    checkSTree3G C Cd allowU N (W.map fun w => w.map States.ivFix) (B.map States.ivFix)
      Parse.maxSplits t (rootBox R)

end Dev

namespace Parse

/-- `NS3`. -/
def magicStates3 : Tok := [78, 83, 51]

/-- An exclusion tag token: `0`–`2` a region, `3`–`5` a union, `7` row-local
(`6` is not a tag). -/
def xtagTok (t : Tok) : Option UTag :=
  match natTok t with
  | some 0 => some (.one .cutoff)
  | some 1 => some (.one .triode)
  | some 2 => some (.one .sat)
  | some 3 => some .u3
  | some 4 => some .u4
  | some 5 => some .u5
  | some 7 => some .rowLocal
  | _ => none

/-- `k` exclusion tags (collected in reverse in `acc`). -/
def takeXTags : Nat → List Tok → List UTag → Option (List UTag × List Tok)
  | 0, ts, acc => some (acc.reverse, ts)
  | _ + 1, [], _ => none
  | k + 1, t :: ts, acc =>
    match xtagTok t with
    | some g => takeXTags k ts (g :: acc)
    | none => none

/-- A split tree with a leaf parser, at most `k` more splits on the path. -/
def xtree {α : Type} (leafP : Tok → List Tok → Option (α × List Tok)) :
    Nat → List Tok → Option (XT α × List Tok)
  | _, [] => none
  | k, t :: ts =>
    if t == [83] then  -- "S"
      match k, ts with
      | k + 1, tn :: tc :: rest =>
        match natTok tn, intTok tc with
        | some i, some cut =>
          match xtree leafP k rest with
          | none => none
          | some (lo, rest) =>
            match xtree leafP k rest with
            | none => none
            | some (hi, rest) => some (.split i cut lo hi, rest)
        | _, _ => none
      | _, _ => none
    else
      match leafP t ts with
      | some (a, rest) => some (.leaf a, rest)
      | none => none

/-- A tracked tree's leaf: `I` | `E node` | `F node tag[nmos]` | `K row tag[nmos]` |
`U u[n] tag[nmos]`. -/
def tleafP (n nmos : Nat) (t : Tok) (ts : List Tok) : Option (TLeaf × List Tok) :=
  if t == [73] then some (.inside, ts)  -- "I"
  else if t == [85] || t == [85, 81] then  -- "U" | "UQ"
    match takeInts n ts [] with
    | some (u, rest) =>
      match takeXTags nmos rest [] with
      | some (tg, rest) => some (if t == [85] then .ux u tg else .uq u tg, rest)
      | none => none
    | none => none
  else
    match ts with
    | tn :: rest =>
      match natTok tn with
      | some i =>
        if t == [69] then some (.excl i, rest)  -- "E"
        else if t == [70] then  -- "F"
          match takeXTags nmos rest [] with
          | some (tg, rest) => some (.fx i tg, rest)
          | none => none
        else if t == [75] then  -- "K"
          match takeXTags nmos rest [] with
          | some (tg, rest) => some (.kx i tg, rest)
          | none => none
        else if t == [70, 81] then  -- "FQ"
          match takeXTags nmos rest [] with
          | some (tg, rest) => some (.fq i tg, rest)
          | none => none
        else if t == [75, 81] then  -- "KQ"
          match takeXTags nmos rest [] with
          | some (tg, rest) => some (.kq i tg, rest)
          | none => none
        else none
      | none => none
    | [] => none

/-- A shift tree's leaf: `O` | `D k` | `K k row tag[nmos]` | `KQ k row tag[nmos]` | a tracked
tree's `E`/`F`/`FQ`/`U`/`UQ` leaf (`I` and the tracked `K`/`KQ` are not shift leaves). -/
def sleafP (n nmos : Nat) (t : Tok) (ts : List Tok) : Option (SLeaf × List Tok) :=
  if t == [79] then some (.out, ts)  -- "O"
  else if t == [68] then  -- "D"
    match ts with
    | tk :: rest =>
      match natTok tk with
      | some k => some (.deleg k, rest)
      | none => none
    | [] => none
  else if t == [75] || t == [75, 81] then  -- "K" | "KQ"
    match ts with
    | tk :: tr :: rest =>
      match natTok tk, natTok tr with
      | some k, some row =>
        match takeXTags nmos rest [] with
        | some (tg, rest) => some (if t == [75] then .kx k row tg else .kq k row tg, rest)
        | none => none
      | _, _ => none
    | _ => none
  else if t == [73] then none  -- "I"
  else
    match tleafP n nmos t ts with
    | some (a, rest) => some (.ex a, rest)
    | none => none

/-- The absolute tree's leaf: `D k` | `E node` | `F node tag[nmos]` | `K k row tag[nmos]` |
`U u[n] tag[nmos]` | `X c0[n] S[n][m+1] stree` (a shift record and its shift tree). -/
def aleafP (n m nmos : Nat) (t : Tok) (ts : List Tok) : Option (ALeaf × List Tok) :=
  if t == [88] then  -- "X"
    match takeInts n ts [] with
    | none => none
    | some (c0, rest) =>
      match takeRows (m + 1) n rest [] with
      | none => none
      | some (S, rest) =>
        match xtree (sleafP n nmos) maxSplits rest with
        | some (st, rest) => some (.shift c0 S st, rest)
        | none => none
  else
  if t == [85] || t == [85, 81] then  -- "U" | "UQ"
    match takeInts n ts [] with
    | some (u, rest) =>
      match takeXTags nmos rest [] with
      | some (tg, rest) => some (if t == [85] then .ux u tg else .uq u tg, rest)
      | none => none
    | none => none
  else
  match ts with
  | tn :: rest =>
    match natTok tn with
    | some i =>
      if t == [68] then some (.deleg i, rest)  -- "D"
      else if t == [69] then some (.excl i, rest)  -- "E"
      else if t == [70] then  -- "F"
        match takeXTags nmos rest [] with
        | some (tg, rest) => some (.fx i tg, rest)
        | none => none
      else if t == [70, 81] then  -- "FQ"
        match takeXTags nmos rest [] with
        | some (tg, rest) => some (.fq i tg, rest)
        | none => none
      else if t == [75] || t == [75, 81] then  -- "K" | "KQ"
        match rest with
        | tr :: rest =>
          match natTok tr with
          | some row =>
            match takeXTags nmos rest [] with
            | some (tg, rest) => some (if t == [75] then .kx i row tg else .kq i row tg, rest)
            | none => none
          | none => none
        | [] => none
      else none
    | none => none
  | [] => none

/-- `k` state leaves (collected in reverse in `acc`). -/
def leaves3 (n m nmos : Nat) : Nat → List Tok → List (LeafData × List Int × List Int) →
    Option (List (LeafData × List Int × List Int) × List Tok)
  | 0, ts, acc => some (acc.reverse, ts)
  | k + 1, ts, acc =>
    match leaf n m nmos ts with
    | some (d, rest) =>
      match takeInts n rest [] with
      | some (el, rest) =>
        match takeInts n rest [] with
        | some (eh, rest) => leaves3 n m nmos k rest ((d, el, eh) :: acc)
        | none => none
      | none => none
    | none => none

/-- `k` tracked trees (collected in reverse in `acc`). -/
def ttrees3 (n nmos : Nat) : Nat → List Tok → List (XT TLeaf) →
    Option (List (XT TLeaf) × List Tok)
  | 0, ts, acc => some (acc.reverse, ts)
  | k + 1, ts, acc =>
    match xtree (tleafP n nmos) maxSplits ts with
    | some (t, rest) => ttrees3 n nmos k rest (t :: acc)
    | none => none

/-- A v3 parameter tree in prefix order: `S dim cut t t` | `P rec[K] ttree[K] atree`. -/
def stree3 (n m nmos K : Nat) : Nat → List Tok → Option (STree3 × List Tok)
  | _, [] => none
  | k, t :: ts =>
    if t == [80] then  -- "P"
      match leaves3 n m nmos K ts [] with
      | none => none
      | some (recs, rest) =>
        match ttrees3 n nmos K rest [] with
        | none => none
        | some (tts, rest) =>
          match xtree (aleafP n m nmos) maxSplits rest with
          | some (a, rest) => some (.leaf ⟨recs.map (·.1), recs.map (·.2.1), recs.map (·.2.2), tts, a⟩, rest)
          | none => none
    else if t == [83] then  -- "S"
      match k, ts with
      | k + 1, td :: tc :: rest =>
        match natTok td, intTok tc with
        | some dim, some cut =>
          match stree3 n m nmos K k rest with
          | none => none
          | some (lo, rest) =>
            match stree3 n m nmos K k rest with
            | none => none
            | some (hi, rest) => some (.split dim cut lo hi, rest)
        | _, _ => none
      | _, _ => none
    else none

end Parse

/-- Parse the UTF-8 bytes of a v3 states certificate (§14.15.7). -/
def parseSBytes3 (bs : List UInt8) : Option STree3 :=
  match Parse.tokenize bs [] [] with
  | magic :: tn :: tm :: tnm :: tK :: rest =>
    if magic == Parse.magicStates3 then
      match Parse.natTok tn, Parse.natTok tm, Parse.natTok tnm, Parse.natTok tK with
      | some n, some m, some nmos, some K =>
        match Parse.stree3 n m nmos K Parse.maxSplits rest with
        | some (t, []) => some t
        | _ => none
      | _, _, _, _ => none
    else none
  | _ => none

/-- Parse a v3 states certificate. -/
def parseSCert3 (s : String) : Option STree3 := parseSBytes3 s.toByteArray.data.toList

/-- The generic v3 certificate check (`NS3`). -/
def Dev.checkSCert3G (C : Dev.DevCheckS) (Cd : DevCheck) (allowU : Bool) {n r nx : Nat}
    (N : Netlist n r nx) (R : Ranges nx) (B : List Interval) (W : List (List Interval))
    (s : String) : Bool :=
  match parseSCert3 s with
  | some t => Dev.checkStates3G C Cd allowU N R B W t
  | none => false

end NetCheck
