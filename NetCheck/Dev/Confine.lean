import NetCheck.Dev.States3
import NetCheck.Dev.Level1T

/-!
# Confinement check over a device record

`NetCheck.Dev.checkCCertG C Cd allowU N R B Rg s`: no DC solution lies in the search box `B`
outside the region `Rg ⊆ B`, over the whole range `R`. A parameter tree (as in §14.15) whose
leaves each carry one node tree over the search box, with leaves
* `R`: the leaf box lies in the region;
* the exclusion leaves of the v3 absolute tree: `E j`, `F j tg`, `U u tg`, `FQ j tg`, `UQ u tg`
  (union tags `3`–`5` only under `allowU`).
There are no state records, so no `D k`, `K k row`, `KQ k row`.

Text (`NCF`): `NCF n nmos ptree`, `ptree := S dim cut ptree ptree | P ntree`,
`ntree := S node cut ntree ntree | R | E j | F j xtag[nmos] | U u[n] xtag[nmos] |
FQ j xtag[nmos] | UQ u[n] xtag[nmos]`.
-/

namespace NetCheck

open States States3

/-- A leaf of a confinement node tree: inside the region, or an exclusion leaf of the v3
absolute tree. -/
inductive CLeaf where
  | inside
  | ex (a : ALeaf)
  deriving Repr

/-- A confinement parameter tree: splits of the parameter box, leaves carrying a node tree. -/
inductive CTree where
  | split (dim : Nat) (cut : Int) (lo hi : CTree)
  | leaf (t : XT CLeaf)
  deriving Repr

namespace Dev

variable {n r nx : Nat}

variable (C : DevCheckS) (Cd : DevCheck) (allowU : Bool)

/-- `RgL_i ≤ YL_i` and `YH_i ≤ RgH_i` for every `i` (tag `R`). -/
def confInOk : List Iv → List Iv → Bool
  | g :: gs, y :: ys => decide (g.1 ≤ y.1) && decide (y.2 ≤ g.2) && confInOk gs ys
  | [], [] => true
  | _, _ => false

/-- A confinement leaf: `R` against the region `Rg`, an exclusion leaf as in the absolute tree
with no state records. -/
def cleafOk (N : Netlist n r nx) (B : Box) (es : List (EG C n r)) (Rg : List Iv) :
    CLeaf → List Iv → Bool
  | .inside, Y => confInOk Rg Y
  | .ex a, Y => aleafOk C Cd allowU N B es [] [] [] a Y

/-- One parameter leaf: the §14.7 leaf preconditions, the device rows, the node tree over the
search box `Bs`. -/
def checkCLeafG (N : Netlist n r nx) (Rg Bs : List Iv) (B : Box) (t : XT CLeaf) : Bool :=
  leafPre N B &&
    (let es := prepG C N B (leafTheta N B)
     devsOkG C es && checkXT n (cleafOk C Cd allowU N B es Rg) Parse.maxSplits t Bs)

/-- The parameter tree. -/
def checkCTreeG (N : Netlist n r nx) (Rg Bs : List Iv) : Nat → CTree → Box → Bool
  | _, .leaf t, B => checkCLeafG C Cd allowU N Rg Bs B t
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkCTreeG N Rg Bs k lo (lowerBox B dim cut) &&
      checkCTreeG N Rg Bs k hi (upperBox B dim cut)

/-- The region is well formed (`lo ≤ hi` at every node) and differs from the search box at some
node. -/
def confRgOk (B Rg : List Interval) : Bool :=
  Rg.all (fun I => decide (I.lo ≤ I.hi)) && (Rg.zip B).any (fun q => q.1 != q.2)

/-- **The generic confinement check.** The structure checks of the states check with the region
as the only window (so `Rg ⊆ B`, both of length `n` and exact at scale `D`), `confRgOk`, then
the parameter tree. -/
def checkConfG (N : Netlist n r nx) (R : Ranges nx) (B Rg : List Interval) (t : CTree) : Bool :=
  layoutOkS C N && layoutOk Cd N && States.structOk N R B [Rg] && confRgOk B Rg &&
    checkCTreeG C Cd allowU N (Rg.map States.ivFix) (B.map States.ivFix) Parse.maxSplits t
      (rootBox R)

end Dev

namespace Parse

/-- `NCF`. -/
def magicConf : Tok := [78, 67, 70]

/-- A confinement leaf: `R`, or an absolute-tree leaf other than `D`, `K`, `KQ`, `X`. -/
def cleafP (n nmos : Nat) (t : Tok) (ts : List Tok) : Option (CLeaf × List Tok) :=
  if t == [82] then some (.inside, ts)  -- "R"
  else if t == [68] || t == [75] || t == [75, 81] || t == [88] then none
    -- "D", "K", "KQ": no records; "X": no shift trees in `NCF`
  else
    match aleafP n 0 nmos t ts with
    | some (a, rest) => some (.ex a, rest)
    | none => none

/-- A confinement parameter tree in prefix order: `S dim cut t t` | `P ntree`. -/
def ctree (n nmos : Nat) : Nat → List Tok → Option (CTree × List Tok)
  | _, [] => none
  | k, t :: ts =>
    if t == [80] then  -- "P"
      match xtree (cleafP n nmos) maxSplits ts with
      | some (a, rest) => some (.leaf a, rest)
      | none => none
    else if t == [83] then  -- "S"
      match k, ts with
      | k + 1, td :: tc :: rest =>
        match natTok td, intTok tc with
        | some dim, some cut =>
          match ctree n nmos k rest with
          | none => none
          | some (lo, rest) =>
            match ctree n nmos k rest with
            | none => none
            | some (hi, rest) => some (.split dim cut lo hi, rest)
        | _, _ => none
      | _, _ => none
    else none

end Parse

/-- Parse the UTF-8 bytes of a confinement certificate. -/
def parseCBytes (bs : List UInt8) : Option CTree :=
  match Parse.tokenize bs [] [] with
  | magic :: tn :: tnm :: rest =>
    if magic == Parse.magicConf then
      match Parse.natTok tn, Parse.natTok tnm with
      | some n, some nmos =>
        match Parse.ctree n nmos Parse.maxSplits rest with
        | some (t, []) => some t
        | _ => none
      | _, _ => none
    else none
  | _ => none

/-- Parse a confinement certificate. -/
def parseCCert (s : String) : Option CTree := parseCBytes s.toByteArray.data.toList

/-- The generic confinement certificate check (`NCF`); a text that does not parse fails. -/
def Dev.checkCCertG (C : Dev.DevCheckS) (Cd : DevCheck) (allowU : Bool) {n r nx : Nat}
    (N : Netlist n r nx) (R : Ranges nx) (B Rg : List Interval) (s : String) : Bool :=
  match parseCCert s with
  | some t => Dev.checkConfG C Cd allowU N R B Rg t
  | none => false

/-- The confinement check on the reference model (level-1 MOS with temperature), union tags
allowed. -/
def checkCCert {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (B Rg : List Interval)
    (s : String) : Bool :=
  Dev.checkCCertG Dev.level1tS Dev.level1t true N R B Rg s

end NetCheck
