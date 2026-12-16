import NetCheck.Dev.States3
import NetCheck.Dev.Level1T

/-!
# The v3 states check in shards (spec §14.15.8)

For certificates too large for one `native_decide` evaluation: the parameter tree's top part (the
**skeleton**, splits only) is checked once, and every skeleton leaf (a **shard**: a v3 parameter
subtree with its records and node trees, in `NS3` text) is checked as its own fact on its own
parameter box.

* Skeleton text `NSS sk`, `sk := S dim cut sk sk | Z` (`Z`: a shard). `checkSSkel3G`: the
  pre-tree checks of `checkStates3G` (layout, `structOk N R B W`), then the splits from
  `rootBox R` (`splitOk`), and the boxes of the `Z` leaves in prefix order equal `pbs`.
* Shard `k`: `checkSShardAt3G … pbs k s`: `s` parses as `NS3` and its parameter tree passes
  `checkSTree3G` on the box `pbs[k]`.
* `checkSShards3G … skel pbs ss`: the skeleton, every shard in order (`shardsFrom3`), and as many
  shards as boxes. `JoinStates3` rebuilds it from separate facts without evaluation.

A module states one `skchecked` and one `schecked_k` per shard (in separate files when they do
not fit in one process), joins them with `JoinStates3.shards`/`cons`/`nil`, and applies
`NetSound.States.checkSShards3_sound`.
-/

namespace NetCheck

open States States3

/-- A skeleton: parameter splits whose leaves are shards. -/
inductive PSkel where
  | split (dim : Nat) (cut : Int) (lo hi : PSkel)
  | shard
  deriving Repr

/-- The boxes of the skeleton's shards in prefix order, after `splitOk` at every split; `none`
on a failed split or exhausted fuel. -/
def skelBoxes : Nat → PSkel → Box → Option (List Box)
  | _, .shard, B => some [B]
  | 0, .split _ _ _ _, _ => none
  | k + 1, .split dim cut lo hi, B =>
    if splitOk B dim cut then
      match skelBoxes k lo (lowerBox B dim cut), skelBoxes k hi (upperBox B dim cut) with
      | some a, some b => some (a ++ b)
      | _, _ => none
    else none

namespace Dev

variable {n r nx : Nat}

variable (C : DevCheckS) (Cd : DevCheck) (allowU : Bool)

/-- The skeleton check: the pre-tree checks of `checkStates3G`, then the skeleton's boxes. -/
def checkSSkel3G (N : Netlist n r nx) (R : Ranges nx) (B : List Interval)
    (W : List (List Interval)) (sk : PSkel) (pbs : List Box) : Bool :=
  layoutOkS C N && layoutOk Cd N && States.structOk N R B W &&
    skelBoxes Parse.maxSplits sk (rootBox R) == some pbs

/-- Shard `k`: an `NS3` parameter subtree checked on the box `pbs[k]`. -/
def checkSShardAt3G (N : Netlist n r nx) (B : List Interval) (W : List (List Interval))
    (pbs : List Box) (k : Nat) (s : String) : Bool :=
  match parseSCert3 s with
  | some t => checkSTree3G C Cd allowU N (W.map fun w => w.map States.ivFix) (B.map States.ivFix)
      Parse.maxSplits t (pbs.getD k [])
  | none => false

/-- Shards `k, k+1, …` in order. -/
def shardsFrom3 (N : Netlist n r nx) (B : List Interval) (W : List (List Interval))
    (pbs : List Box) : Nat → List String → Bool
  | _, [] => true
  | k, s :: ss => checkSShardAt3G C Cd allowU N B W pbs k s && shardsFrom3 N B W pbs (k + 1) ss

end Dev

namespace Parse

/-- `NSS`. -/
def magicSkel3 : Tok := [78, 83, 83]

/-- A skeleton in prefix order: `S dim cut sk sk` | `Z`. -/
def pskel : Nat → List Tok → Option (PSkel × List Tok)
  | _, [] => none
  | k, t :: ts =>
    if t == [90] then some (.shard, ts)  -- "Z"
    else if t == [83] then  -- "S"
      match k, ts with
      | k + 1, td :: tc :: rest =>
        match natTok td, intTok tc with
        | some dim, some cut =>
          match pskel k rest with
          | none => none
          | some (lo, rest) =>
            match pskel k rest with
            | none => none
            | some (hi, rest) => some (.split dim cut lo hi, rest)
        | _, _ => none
      | _, _ => none
    else none

end Parse

/-- Parse a skeleton text `NSS sk`. -/
def parseSSkel3 (s : String) : Option PSkel :=
  match Parse.tokenize s.toByteArray.data.toList [] [] with
  | magic :: rest =>
    if magic == Parse.magicSkel3 then
      match Parse.pskel Parse.maxSplits rest with
      | some (t, []) => some t
      | _ => none
    else none
  | _ => none

/-- **The sharded v3 states check**: the skeleton, every shard, one shard per box. -/
def Dev.checkSShards3G (C : Dev.DevCheckS) (Cd : DevCheck) (allowU : Bool) {n r nx : Nat}
    (N : Netlist n r nx) (R : Ranges nx) (B : List Interval) (W : List (List Interval))
    (skel : String) (pbs : List Box) (ss : List String) : Bool :=
  (match parseSSkel3 skel with
   | some sk => Dev.checkSSkel3G C Cd N R B W sk pbs
   | none => false) &&
    ss.length == pbs.length && Dev.shardsFrom3 C Cd allowU N B W pbs 0 ss

/-- The reference-model instances (level-1 MOS with temperature, union tags allowed). -/
def checkSSkel3 {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (B : List Interval)
    (W : List (List Interval)) (skel : String) (pbs : List Box) : Bool :=
  match parseSSkel3 skel with
  | some sk => Dev.checkSSkel3G NetCheck.Dev.level1tS NetCheck.Dev.level1t N R B W sk pbs
  | none => false

def checkSShardAt3 {n r nx : Nat} (N : Netlist n r nx) (B : List Interval)
    (W : List (List Interval)) (pbs : List Box) (k : Nat) (s : String) : Bool :=
  Dev.checkSShardAt3G NetCheck.Dev.level1tS NetCheck.Dev.level1t true N B W pbs k s

def checkSShards3 {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (B : List Interval)
    (W : List (List Interval)) (skel : String) (pbs : List Box) (ss : List String) : Bool :=
  Dev.checkSShards3G NetCheck.Dev.level1tS NetCheck.Dev.level1t true N R B W skel pbs ss

/-! ## Joining separate facts (no evaluation) -/

namespace JoinStates3

variable {n r nx : Nat} {N : Netlist n r nx} {R : Ranges nx} {B : List Interval}
  {W : List (List Interval)} {skel : String} {pbs : List Box}

theorem nil {k : Nat} : Dev.shardsFrom3 NetCheck.Dev.level1tS NetCheck.Dev.level1t true N B W pbs k [] = true := rfl

theorem cons {k : Nat} {s : String} {ss : List String} (h : checkSShardAt3 N B W pbs k s = true)
    (h' : Dev.shardsFrom3 NetCheck.Dev.level1tS NetCheck.Dev.level1t true N B W pbs (k + 1) ss = true) :
    Dev.shardsFrom3 NetCheck.Dev.level1tS NetCheck.Dev.level1t true N B W pbs k (s :: ss) = true := by
  simp only [Dev.shardsFrom3, Bool.and_eq_true]
  exact ⟨h, h'⟩

theorem shards {ss : List String} (hsk : checkSSkel3 N R B W skel pbs = true)
    (hlen : (ss.length == pbs.length) = true)
    (hs : Dev.shardsFrom3 NetCheck.Dev.level1tS NetCheck.Dev.level1t true N B W pbs 0 ss = true) :
    checkSShards3 N R B W skel pbs ss = true := by
  unfold checkSShards3 Dev.checkSShards3G
  unfold checkSSkel3 at hsk
  simp only [Bool.and_eq_true]
  exact ⟨⟨hsk, hlen⟩, hs⟩

end JoinStates3

end NetCheck
