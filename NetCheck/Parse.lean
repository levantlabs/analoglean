import NetCheck.Data

/-!
# Netlist checker: certificate text parser

`parseCert` reads the "Lean certificate text format" of `docs/net-checker-spec.md` §8.1 (the
certificate tree of §8 as whitespace-separated tokens; writer `gen/net/vectors.py`
`to_lean_text`, reference decoder `parse_lean_text`):

    cert := "NC1" n m nmos tree
    tree := "S" dim cut tree tree
          | "L" c0[n] S[n × (m+1)] C[n × n] w[n] tag[nmos]

Integers are decimal tokens `-?(0|[1-9][0-9]*)` of at most 40 digits (`n`, `m`, `nmos`, `dim`
and the region tags without a sign); tags are `0` cutoff, `1` triode, `2` sat; whitespace is
space, tab, line feed and carriage return. Any other input (a non-digit character, a wrong
count, trailing data, an empty string, more than 200 splits on one root-to-leaf path) gives
`none`.

The parser reads the string's UTF-8 bytes (`String.toByteArray`), not its characters: the
format is ASCII, every byte of a multi-byte character is neither whitespace nor a digit, so a
non-ASCII character makes its token invalid exactly as a character-level reader would.

Cost. Outside the kernel parsing is fast (interpreted: a 4.2 MB string of 320,000 tokens in
3.7 s including start-up). In the kernel a `String` literal is expensive, because the kernel
re-encodes it from a character list (measured with `decide +kernel` on true statements,
including 0.55 s start-up): 400 random characters cost 2.3 s and 1.1 GB through the bytes and
8.9 s and 3.1 GB through `String.toList`; one leaf of ota5_unity's shape (1,236 characters)
costs 26 s and 6.7 GB, against 1.6 s and 0.8 GB when the same bytes are decoded from a `Nat`
literal and given to `parseBytes`; growth is superlinear and a literal of about 13,000
characters hits the kernel's recursion limit. Kernel evaluation should therefore use short
strings, or `parseBytes` on bytes produced another way.

Every function is structurally recursive; the token and integer passes use accumulators.
-/

namespace NetCheck

namespace Parse

/-- A token: its bytes. -/
abbrev Tok := List UInt8

/-- Space, tab, line feed, carriage return. -/
def isWs (c : UInt8) : Bool :=
  let k := c.toNat
  k == 32 || k == 9 || k == 10 || k == 13

/-- Flush the current token (bytes in reverse) onto the reversed token list. -/
def flush (cur : Tok) (acc : List Tok) : List Tok :=
  match cur with
  | [] => acc
  | _ => cur.reverse :: acc

/-- Split into maximal runs of non-whitespace bytes. `cur` holds the current token in
reverse, `acc` the finished tokens in reverse. -/
def tokenize : List UInt8 → Tok → List Tok → List Tok
  | [], cur, acc => (flush cur acc).reverse
  | c :: cs, cur, acc =>
    if isWs c then tokenize cs [] (flush cur acc) else tokenize cs (c :: cur) acc

/-- Value of a run of ASCII digits, accumulated onto `acc`; `none` on any other byte. -/
def digits : Tok → Nat → Option Nat
  | [], acc => some acc
  | c :: cs, acc =>
    let k := c.toNat
    if 48 ≤ k && k ≤ 57 then digits cs (acc * 10 + (k - 48)) else none

/-- At most this many digits per number (the reader limit of spec §8). -/
def maxDigits : Nat := 40

/-- At most this many splits on one root-to-leaf path (the reader limit of spec §8). -/
def maxSplits : Nat := 200

/-- A token `0|[1-9][0-9]*` of at most `maxDigits` digits as a natural number. -/
def natTok (t : Tok) : Option Nat :=
  if maxDigits < t.length then none else
  match t with
  | [] => none
  | c :: cs =>
    if c.toNat == 48 then (match cs with | [] => some 0 | _ => none) else digits (c :: cs) 0

/-- A token `-?(0|[1-9][0-9]*)` as an integer. -/
def intTok : Tok → Option Int
  | [] => none
  | c :: cs =>
    if c.toNat == 45 then
      match natTok cs with
      | some v => some (-(v : Int))
      | none => none
    else
      match natTok (c :: cs) with
      | some v => some (v : Int)
      | none => none

/-- A region tag token. -/
def regionTok (t : Tok) : Option Region :=
  match natTok t with
  | some 0 => some .cutoff
  | some 1 => some .triode
  | some 2 => some .sat
  | _ => none

/-- `k` integers (collected in reverse in `acc`) and the remaining tokens. -/
def takeInts : Nat → List Tok → List Int → Option (List Int × List Tok)
  | 0, ts, acc => some (acc.reverse, ts)
  | _ + 1, [], _ => none
  | k + 1, t :: ts, acc =>
    match intTok t with
    | some v => takeInts k ts (v :: acc)
    | none => none

/-- `rows` rows of `cols` integers each. -/
def takeRows (cols : Nat) : Nat → List Tok → List (List Int) → Option (List (List Int) × List Tok)
  | 0, ts, acc => some (acc.reverse, ts)
  | k + 1, ts, acc =>
    match takeInts cols ts [] with
    | some (row, rest) => takeRows cols k rest (row :: acc)
    | none => none

/-- `k` region tags. -/
def takeTags : Nat → List Tok → List Region → Option (List Region × List Tok)
  | 0, ts, acc => some (acc.reverse, ts)
  | _ + 1, [], _ => none
  | k + 1, t :: ts, acc =>
    match regionTok t with
    | some g => takeTags k ts (g :: acc)
    | none => none

/-- The body of a leaf (after its `L`). -/
def leaf (n m nmos : Nat) (ts : List Tok) : Option (LeafData × List Tok) :=
  match takeInts n ts [] with
  | none => none
  | some (c0, ts) =>
  match takeRows (m + 1) n ts [] with
  | none => none
  | some (S, ts) =>
  match takeRows n n ts [] with
  | none => none
  | some (C, ts) =>
  match takeInts n ts [] with
  | none => none
  | some (w, ts) =>
  match takeTags nmos ts [] with
  | none => none
  | some (regions, ts) => some (⟨c0, S, C, w, regions⟩, ts)

/-- One tree in prefix order and the remaining tokens. The first argument is the number of
splits still allowed on the path (structural: a split recurses with one less, a leaf does not
recurse); a split beyond it makes the parse fail. -/
def tree (n m nmos : Nat) : Nat → List Tok → Option (Tree × List Tok)
  | _, [] => none
  | k, t :: ts =>
    if t == [76] then  -- "L"
      match leaf n m nmos ts with
      | some (d, rest) => some (.leaf d, rest)
      | none => none
    else if t == [83] then  -- "S"
      match k, ts with
      | k + 1, td :: tc :: rest =>
        match natTok td, intTok tc with
        | some dim, some cut =>
          match tree n m nmos k rest with
          | none => none
          | some (lo, rest) =>
            match tree n m nmos k rest with
            | none => none
            | some (hi, rest) => some (.split dim cut lo hi, rest)
        | _, _ => none
      | _, _ => none
    else none

end Parse

/-- Parse the UTF-8 bytes of a certificate in the Lean text format (spec §8.1); `none` on
any malformed input. -/
def parseBytes (bs : List UInt8) : Option Tree :=
  match Parse.tokenize bs [] [] with
  | magic :: tn :: tm :: tk :: rest =>
    if magic == [78, 67, 49] then  -- "NC1"
      match Parse.natTok tn, Parse.natTok tm, Parse.natTok tk with
      | some n, some m, some nmos =>
        match Parse.tree n m nmos Parse.maxSplits rest with
        | some (t, []) => some t
        | _ => none
      | _, _, _ => none
    else none
  | _ => none

/-- Parse a certificate in the Lean text format (spec §8.1); `none` on any malformed input. -/
def parseCert (s : String) : Option Tree := parseBytes s.toByteArray.data.toList

/-! ## Gain certificates (spec §8.4)

    gcert := "NC2" n m nmos gtree
    gtree := "S" dim cut gtree gtree
           | "L" c0[n] S[n × (m+1)] C[n × n] w[n] tag[nmos] Cg[n × n] xg[n] wg[n]

Tokens, numbers and limits as for `parseCert`; `wg > 0` is the checker's business. -/

namespace Parse

/-- The magic token of a gain certificate, `NC2`. -/
def magicGain : Tok := [78, 67, 50]

/-- The gain data of a leaf (after its region tags): `Cg` row by row, `xg`, `wg`. -/
def gainData (n : Nat) (ts : List Tok) : Option (GainData × List Tok) :=
  match takeRows n n ts [] with
  | none => none
  | some (C, ts) =>
  match takeInts n ts [] with
  | none => none
  | some (x, ts) =>
  match takeInts n ts [] with
  | none => none
  | some (w, ts) => some (⟨C, x, w⟩, ts)

/-- One gain tree in prefix order and the remaining tokens (as `tree`). -/
def gtree (n m nmos : Nat) : Nat → List Tok → Option (GTree × List Tok)
  | _, [] => none
  | k, t :: ts =>
    if t == [76] then  -- "L"
      match leaf n m nmos ts with
      | none => none
      | some (d, rest) =>
        match gainData n rest with
        | some (g, rest) => some (.leaf d g, rest)
        | none => none
    else if t == [83] then  -- "S"
      match k, ts with
      | k + 1, td :: tc :: rest =>
        match natTok td, intTok tc with
        | some dim, some cut =>
          match gtree n m nmos k rest with
          | none => none
          | some (lo, rest) =>
            match gtree n m nmos k rest with
            | none => none
            | some (hi, rest) => some (.split dim cut lo hi, rest)
        | _, _ => none
      | _, _ => none
    else none

end Parse

/-- Parse the UTF-8 bytes of a gain certificate (spec §8.4); `none` on any malformed input,
including DC certificate text (`NC1`). -/
def parseGBytes (bs : List UInt8) : Option GTree :=
  match Parse.tokenize bs [] [] with
  | magic :: tn :: tm :: tk :: rest =>
    if magic == Parse.magicGain then
      match Parse.natTok tn, Parse.natTok tm, Parse.natTok tk with
      | some n, some m, some nmos =>
        match Parse.gtree n m nmos Parse.maxSplits rest with
        | some (t, []) => some t
        | _ => none
      | _, _, _ => none
    else none
  | _ => none

/-- Parse a gain certificate in the Lean text format (spec §8.4); `none` on any malformed
input. -/
def parseGCert (s : String) : Option GTree := parseGBytes s.toByteArray.data.toList

/-! ## Forced certificates (spec §12, text `NC3`)

    fcert := "NC3" n m nmos gtree       (gtree as for `NC2`) -/

/-- The magic token of a forced certificate, `NC3`. -/
def Parse.magicForced : Parse.Tok := [78, 67, 51]

/-- Parse the UTF-8 bytes of a forced certificate (`NC3`); `none` on any malformed input,
including DC (`NC1`) and gain (`NC2`) text. -/
def parseFBytes (bs : List UInt8) : Option GTree :=
  match Parse.tokenize bs [] [] with
  | magic :: tn :: tm :: tk :: rest =>
    if magic == Parse.magicForced then
      match Parse.natTok tn, Parse.natTok tm, Parse.natTok tk with
      | some n, some m, some nmos =>
        match Parse.gtree n m nmos Parse.maxSplits rest with
        | some (t, []) => some t
        | _ => none
      | _, _, _ => none
    else none
  | _ => none

/-- Parse a forced certificate in the Lean text format (`NC3`); `none` on any malformed
input. -/
def parseFCert (s : String) : Option GTree := parseFBytes s.toByteArray.data.toList

end NetCheck
