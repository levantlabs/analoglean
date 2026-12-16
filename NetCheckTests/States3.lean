/-
States v3 (docs/net-checker-spec.md §14.15): hand-written parser and fail-closed cases for
`NetCheck.parseSCert3`, `NetCheck.Dev.fexclOk` and `NetCheck.Dev.fexclQOk`. Generated conformance
vectors (Python reference `gen/net/states_v3.py`): `NetCheckTests/States3V.lean`. Evaluated with
`native_decide`.
-/
import NetCheck.Dev.States3
import NetCheck.Dev.Level1T

namespace NetCheckTests.States3

open NetCheck

/-! ## `NS3` parser -/

/-- One state, no MOS: record `c0 S C w extLo extHi`, tracked tree `I`, absolute tree `D 0`. -/
def tMin : String := "NS3 1 0 0 1 P 5 0 1 2 3 4 I D 0"
example : (parseSCert3 tMin).isSome = true := by native_decide

/-- One MOS: record tag `1`, a tracked `F` leaf with union tag `3`, then `D 0`. -/
def tUnion : String := "NS3 1 0 1 1 P 5 0 1 2 1 3 4 F 0 3 D 0"
example : (parseSCert3 tUnion).isSome = true := by native_decide

/-- An explicit row: tracked `U u[1] xtag[1]`. -/
def tRow : String := "NS3 1 0 1 1 P 5 0 1 2 1 3 4 U -7 5 D 0"
example : (parseSCert3 tRow).isSome = true := by native_decide

/-- Absolute tree `K k row xtag` and a split. -/
def tAbsK : String := "NS3 1 0 1 1 P 5 0 1 2 1 3 4 I S 0 10 K 0 0 2 E 0"
example : (parseSCert3 tAbsK).isSome = true := by native_decide

/-- Exclusion tag `6` and tags above `7` do not parse; tag `7` (row-local) does. -/
def tXtag6 : String := "NS3 1 0 1 1 P 5 0 1 2 1 3 4 F 0 6 D 0"
example : (parseSCert3 tXtag6).isSome = false := by native_decide
example : (parseSCert3 "NS3 1 0 1 1 P 5 0 1 2 1 3 4 F 0 8 D 0").isSome = false := by
  native_decide
example : (parseSCert3 "NS3 1 0 1 1 P 5 0 1 2 1 3 4 F 0 7 D 0").isSome = true := by
  native_decide

/-- A union tag in a record (records take `0`–`2`) does not parse. -/
def tRecTag3 : String := "NS3 1 0 1 1 P 5 0 1 2 3 3 4 I D 0"
example : (parseSCert3 tRecTag3).isSome = false := by native_decide

/-- A record with one margin list (the pre-`extLo` layout) does not parse. -/
def tOneExt : String := "NS3 1 0 0 1 P 5 0 1 2 3 I D 0"
example : (parseSCert3 tOneExt).isSome = false := by native_decide

/-- Wrong magic, trailing token, truncated record. -/
def tMagic : String := "NS2 1 0 0 1 P 5 0 1 2 3 4 I D 0"
def tTrailing : String := "NS3 1 0 0 1 P 5 0 1 2 3 4 I D 0 7"
def tTruncated : String := "NS3 1 0 0 1 P 5 0 1 2"
example : (parseSCert3 tMagic).isSome = false := by native_decide
example : (parseSCert3 tTrailing).isSome = false := by native_decide
example : (parseSCert3 tTruncated).isSome = false := by native_decide

/-- Quadratic row tags (`fexclQOk`): tracked `FQ`, `KQ`, `UQ`; absolute `FQ`, `KQ k row`, `UQ`. -/
def tQT : String := "NS3 1 0 1 1 P 5 0 1 2 1 3 4 S 0 10 FQ 0 3 S 0 20 KQ 0 4 UQ -7 5 D 0"
def tQA : String := "NS3 1 0 1 1 P 5 0 1 2 1 3 4 I S 0 10 FQ 0 1 S 0 20 KQ 0 0 2 UQ 3 0"
example : (parseSCert3 tQT).isSome = true := by native_decide
example : (parseSCert3 tQA).isSome = true := by native_decide

/-- `KQ` in the tracked tree takes no state index; in the absolute tree it does. -/
def tQKShort : String := "NS3 1 0 1 1 P 5 0 1 2 1 3 4 I KQ 0 2 D 0"
example : (parseSCert3 tQKShort).isSome = false := by native_decide

/-- Unknown leaf tokens, and `FQ` with an exclusion tag above `5`, do not parse. -/
def tQBad : String := "NS3 1 0 1 1 P 5 0 1 2 1 3 4 QF 0 3 D 0"
def tQX6 : String := "NS3 1 0 1 1 P 5 0 1 2 1 3 4 FQ 0 6 D 0"
def tQD : String := "NS3 1 0 1 1 P 5 0 1 2 1 3 4 I DQ 0"
example : (parseSCert3 tQBad).isSome = false := by native_decide
example : (parseSCert3 tQX6).isSome = false := by native_decide
example : (parseSCert3 tQD).isSome = false := by native_decide

/-! ## Union tags: combinations, fail-closed -/

example : combos [.u3, .u5] =
    [[.triode, .cutoff], [.triode, .triode], [.triode, .sat],
     [.sat, .cutoff], [.sat, .triode], [.sat, .sat]] := by native_decide

def net1 : Netlist 1 1 0 where
  nodeNames := ["X"]
  rails := [⟨"vdd", "vdd", (.const (9 / 5 : Rat))⟩]
  techN := ⟨(.const (2 / 25 : Rat)), (1 / 1000 : Rat)⟩
  techP := ⟨(.const (1 / 10 : Rat)), (1 / 1000 : Rat)⟩
  T0 := (6003 / 20 : Rat)
  elems := [
    .mos "M1" .level1t .n (.free 0) (.free 0) .gnd .gnd (1 / 1 : Rat) (1 / 1 : Rat),
    .res "R1" (.rail 0) (.free 0) (1 / 100 : Rat)]

def lb1 : LeafData := ⟨[1000000000000], [[0, 0, 0, 0, 0, 0, 0, 0]], [[1000000000000]],
  [1000000000], [.sat]⟩

/-- With `allowU = false` a union tag fails before any arithmetic. -/
example : Dev.fexclOk Dev.level1t false net1 [] lb1 [.u3] [1000000000000] = false := by
  native_decide

/-- The quadratic row test is fail-closed in the same way. -/
example : Dev.fexclQOk Dev.level1t false net1 [] lb1 [.u3] [1000000000000] = false := by
  native_decide

/-- A parameter box (the first seven parameters of the `Dev` tests' `box0`). -/
def box7 : Box := [(270000000000000, 300000000000000), (400000000000, 450000000000),
  (150000000000, 200000000000), (63000000000000, 77000000000000), (500000000000, 550000000000),
  (150000000000, 250000000000), (233150000000000, 253775000000000)]

/-- `X ∈ c ± 10 mV` with the given single-MOS region. -/
def lbX (c : Int) (r : Region) : LeafData :=
  ⟨[c], [[0, 0, 0, 0, 0, 0, 0, 0]], [[1000000000000]], [10000000000], [r]⟩

/-- Both row tests exclude `X ≈ 0.1 V` (cutoff) and `X ≈ 1.2 V` (sat), and neither excludes
`X ≈ 0.6 V`. -/
example : Dev.fexclOk Dev.level1t false net1 box7 (lbX 100000000000 .cutoff) [.one .cutoff]
    [1000000000000] = true := by native_decide
example : Dev.fexclQOk Dev.level1t false net1 box7 (lbX 100000000000 .cutoff) [.one .cutoff]
    [1000000000000] = true := by native_decide
example : Dev.fexclQOk Dev.level1t false net1 box7 (lbX 1200000000000 .sat) [.one .sat]
    [1000000000000] = true := by native_decide
example : Dev.fexclQOk Dev.level1t false net1 box7 (lbX 600000000000 .sat) [.one .sat]
    [1000000000000] = false := by native_decide
example : Dev.fexclQOk Dev.level1t false net1 box7 (lbX 600000000000 .cutoff) [.one .cutoff]
    [1000000000000] = false := by native_decide

/-! ## Tag `7`: row-local, cutoff without guards -/

/-- `net1` plus `M2` from the rail to ground with its gate on `X`: no free drain or source. -/
def net2 : Netlist 1 1 0 :=
  { net1 with elems := net1.elems ++
      [.mos "M2" .level1t .n (.rail 0) (.free 0) .gnd .gnd (1 / 1 : Rat) (1 / 1 : Rat)] }

/-- `lbX` with two MOS regions. -/
def lbX2 (c : Int) : LeafData :=
  ⟨[c], [[0, 0, 0, 0, 0, 0, 0, 0]], [[1000000000000]], [10000000000], [.cutoff, .cutoff]⟩

/-- `freeRowOk`: `M1` drains into `X`, so tag `7` on it needs `u_X = 0`; `M2` touches no free
node; a list-length mismatch leaves the length check to `fexclOk`. -/
example : Dev.freeRowOk [1000000000000] net1.mosList [.rowLocal] = false := by native_decide
example : Dev.freeRowOk [0] net1.mosList [.rowLocal] = true := by native_decide
example : Dev.freeRowOk [1000000000000] net2.mosList [.one .cutoff, .rowLocal] = true := by
  native_decide
example : Dev.freeRowOk [1000000000000] net2.mosList [.rowLocal, .one .cutoff] = false := by
  native_decide

/-- At `X ≈ 0.1 V`: `M2` tagged `7` (no union, so no `allowU`) and `M1` cutoff exclude the box;
`M1` tagged `7` fails `freeRowOk` under either `allowU`; with `u = 0` the row test fails. -/
example : Dev.fexclOk Dev.level1t false net2 box7 (lbX2 100000000000)
    [.one .cutoff, .rowLocal] [1000000000000] = true := by native_decide
example : Dev.fexclQOk Dev.level1t false net2 box7 (lbX2 100000000000)
    [.one .cutoff, .rowLocal] [1000000000000] = true := by native_decide
example : Dev.fexclOk Dev.level1t true net1 box7 (lbX 100000000000 .cutoff) [.rowLocal]
    [1000000000000] = false := by native_decide
example : Dev.fexclQOk Dev.level1t true net1 box7 (lbX 100000000000 .cutoff) [.rowLocal]
    [1000000000000] = false := by native_decide
example : Dev.fexclOk Dev.level1t true net1 box7 (lbX 100000000000 .cutoff) [.rowLocal]
    [0] = false := by native_decide

/-! ## Shift trees (`X` leaves of the absolute tree) -/

/-- `X c0 S stree` with a split shift tree (`O`, `D k`), a `K k row tag` leaf; `I`, a tracked
`K row tag`, a missing slope row do not parse. -/
example : (parseSCert3 "NS3 1 0 1 1 P 5 0 1 2 1 3 4 I X 7 0 S 0 10 O D 0").isSome = true := by
  native_decide
example : (parseSCert3 "NS3 1 0 1 1 P 5 0 1 2 1 3 4 I X 7 0 K 0 0 2").isSome = true := by
  native_decide
example : (parseSCert3 "NS3 1 0 1 1 P 5 0 1 2 1 3 4 I X 7 0 S 0 10 F 0 5 UQ 1 2").isSome = true := by
  native_decide
example : (parseSCert3 "NS3 1 0 1 1 P 5 0 1 2 1 3 4 I X 7 0 I").isSome = false := by native_decide
example : (parseSCert3 "NS3 1 0 1 1 P 5 0 1 2 1 3 4 I X 7 0 K 0 2").isSome = false := by
  native_decide
example : (parseSCert3 "NS3 1 0 1 1 P 5 0 1 2 1 3 4 I X 7").isSome = false := by native_decide

/-- A slope-free shift record at `X = 0.1 V` over the absolute box `X ∈ [0.05, 0.15] V` (root
`±50 mV`): the shift tree's `F` leaf excludes it (the box is cutoff); `I` is not a shift leaf;
`O` fails on a non-empty box; a `D` leaf without state records fails. -/
def s0 : List (List Int) := [[0, 0, 0, 0, 0, 0, 0, 0]]
def yX : List (Int × Int) := [((50000000000 : Int), (150000000000 : Int))]
example : Dev.aleafOk Dev.level1tS Dev.level1t false net1 box7 [] [] [] []
    (.shift [100000000000] s0 (.leaf (.ex (.fx 0 [.one .cutoff])))) yX = true := by native_decide
example : Dev.aleafOk Dev.level1tS Dev.level1t false net1 box7 [] [] [] []
    (.shift [100000000000] s0 (.split 0 0 (.leaf (.ex (.fx 0 [.one .cutoff])))
      (.leaf (.ex (.fx 0 [.one .cutoff]))))) yX = true := by native_decide
example : Dev.aleafOk Dev.level1tS Dev.level1t false net1 box7 [] [] [] []
    (.shift [100000000000] s0 (.leaf (.ex .inside))) yX = false := by native_decide
example : Dev.aleafOk Dev.level1tS Dev.level1t false net1 box7 [] [] [] []
    (.shift [100000000000] s0 (.leaf .out)) yX = false := by native_decide
example : Dev.aleafOk Dev.level1tS Dev.level1t false net1 box7 [] [] [] []
    (.shift [100000000000] s0 (.leaf (.deleg 0))) yX = false := by native_decide
/-- A slope row of the wrong length fails the shape item. -/
example : Dev.aleafOk Dev.level1tS Dev.level1t false net1 box7 [] [] [] []
    (.shift [100000000000] [[0, 0]] (.leaf (.ex (.fx 0 [.one .cutoff])))) yX = false := by
  native_decide

end NetCheckTests.States3
