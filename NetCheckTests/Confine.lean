/-
Confinement check (`NetCheck.checkCCert`, `NetCheck.Dev.checkCCertG`): hand-written parser cases
and whole-certificate cases on a one-node circuit (a diode-connected NMOS fed from a fixed
1.8 V rail through a resistor). Generated conformance vectors: `NetCheckTests/ConfineV.lean`.
Evaluated with `native_decide`.
-/
import NetCheck.Dev.Confine

namespace NetCheckTests.Confine

open NetCheck

def net1 : Netlist 1 1 0 where
  nodeNames := ["X"]
  rails := [⟨"vdd", "vdd", (.const (9 / 5 : Rat))⟩]
  techN := ⟨(.const (2 / 25 : Rat)), (1 / 1000 : Rat)⟩
  techP := ⟨(.const (1 / 10 : Rat)), (1 / 1000 : Rat)⟩
  T0 := (6003 / 20 : Rat)
  elems := [
    .mos "M1" .level1t .n (.free 0) (.free 0) .gnd .gnd (1 / 1 : Rat) (1 / 1 : Rat),
    .res "R1" (.rail 0) (.free 0) (1 / 100 : Rat)]

def ranges : Ranges 0 where
  nmos := ⟨⟨(270 / 1 : Rat), (330 / 1 : Rat)⟩, ⟨(2 / 5 : Rat), (9 / 20 : Rat)⟩,
    ⟨(3 / 20 : Rat), (1 / 4 : Rat)⟩⟩
  pmos := ⟨⟨(63 / 1 : Rat), (77 / 1 : Rat)⟩, ⟨(1 / 2 : Rat), (11 / 20 : Rat)⟩,
    ⟨(3 / 20 : Rat), (1 / 4 : Rat)⟩⟩
  T := ⟨(4663 / 20 : Rat), (7963 / 20 : Rat)⟩
  ext := []

/-- The search box `X ∈ [−0.1, 1.95]`. -/
def box : List Interval := [⟨(-1 / 10 : Rat), (39 / 20 : Rat)⟩]

/-- The region `X ∈ [a, b]`. -/
def rg (a b : Rat) : List Interval := [⟨a, b⟩]

/-! ## Parser -/

example : (parseCCert "NCF 1 1 P R").isSome = true := by native_decide
example : (parseCCert "NCF 1 1 S 6 300000000000000 P R P E 0").isSome = true := by native_decide
/-- No state records: `D`, `K`, `KQ` do not parse. -/
example : (parseCCert "NCF 1 1 P S 0 0 R D 0").isSome = false := by native_decide
example : (parseCCert "NCF 1 1 P S 0 0 R K 0 0 2").isSome = false := by native_decide
example : (parseCCert "NCF 1 1 P S 0 0 R KQ 0 0 2").isSome = false := by native_decide
/-- Wrong magic, trailing token, exclusion tag above `7` (and the retired `6`), missing tree; tag `7` parses. -/
example : (parseCCert "NS3 1 1 P R").isSome = false := by native_decide
example : (parseCCert "NCF 1 1 P R R").isSome = false := by native_decide
example : (parseCCert "NCF 1 1 P F 0 8").isSome = false := by native_decide
example : (parseCCert "NCF 1 1 P F 0 6").isSome = false := by native_decide
example : (parseCCert "NCF 1 1 P F 0 7").isSome = true := by native_decide
/-- No shift trees in `NCF`. -/
example : (parseCCert "NCF 1 1 P X 7 0 0 0 0 0 0 0 0 O").isSome = false := by native_decide
example : (parseCCert "NCF 1 1").isSome = false := by native_decide

/-! ## Whole certificates -/

/-- `X ∈ [0.3, 1.2]` over the whole range, with every leaf kind: `E` below 0.1, `F` (cutoff) on
[0.1, 0.11], `E` to 0.3, `R` on [0.3, 1.2], `FQ` (sat) on [1.2, 1.21], `E` to 1.5, `UQ` and `U`
(sat) on [1.5, 1.52], `E` above. -/
def c1 : String := "NCF 1 1 P S 0 100000000000 E 0 S 0 110000000000 F 0 0 S 0 300000000000 E 0 S 0 1200000000000 R S 0 1210000000000 FQ 0 2 S 0 1500000000000 E 0 S 0 1510000000000 UQ 1 2 S 0 1520000000000 U 1 2 E 0"
example : checkCCert net1 ranges box (rg (3 / 10) (6 / 5)) c1 = true := by native_decide

/-- The same tree against a narrower region: its `R` leaf is not inside. -/
example : checkCCert net1 ranges box (rg (1 / 2) (6 / 5)) c1 = false := by native_decide

/-- A region not inside the search box fails the structure check. -/
example : checkCCert net1 ranges box (rg (3 / 10) 2) c1 = false := by native_decide

/-- A region equal to the search box fails (it must be narrower at some node), and so does an
empty region (`lo > hi`). -/
example : checkCCert net1 ranges box (rg (-1 / 10) (39 / 20)) "NCF 1 1 P R" = false := by
  native_decide
example : checkCCert net1 ranges box (rg (6 / 5) (3 / 10))
    "NCF 1 1 P S 0 300000000000 E 0 S 0 1200000000000 R E 0" = false := by native_decide

/-- A parameter split, the same node tree on both sides. -/
example : checkCCert net1 ranges box (rg (3 / 10) (6 / 5))
    "NCF 1 1 S 6 300000000000000 P S 0 300000000000 E 0 S 0 1200000000000 R E 0 P S 0 300000000000 E 0 S 0 1200000000000 R E 0"
    = true := by native_decide

/-- A box `R` cannot cover outside the region, and an exclusion leaf that does not exclude fails. -/
example : checkCCert net1 ranges box (rg (3 / 10) (6 / 5)) "NCF 1 1 P S 0 1510000000000 R U 1 2"
    = false := by native_decide

/-- A union tag (`4`: cutoff or sat) passes with `allowU` and fails without. -/
def c2 : String := "NCF 1 1 P S 0 300000000000 E 0 S 0 1200000000000 R S 0 1210000000000 FQ 0 4 E 0"
example : checkCCert net1 ranges box (rg (3 / 10) (6 / 5)) c2 = true := by native_decide
example : Dev.checkCCertG Dev.level1tS Dev.level1t false net1 ranges box (rg (3 / 10) (6 / 5)) c2
    = false := by native_decide

end NetCheckTests.Confine
