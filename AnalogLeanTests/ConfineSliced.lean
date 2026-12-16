import AnalogLean.Net.Dev.ConfineSliceSound

/-!
Sliced confinement end to end on a one-node circuit (a diode-connected NMOS fed from a fixed
1.8 V rail through a resistor), every check by `decide +kernel`: the temperature range split in
two slices, each with its own region, joined by `confinedSliced_of`.
-/

namespace AnalogLeanTests.ConfineSliced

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

/-- The ranges with temperature `[lo, hi]` (K). -/
def rangesT (lo hi : Rat) : Ranges 0 where
  nmos := ⟨⟨(270 / 1 : Rat), (330 / 1 : Rat)⟩, ⟨(2 / 5 : Rat), (9 / 20 : Rat)⟩,
    ⟨(3 / 20 : Rat), (1 / 4 : Rat)⟩⟩
  pmos := ⟨⟨(63 / 1 : Rat), (77 / 1 : Rat)⟩, ⟨(1 / 2 : Rat), (11 / 20 : Rat)⟩,
    ⟨(3 / 20 : Rat), (1 / 4 : Rat)⟩⟩
  T := ⟨lo, hi⟩
  ext := []

def ranges : Ranges 0 := rangesT (4663 / 20) (7963 / 20)
def cold : Ranges 0 := rangesT (4663 / 20) 300
def hot : Ranges 0 := rangesT 300 (7963 / 20)

def box : List Interval := [⟨(-1 / 10 : Rat), (39 / 20 : Rat)⟩]
def regionCold : List Interval := [⟨(3 / 10 : Rat), (6 / 5 : Rat)⟩]
def regionHot : List Interval := [⟨(1 / 5 : Rat), (6 / 5 : Rat)⟩]

def certCold : String := "NCF 1 1 P S 0 300000000000 E 0 S 0 1200000000000 R E 0"
def certHot : String := "NCF 1 1 P S 0 200000000000 E 0 S 0 1200000000000 R E 0"

def slices : SliceTree := .split 6 300 (.leaf 0) (.leaf 1)

theorem covered : checkSliceCover ranges [cold, hot] slices = true := by decide +kernel

theorem checkedCold : checkCCert net1 cold box regionCold certCold = true := by decide +kernel

theorem checkedHot : checkCCert net1 hot box regionHot certHot = true := by decide +kernel

theorem confine :
    Net.ConfinedSliced net1 ranges (NetSound.States.boxF 1 box)
      [(cold, NetSound.States.boxF 1 regionCold), (hot, NetSound.States.boxF 1 regionHot)] :=
  NetSound.States.confinedSliced_of covered
    (List.forall_mem_cons.2
      ⟨NetSound.States.checkCCert_sound net1 cold box regionCold certCold checkedCold,
        List.forall_mem_cons.2
          ⟨NetSound.States.checkCCert_sound net1 hot box regionHot certHot checkedHot,
            List.forall_mem_nil _⟩⟩)

/-- A tree that leaves part of the range uncovered fails. -/
example : checkSliceCover ranges [cold, hot] (.split 6 310 (.leaf 0) (.leaf 1)) = false := by
  decide +kernel

end AnalogLeanTests.ConfineSliced
