import NetCheck.Dev.FitPVTGain
import PvtCheck.Inputs

/-!
# `lake exe pvtcheck`: the Lean checker of the PVT-box kind as an executable

`pvtcheck gain FILE` (or `pvtcheck dc FILE`) reads a certificate text (`NC2` gain, or the §8.1 DC
text) and checks it with `NetCheck.Dev.FitPVT` against the inputs in `PvtCheck.Inputs`. It
prints one line per leaf, `leaf <path> accept|reject` (`path`: `0` lower, `1` upper half at each
split from the root), the cover-level conditions, and the verdict of the whole certificate,
which is exactly `checkGCertC`/`checkCertC` (the function the theorem's `native_decide`
evaluates). Exit code 0 on accept, 1 on reject, 2 on a usage or parse error.

This is compiled code for the search's use. It is not a theorem: a module's result is its
`native_decide` check in Lean and the soundness theorem `NetSound.FitPVT.checkGCertC_sound`.
-/

namespace PvtCheck

open NetCheck NetCheck.Dev.FitPVT

/-- Per-leaf verdicts of a gain tree (the walk of `checkGTree`). -/
def gLeaves {n r nx : Nat} (fits : FitTableC nx) (N : Netlist n r nx) (Sp : Spec n)
    (G : GainSpec n) : Nat → GTree → Box → String → List (String × Bool)
  | _, .leaf d g, B, path => [(path, checkGLeaf fits N B d Sp G g)]
  | 0, .split _ _ _ _, _, path => [(path ++ " (split depth exceeded)", false)]
  | k + 1, .split dim cut lo hi, B, path =>
    if splitOk B dim cut then
      gLeaves fits N Sp G k lo (lowerBox B dim cut) (path ++ "0") ++
        gLeaves fits N Sp G k hi (upperBox B dim cut) (path ++ "1")
    else [(path ++ " (bad split)", false)]

/-- Per-leaf verdicts of a DC tree (the walk of `checkTree`). -/
def dLeaves {n r nx : Nat} (fits : FitTableC nx) (N : Netlist n r nx) (Sp : Spec n) :
    Nat → Tree → Box → String → List (String × Bool)
  | _, .leaf d, B, path => [(path, checkLeaf fits N B d Sp)]
  | 0, .split _ _ _ _, _, path => [(path ++ " (split depth exceeded)", false)]
  | k + 1, .split dim cut lo hi, B, path =>
    if splitOk B dim cut then
      dLeaves fits N Sp k lo (lowerBox B dim cut) (path ++ "0") ++
        dLeaves fits N Sp k hi (upperBox B dim cut) (path ++ "1")
    else [(path ++ " (bad split)", false)]

/-- The cover-level conditions of `checkCoverGain` (everything but the tree), by name. -/
def coverConds {n r nx : Nat} (fits : FitTableC nx) (N : Netlist n r nx) (R : Ranges nx)
    (Sp : Spec n) (G : Option (GainSpec n)) : List (String × Bool) :=
  [("specSignsOk", specSignsOk N Sp), ("plainVals", N.plainVals),
   ("tagsOk fitpvt", N.tagsOk (.named "fitpvt")), ("rangesOk", rangesOk R),
   ("fitsOkC", fitsOkC fits), ("ownOk", ownOk N fits),
   ("every MOS has a window", N.mosList.all (fun M => (winC fits M.name).isSome)),
   ("rads length", decide (Sp.rads.length = n))] ++
  match G with
  | some G => [("gainModelOkC", gainModelOkC N G), ("gain min > 0", decide (0 < G.min.num))]
  | none => []

def word (b : Bool) : String := if b then "accept" else "reject"

def run (mode file : String) : IO UInt32 := do
  let s ← IO.FS.readFile file
  let I := Inputs.fits
  let N := Inputs.netlist
  let R := Inputs.ranges
  let Sp := Inputs.spec
  let G := Inputs.gainSpec
  if mode == "gain" then
    match parseGCert s with
    | none => IO.println "parse error (NC2)"; return 2
    | some t =>
      for (p, b) in gLeaves I N Sp G Parse.maxSplits t (rootBox R) "r" do
        IO.println s!"leaf {p} {word b}"
      for (c, b) in coverConds I N R Sp (some G) do
        IO.println s!"cover {c} {word b}"
      let v := checkGCertC I N R Sp G s
      IO.println s!"certificate {word v}"
      return (if v then 0 else 1)
  else if mode == "dc" then
    match parseCert s with
    | none => IO.println "parse error (DC text)"; return 2
    | some t =>
      for (p, b) in dLeaves I N Sp Parse.maxSplits t (rootBox R) "r" do
        IO.println s!"leaf {p} {word b}"
      for (c, b) in coverConds I N R Sp none do
        IO.println s!"cover {c} {word b}"
      let v := checkCertC I N R Sp s
      IO.println s!"certificate {word v}"
      return (if v then 0 else 1)
  else
    IO.println "usage: pvtcheck gain|dc FILE"
    return 2

end PvtCheck

def main (args : List String) : IO UInt32 :=
  match args with
  | [mode, file] => PvtCheck.run mode file
  | _ => do IO.println "usage: pvtcheck gain|dc FILE"; return 2
