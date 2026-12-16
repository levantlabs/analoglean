import NetCheck.Dev.Gain
import NetCheck.Freq

/-!
# The generic UGF check, stages S1 and S2 (spec §13 over a device record)

`NetCheck.Dev.checkUCert C` and `checkUCert2 C` are `NetCheck.checkUCert` and `checkUCert2`
with every device formula taken from `C`: the gain system (`gainM`, `gainR`) and, in S2, the
intrinsic capacitances by region tag (`C.meyer`). Slice systems, the preconditioner, the tube
and the comparisons are the original functions. Bridge: `Dev/BridgeFreq.lean`.
-/

namespace NetCheck.Dev

section
variable (C : DevCheck)

/-- The UGF stage of a leaf (S1). -/
def checkUgfLeaf {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (U : UgfSpec) (B : Box)
    (L : LeafData) (ws : List Nat) : Bool :=
  slicesOk U.f ws &&
    slicesPass n (tubeLt N) (gainOut N G) (gainSg G) (gainM C N G B L) (gainR C N G B L)
      (capC N) 0 ws

/-- The leaf check with the UGF (S1). -/
def checkULeaf {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (Sp : Spec n)
    (G : GainSpec n) (U : UgfSpec) (g : GainData) (ws : List Nat) : Bool :=
  checkGLeaf C N B L Sp G g && checkUgfLeaf C N G U B L ws

/-- A UGF tree (S1). -/
def checkUTree {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n)
    (U : UgfSpec) : Nat → UTree → Box → Bool
  | _, .leaf d g ws, B => checkULeaf C N B d Sp G U g ws
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkUTree N Sp G U k lo (lowerBox B dim cut) &&
      checkUTree N Sp G U k hi (upperBox B dim cut)

/-- The UGF cover check (S1). -/
def checkCoverUgf {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (U : UgfSpec) (t : UTree) : Bool :=
  specSignsOk N Sp && decide (0 < G.min.num) && N.plainVals && layoutOk C N && gainModelOk C N G && ugfStructureOk N G U && rangesOk R && checkUTree C N Sp G U Parse.maxSplits t (rootBox R)

/-- Parse and check a UGF certificate (S1). -/
def checkUCert {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (U : UgfSpec) (s : String) : Bool :=
  match parseUCert s with
  | some t => checkCoverUgf C N R Sp G U t
  | none => false

/-- The capacitors `(a, b, centre, radius)` (F) of one element under region tag `t`: the
capacitor or the overlaps, then (MOS, `X ≠ 0`) the record's intrinsic `(g, s)`, `(g, d)`,
`(g, b)`. -/
def elemCapsR {n r nx : Nat} (N : Netlist n r nx) :
    Elem n r nx → Region → List (Node n r × Node n r × Rat × Rat)
  | .cap _ a b c, _ => [(a, b, c, 0)]
  | .mos _ _ pol d g s bk wl l, t =>
      let X := N.cox pol * (wl * l) * l
      [(g, s, (N.ov pol).cgso * (wl * l), 0), (g, d, (N.ov pol).cgdo * (wl * l), 0)] ++
        (if X = 0 then []
         else ([s, d, bk].zip (C.meyer t)).map fun e => (g, e.1, e.2.1 * X, e.2.2 * X))
  | _, _ => []

/-- All capacitors in element order, the MOS tags taken in order from `ts`. -/
def capsR {n r nx : Nat} (N : Netlist n r nx) :
    List (Elem n r nx) → List Region → List (Node n r × Node n r × Rat × Rat)
  | [], _ => []
  | (.mos nm md pol d g s bk wl l) :: es, ts =>
      elemCapsR C N (.mos nm md pol d g s bk wl l) (ts.headD .cutoff) ++ capsR N es ts.tail
  | e :: es, ts => elemCapsR C N e .cutoff ++ capsR N es ts

/-- `(Cc, Cr)` (`n × n`, exact µF) for the MOS region tags `regs`. -/
def capCR {n r nx : Nat} (N : Netlist n r nx) (regs : List Region) :
    List (List Rat) × List (List Rat) :=
  let caps := capsR C N N.elems regs
  let cc := caps.map fun e => (e.1, e.2.1, e.2.2.1)
  ((List.range n).map fun i => (List.range n).map fun k => capEntry cc i k,
   (List.range n).map fun i => (List.range n).map fun k => capEntryR caps i k)

/-- The UGF stage of a leaf (S2). -/
def checkUgfLeaf2 {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (U : UgfSpec) (B : Box)
    (L : LeafData) (ws : List Nat) : Bool :=
  let CR := capCR C N L.regions
  slicesOk U.f ws &&
    slicesPass2 n (tubeLt N) (gainOut N G) (gainSg G) (gainM C N G B L) (gainR C N G B L)
      CR.1 CR.2 0 ws

/-- The leaf check with the UGF (S2). -/
def checkULeaf2 {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (Sp : Spec n)
    (G : GainSpec n) (U : UgfSpec) (g : GainData) (ws : List Nat) : Bool :=
  checkGLeaf C N B L Sp G g && checkUgfLeaf2 C N G U B L ws

/-- A UGF tree (S2). -/
def checkUTree2 {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n)
    (U : UgfSpec) : Nat → UTree → Box → Bool
  | _, .leaf d g ws, B => checkULeaf2 C N B d Sp G U g ws
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkUTree2 N Sp G U k lo (lowerBox B dim cut) &&
      checkUTree2 N Sp G U k hi (upperBox B dim cut)

/-- The UGF cover check (S2). -/
def checkCoverUgf2 {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (U : UgfSpec) (t : UTree) : Bool :=
  specSignsOk N Sp && decide (0 < G.min.num) && N.plainVals && layoutOk C N && gainModelOk C N G && ugfStructureOk2 N G U && rangesOk R && checkUTree2 C N Sp G U Parse.maxSplits t (rootBox R)

/-- The UGF certificate check (S2). -/
def checkUCert2 {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (U : UgfSpec) (s : String) : Bool :=
  match parseUCert s with
  | some t => checkCoverUgf2 C N R Sp G U t
  | none => false

end

end NetCheck.Dev
