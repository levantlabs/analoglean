import NetCheck.Dev.Gain
import NetCheck.Dev.DCX

/-!
# The gain check with vt0 and gain-factor offsets (spec §16.9)

`NetCheck.Dev.checkGCertX C` is `NetCheck.Dev.checkGCert C` (spec §9) over a netlist with vt0 and
gain-factor offsets (`vtOff`, `betaOff`; no ranged resistor, no diode): the DC leaf is
`checkLeafX` (§16.6), and in the gain system every MOS is on its own inputs (`offIn`): the
matrix of a loop gain is the tube pass of the broken netlist with its devices on `offIn`, the
right-hand side takes each device's partials on `offIn` (`mosPartsX`). The cover check requires
`gainOffOk`: a transfer source occurs in no offset expression. Every other definition is the
original one; on a netlist without offsets each computes what its `Dev/Gain.lean` namesake does.
-/

namespace NetCheck.Dev

section
variable (C : DevCheck)

/-- The `J` entries of the tube pass of `N₀` with inputs `I`, each MOS on its own inputs. -/
def jacOfX {n r nx : Nat} (N₀ : Netlist n r nx) (L0 Lt : Nat) (I : Inputs Form)
    (regs : List Region) : List (Nat × Nat × Form) :=
  let ar := tubeAr L0 Lt
  mosJsX C ar N₀ I L0 0 N₀.mosList (devFormsX C ar N₀ I) regs ++ N₀.elems.flatMap (elemJ ar)

/-- The lifted partials of MOS number `j` on its own inputs (`offIn`). -/
def mosPartsX {n r nx : Nat} (N : Netlist n r nx) (I : Inputs Form) (L0 Lt j : Nat)
    (M : Mos n r) (dv : Form × Form) (tag : Region) : Option (Form × Form × Form × Form) :=
  mosParts C N (offIn (tubeAr L0 Lt) N I j M) L0 Lt j M dv tag

/-- The MOS part of the right-hand side for the fixed node `v`, each device on its own inputs. -/
def mosRsX {n r nx : Nat} (N : Netlist n r nx) (I : Inputs Form) (L0 Lt : Nat) (v : Node n r) :
    Nat → List (Mos n r) → List (Form × Form) → List Region → List (Nat × Form)
  | j, M :: ms, dv :: dvs, t :: ts =>
    mosR v M (mosPartsX C N I L0 Lt j M dv t) ++ mosRsX N I L0 Lt v (j + 1) ms dvs ts
  | _, _, _, _ => []

/-- The right-hand-side entries of the fixed node `v`, each device on its own inputs. -/
def nodeRX {n r nx : Nat} (N₀ : Netlist n r nx) (I : Inputs Form) (L0 Lt : Nat)
    (dev : List (Form × Form)) (regs : List Region) (v : Node n r) : List (Nat × Form) :=
  mosRsX C N₀ I L0 Lt v 0 N₀.mosList dev regs ++ N₀.elems.flatMap (elemR Lt v)

/-- The right-hand side `r = −∂F/∂u_k` of external parameter `k` of `N₀`, devices on their own
inputs. -/
def extRX {n r nx : Nat} (N₀ : Netlist n r nx) (I : Inputs Form) (L0 Lt : Nat)
    (dev : List (Form × Form)) (regs : List Region) (k : Nat) : List (Nat × Form) :=
  (List.finRange r).flatMap (fun j =>
    if (N₀.railVal j).isExt k then nodeRX C N₀ I L0 Lt dev regs (.rail j) else []) ++
  N₀.elems.flatMap (isrcR Lt k)

/-- The tube pass's inputs of a leaf of the X check (the inputs `circuitFormsX` builds). -/
def gainInputsX {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) : Inputs Form :=
  mkInputs (tubeAr (tubeL0 n nx) (tubeLtX N)) N (tubeL0 n nx) (7 + nx) (leafSyms N B) L
    (fun i => unitNums n i (L.w.getD i 0 * D))

/-- Form 1: the `J` entries of the broken netlist, devices on their own inputs. -/
def brkJacX {n r nx : Nat} (N : Netlist n r nx) (dev : String) (g : Nat) (B : Box)
    (L : LeafData) : List (Nat × Nat × Form) :=
  jacOfX C (N.breakAt dev) (tubeL0 n nx) (tubeLtX N)
    (brkInputs (tubeL0 n nx) (gainInputsX N B L) g) L.regions

/-- Form 1: the right-hand side, devices on their own inputs. -/
def brkRX {n r nx : Nat} (N : Netlist n r nx) (dev : String) (g : Nat) (B : Box)
    (L : LeafData) : List (Nat × Form) :=
  let N' := N.breakAt dev
  let I' := brkInputs (tubeL0 n nx) (gainInputsX N B L) g
  let ar := tubeAr (tubeL0 n nx) (tubeLtX N)
  extRX C N' I' (tubeL0 n nx) (tubeLtX N) (devFormsX C ar N' I') L.regions nx

/-- Form 2: the right-hand side of external parameter `src`, devices on their own inputs. -/
def srcRX {n r nx : Nat} (N : Netlist n r nx) (src : Nat) (B : Box) (L : LeafData) :
    List (Nat × Form) :=
  extRX C N (gainInputsX N B L) (tubeL0 n nx) (tubeLtX N) (circuitFormsX C N B L).1.dev L.regions
    src

/-- §9.3 with offsets: the matrix `M` (entries). -/
def gainMX {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (B : Box) (L : LeafData) :
    List (Nat × Nat × Form) :=
  match G.kind with
  | .loop dev =>
    match N.brkGate dev with
    | some g => brkJacX C N dev g.val B L
    | none => []
  | .transfer _ _ => (circuitFormsX C N B L).1.jac

/-- §9.3 with offsets: the right-hand side `r` (entries). -/
def gainRX {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (B : Box) (L : LeafData) :
    List (Nat × Form) :=
  match G.kind with
  | .loop dev =>
    match N.brkGate dev with
    | some g => brkRX C N dev g.val B L
    | none => []
  | .transfer src _ => srcRX C N src B L

/-- The gain stage of a leaf with offsets (spec §16.9; §9.4–§9.6 unchanged). -/
def checkGainLeafX {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (B : Box)
    (L : LeafData) (g : GainData) : Bool :=
  let M := gainMX C N G B L
  let Bg2 := gainBg n (tubeLtX N) g M
  let Rg := gainRg n (tubeLtX N) g M (gainRX C N G B L)
  gainStructureOk N G B g && gainRowsOk n Bg2 Rg g.w &&
    gainMinOk G (gainBound (gainSg G) g.x g.w (gainOut N G))

/-- The leaf check with gain and offsets. -/
def checkGLeafX {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (Sp : Spec n)
    (G : GainSpec n) (g : GainData) : Bool :=
  checkLeafX C N B L Sp && checkGainLeafX C N G B L g

/-- Check a gain tree with offsets. -/
def checkGTreeX {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n) :
    Nat → GTree → Box → Bool
  | _, .leaf d g, B => checkGLeafX C N B d Sp G g
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkGTreeX N Sp G k lo (lowerBox B dim cut) &&
      checkGTreeX N Sp G k hi (upperBox B dim cut)

/-- A transfer gain's source occurs in no vt0 or gain-factor offset expression; a loop gain's
test voltage is a new parameter no offset reads. -/
def gainOffOk {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) : Bool :=
  match G.kind with
  | .transfer src _ => !N.offUses src
  | .loop _ => true

/-- The cover check with gain and offsets (spec §16.9). -/
def checkCoverGainX {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (t : GTree) : Bool :=
  specSignsOk N Sp && decide (0 < G.min.num) && N.resx.isEmpty && N.diodes.isEmpty &&
    vtOffOk N && betaOffOk N R && layoutOk C N && gainModelOk C N G && gainOffOk N G &&
    rangesOk R && checkGTreeX C N Sp G Parse.maxSplits t (rootBox R)

/-- Parse a gain certificate text (spec §8.4) and check it with offsets. -/
def checkGCertX {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (s : String) : Bool :=
  match parseGCert s with
  | some t => checkCoverGainX C N R Sp G t
  | none => false

end

end NetCheck.Dev
