import NetCheck.Dev.DC
import NetCheck.Gain

/-!
# The generic gain check (spec §9 over a device record)

`NetCheck.Dev.checkGCert C` is `NetCheck.checkGCert` with every device formula taken from `C`.
Only the definitions that reach a device are restated (same names, record first); the bounds
and comparisons of §9.4–§9.5 are the original ones. Bridge: `Dev/BridgeGain.lean`.
-/

namespace NetCheck.Dev

/-- No model parameter the record reads (the first `nq` of each polarity's list) is the external
parameter `k`: moving `k` (a transfer gain's source, a forced solve's free or reference source)
leaves every device's model parameters unchanged. -/
def modelFree {n r nx : Nat} (C : DevCheck) (N : Netlist n r nx) (k : Nat) : Bool :=
  (N.modelN.take C.nq ++ N.modelP.take C.nq).all fun v => !v.isExt k

/-- The source of a transfer gain is free of model parameters (`modelFree`); a loop gain moves no
external parameter of `N`. -/
def gainModelOk {n r nx : Nat} (C : DevCheck) (N : Netlist n r nx) (G : GainSpec n) : Bool :=
  match G.kind with
  | .transfer src _ => modelFree C N src
  | .loop _ => true


section
variable (C : DevCheck)

/-- The `J` entries of the tube pass of `N₀` with inputs `I`. -/
def jacOf {n r nx : Nat} (N₀ : Netlist n r nx) (L0 Lt : Nat) (I : Inputs Form)
    (regs : List Region) : List (Nat × Nat × Form) :=
  let ar := tubeAr L0 Lt
  mosJs C ar N₀ I L0 0 N₀.mosList (devForms C ar N₀ I) regs ++ N₀.elems.flatMap (elemJ ar)

/-- The lifted partials `(gmL, gdsL, gsbL, jsL)` of MOS number `j` (spec §9.3); `none` for
`cutoff`. -/
def mosParts {n r nx : Nat} (N : Netlist n r nx) (I : Inputs Form) (L0 Lt j : Nat) (M : Mos n r)
    (dv : Form × Form) (tag : Region) : Option (Form × Form × Form × Form) :=
  match tag with
  | .cutoff => none
  | _ =>
    let ar := tubeAr L0 Lt
    let g := C.der ar (devIn C ar N I M) tag dv
    let gm := ar.lift g.1 (some (L0 + 3 * j))
    let gds := ar.lift g.2.1 (some (L0 + 3 * j + 1))
    let gsb := ar.lift g.2.2 (some (L0 + 3 * j + 2))
    some (gm, gds, gsb, Form.sub gsb (Form.add gm gds))

/-- The MOS part of the right-hand side for the fixed node `v`, devices from number `j` on. -/
def mosRs {n r nx : Nat} (N : Netlist n r nx) (I : Inputs Form) (L0 Lt : Nat) (v : Node n r) :
    Nat → List (Mos n r) → List (Form × Form) → List Region → List (Nat × Form)
  | j, M :: ms, dv :: dvs, t :: ts =>
    mosR v M (mosParts C N I L0 Lt j M dv t) ++ mosRs N I L0 Lt v (j + 1) ms dvs ts
  | _, _, _, _ => []

/-- The right-hand-side entries of the fixed node `v`. -/
def nodeR {n r nx : Nat} (N₀ : Netlist n r nx) (I : Inputs Form) (L0 Lt : Nat)
    (dev : List (Form × Form)) (regs : List Region) (v : Node n r) : List (Nat × Form) :=
  mosRs C N₀ I L0 Lt v 0 N₀.mosList dev regs ++ N₀.elems.flatMap (elemR Lt v)

/-- The right-hand side `r = −∂F/∂u_k` (entries) of external parameter `k` of `N₀`. -/
def extR {n r nx : Nat} (N₀ : Netlist n r nx) (I : Inputs Form) (L0 Lt : Nat)
    (dev : List (Form × Form)) (regs : List Region) (k : Nat) : List (Nat × Form) :=
  (List.finRange r).flatMap (fun j =>
    if (N₀.railVal j).isExt k then nodeR C N₀ I L0 Lt dev regs (.rail j) else []) ++
  N₀.elems.flatMap (isrcR Lt k)

/-- Form 1: the `J` entries of the broken netlist. -/
def brkJac {n r nx : Nat} (N : Netlist n r nx) (dev : String) (g : Nat) (B : Box)
    (L : LeafData) : List (Nat × Nat × Form) :=
  jacOf C (N.breakAt dev) (tubeL0 n nx) (tubeLt N)
    (brkInputs (tubeL0 n nx) (gainInputs N B L) g) L.regions

/-- Form 1: the right-hand side. -/
def brkR {n r nx : Nat} (N : Netlist n r nx) (dev : String) (g : Nat) (B : Box)
    (L : LeafData) : List (Nat × Form) :=
  let N' := N.breakAt dev
  let I' := brkInputs (tubeL0 n nx) (gainInputs N B L) g
  let ar := tubeAr (tubeL0 n nx) (tubeLt N)
  extR C N' I' (tubeL0 n nx) (tubeLt N) (devForms C ar N' I') L.regions nx

/-- Form 2: the right-hand side of external parameter `src`. -/
def srcR {n r nx : Nat} (N : Netlist n r nx) (src : Nat) (B : Box) (L : LeafData) :
    List (Nat × Form) :=
  extR C N (gainInputs N B L) (tubeL0 n nx) (tubeLt N) (circuitForms C N B L).dev L.regions src

/-- §9.3: the matrix `M` (entries). -/
def gainM {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (B : Box) (L : LeafData) :
    List (Nat × Nat × Form) :=
  match G.kind with
  | .loop dev =>
    match N.brkGate dev with
    | some g => brkJac C N dev g.val B L
    | none => []
  | .transfer _ _ => (circuitForms C N B L).jac

/-- §9.3: the right-hand side `r` (entries). -/
def gainR {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (B : Box) (L : LeafData) :
    List (Nat × Form) :=
  match G.kind with
  | .loop dev =>
    match N.brkGate dev with
    | some g => brkR C N dev g.val B L
    | none => []
  | .transfer src _ => srcR C N src B L

/-- The gain stage of a leaf (spec §9.3–§9.6). -/
def checkGainLeaf {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (B : Box) (L : LeafData)
    (g : GainData) : Bool :=
  let M := gainM C N G B L
  let Bg2 := gainBg n (tubeLt N) g M
  let Rg := gainRg n (tubeLt N) g M (gainR C N G B L)
  gainStructureOk N G B g && gainRowsOk n Bg2 Rg g.w &&
    gainMinOk G (gainBound (gainSg G) g.x g.w (gainOut N G))

/-- The leaf check with gain. -/
def checkGLeaf {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (Sp : Spec n)
    (G : GainSpec n) (g : GainData) : Bool :=
  checkLeaf C N B L Sp && checkGainLeaf C N G B L g

/-- Check a gain tree. -/
def checkGTree {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n) :
    Nat → GTree → Box → Bool
  | _, .leaf d g, B => checkGLeaf C N B d Sp G g
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkGTree N Sp G k lo (lowerBox B dim cut) &&
      checkGTree N Sp G k hi (upperBox B dim cut)

/-- The cover check with gain (spec §7, §9.8). -/
def checkCoverGain {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (t : GTree) : Bool :=
  specSignsOk N Sp && decide (0 < G.min.num) && N.plainVals && layoutOk C N && gainModelOk C N G && rangesOk R && checkGTree C N Sp G Parse.maxSplits t (rootBox R)

/-- Parse a gain certificate text (spec §8.4) and check it. -/
def checkGCert {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (s : String) : Bool :=
  match parseGCert s with
  | some t => checkCoverGain C N R Sp G t
  | none => false

end

end NetCheck.Dev
