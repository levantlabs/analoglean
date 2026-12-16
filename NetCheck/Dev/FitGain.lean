import NetCheck.Dev.Fit
import NetCheck.Gain

/-!
# The gain check over a fit table (spec §9 with §18)

`NetCheck.Dev.Fit.checkGCert fits` is `NetCheck.checkGCert` with every device derivative taken
from the fit table (`Fit.derF`, as the DC tube pass). Only the definitions that reach a device
are restated; the bounds and comparisons of §9.4–§9.5 are the original ones. No model-freedom
condition on the source: a device family depends on the parameter point only through `T`.
-/

namespace NetCheck.Dev.Fit

/-- The `J` entries of the tube pass of `N₀` with inputs `I`. -/
def jacOf {n r nx : Nat} (fits : FitTable) (N₀ : Netlist n r nx) (L0 Lt : Nat)
    (I : Inputs Form) : List (Nat × Nat × Form) :=
  let ar := tubeAr L0 Lt
  mosJs ar fits Form.widen N₀ I L0 0 N₀.mosList ++ N₀.elems.flatMap (elemJ ar)

/-- The lifted partials `(gmL, gdsL, gsbL, jsL)` of MOS number `j`: exactly the forms `mosJ`
adds to `J`. -/
def mosParts {n r nx : Nat} (fits : FitTable) (N : Netlist n r nx) (I : Inputs Form)
    (L0 Lt j : Nat) (M : Mos n r) : Form × Form × Form × Form :=
  let ar := tubeAr L0 Lt
  let w := winD fits M.name
  let g := derF ar Form.widen (coords ar N I M w) w
  let gm := ar.lift g.1 (some (L0 + 3 * j))
  let gds := ar.lift g.2.1 (some (L0 + 3 * j + 1))
  let gsb := ar.lift g.2.2 (some (L0 + 3 * j + 2))
  (gm, gds, gsb, ar.sub gsb (ar.add gm gds))

/-- The MOS part of the right-hand side for the fixed node `v`, devices from number `j` on. -/
def mosRs {n r nx : Nat} (fits : FitTable) (N : Netlist n r nx) (I : Inputs Form)
    (L0 Lt : Nat) (v : Node n r) : Nat → List (Mos n r) → List (Nat × Form)
  | j, M :: ms => mosR v M (some (mosParts fits N I L0 Lt j M)) ++ mosRs fits N I L0 Lt v (j + 1) ms
  | _, [] => []

/-- The right-hand-side entries of the fixed node `v`. -/
def nodeR {n r nx : Nat} (fits : FitTable) (N₀ : Netlist n r nx) (I : Inputs Form)
    (L0 Lt : Nat) (v : Node n r) : List (Nat × Form) :=
  mosRs fits N₀ I L0 Lt v 0 N₀.mosList ++ N₀.elems.flatMap (elemR Lt v)

/-- The right-hand side `r = −∂F/∂u_k` (entries) of external parameter `k` of `N₀`. -/
def extR {n r nx : Nat} (fits : FitTable) (N₀ : Netlist n r nx) (I : Inputs Form)
    (L0 Lt : Nat) (k : Nat) : List (Nat × Form) :=
  (List.finRange r).flatMap (fun j =>
    if (N₀.railVal j).isExt k then nodeR fits N₀ I L0 Lt (.rail j) else []) ++
  N₀.elems.flatMap (isrcR Lt k)

/-- Form 1: the `J` entries of the broken netlist. -/
def brkJac {n r nx : Nat} (fits : FitTable) (N : Netlist n r nx) (dev : String) (g : Nat)
    (B : Box) (L : LeafData) : List (Nat × Nat × Form) :=
  jacOf fits (N.breakAt dev) (tubeL0 n nx) (tubeLt N)
    (brkInputs (tubeL0 n nx) (gainInputs N B L) g)

/-- Form 1: the right-hand side. -/
def brkR {n r nx : Nat} (fits : FitTable) (N : Netlist n r nx) (dev : String) (g : Nat)
    (B : Box) (L : LeafData) : List (Nat × Form) :=
  extR fits (N.breakAt dev) (brkInputs (tubeL0 n nx) (gainInputs N B L) g) (tubeL0 n nx)
    (tubeLt N) nx

/-- Form 2: the right-hand side of external parameter `src`. -/
def srcR {n r nx : Nat} (fits : FitTable) (N : Netlist n r nx) (src : Nat) (B : Box)
    (L : LeafData) : List (Nat × Form) :=
  extR fits N (gainInputs N B L) (tubeL0 n nx) (tubeLt N) src

/-- §9.3: the matrix `M` (entries). -/
def gainM {n r nx : Nat} (fits : FitTable) (N : Netlist n r nx) (G : GainSpec n) (B : Box)
    (L : LeafData) : List (Nat × Nat × Form) :=
  match G.kind with
  | .loop dev =>
    match N.brkGate dev with
    | some g => brkJac fits N dev g.val B L
    | none => []
  | .transfer _ _ => (circuitForms fits N B L).jac

/-- §9.3: the right-hand side `r` (entries). -/
def gainR {n r nx : Nat} (fits : FitTable) (N : Netlist n r nx) (G : GainSpec n) (B : Box)
    (L : LeafData) : List (Nat × Form) :=
  match G.kind with
  | .loop dev =>
    match N.brkGate dev with
    | some g => brkR fits N dev g.val B L
    | none => []
  | .transfer src _ => srcR fits N src B L

/-- The gain stage of a leaf (spec §9.3–§9.6). -/
def checkGainLeaf {n r nx : Nat} (fits : FitTable) (N : Netlist n r nx) (G : GainSpec n)
    (B : Box) (L : LeafData) (g : GainData) : Bool :=
  let M := gainM fits N G B L
  let Bg2 := gainBg n (tubeLt N) g M
  let Rg := gainRg n (tubeLt N) g M (gainR fits N G B L)
  gainStructureOk N G B g && gainRowsOk n Bg2 Rg g.w &&
    gainMinOk G (gainBound (gainSg G) g.x g.w (gainOut N G))

/-- The fit leaf check with gain. -/
def checkGLeaf {n r nx : Nat} (fits : FitTable) (N : Netlist n r nx) (B : Box) (L : LeafData)
    (Sp : Spec n) (G : GainSpec n) (g : GainData) : Bool :=
  checkLeaf fits N B L Sp && checkGainLeaf fits N G B L g

/-- Check a gain tree. -/
def checkGTree {n r nx : Nat} (fits : FitTable) (N : Netlist n r nx) (Sp : Spec n)
    (G : GainSpec n) : Nat → GTree → Box → Bool
  | _, .leaf d g, B => checkGLeaf fits N B d Sp G g
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkGTree fits N Sp G k lo (lowerBox B dim cut) &&
      checkGTree fits N Sp G k hi (upperBox B dim cut)

/-- The fit cover check with gain (§18.2 with §9.8). -/
def checkCoverGain {n r nx : Nat} (fits : FitTable) (N : Netlist n r nx) (R : Ranges nx)
    (Sp : Spec n) (G : GainSpec n) (t : GTree) : Bool :=
  specSignsOk N Sp && N.plainVals && N.tagsOk (.named "fit") && rangesOk R && fitsOk fits &&
    N.mosList.all (fun M => (win fits M.name).isSome) && decide (Sp.rads.length = n) &&
    decide (0 < G.min.num) && checkGTree fits N Sp G Parse.maxSplits t (rootBox R)

/-- Parse a gain certificate text (§8.4) and check it over the fit table. -/
def checkGCert {n r nx : Nat} (fits : FitTable) (N : Netlist n r nx) (R : Ranges nx)
    (Sp : Spec n) (G : GainSpec n) (s : String) : Bool :=
  match parseGCert s with
  | some t => checkCoverGain fits N R Sp G t
  | none => false

end NetCheck.Dev.Fit
