import NetCheck.Dev.Basic
import NetCheck.Cover

/-!
# The generic DC check (spec §5–§8 over a device record)

`NetCheck.Dev.checkCert C` is `NetCheck.checkCert` with every device formula taken from the
record `C`; the definitions mirror `Circuit.lean`, `Leaf.lean` and `Cover.lean` one for one
(same names in namespace `NetCheck.Dev`, the record as first argument). Definitions that do
not touch a device (structure checks, `B`, ρ, contraction, self-map, claim, the cover's boxes)
are the original ones. `Dev/Bridge.lean` proves `checkCert level1t = NetCheck.checkCert`.
-/

namespace NetCheck.Dev

section
variable (C : DevCheck)

/-- The `J` entries of MOS number `j` (spec §5.4 step 7, §5.5): `gm`, `gds`, `gsb` lifted to
symbols `L0 + 3j`, `+1`, `+2`, `js = sub(gsb, add(gm, gds))`; drain row `+`, source row `−`,
columns gate `gm`, drain `gds`, source `js`. -/
def mosJ {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) (L0 j : Nat)
    (M : Mos n r) (dv : α × α) (tag : Region) : List (Nat × Nat × α) :=
  match tag with
  | .cutoff => []
  | _ =>
    let g := C.der ar (devIn C ar N I M) tag dv
    let gm := ar.lift g.1 (some (L0 + 3 * j))
    let gds := ar.lift g.2.1 (some (L0 + 3 * j + 1))
    let gsb := ar.lift g.2.2 (some (L0 + 3 * j + 2))
    let js := ar.sub gsb (ar.add gm gds)
    let cols := [(M.g.idx, gm), (M.d.idx, gds), (M.s.idx, js)]
    (match M.d.idx with | some i => jRow ar i false cols | none => []) ++
    (match M.s.idx with | some i => jRow ar i true cols | none => [])

/-- The `F` entries of MOS number `j` (spec §5.4, §5.5): the current lifted to symbol `K + j`,
`sI = I` (n) or `neg(I)` (p) into the drain row, `neg(sI)` into the source row. -/
def mosF {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) (K j : Nat)
    (M : Mos n r) (dv : α × α) (tag : Region) : List (Nat × α) :=
  match tag with
  | .cutoff => []
  | _ =>
    let cur := ar.lift (C.cur ar (devIn C ar N I M) tag dv) (some (K + j))
    let sI := match M.pol with | .n => cur | .p => ar.neg cur
    (match M.d.idx with | some i => [(i, sI)] | none => []) ++
    (match M.s.idx with | some i => [(i, ar.neg sI)] | none => [])

/-- `J` entries of the MOS devices from number `j` on. -/
def mosJs {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) (L0 : Nat) :
    Nat → List (Mos n r) → List (α × α) → List Region → List (Nat × Nat × α)
  | j, M :: ms, dv :: dvs, t :: ts => mosJ C ar N I L0 j M dv t ++ mosJs ar N I L0 (j + 1) ms dvs ts
  | _, _, _, _ => []

/-- `F` entries of the MOS devices from number `j` on. -/
def mosFs {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) (K : Nat) :
    Nat → List (Mos n r) → List (α × α) → List Region → List (Nat × α)
  | j, M :: ms, dv :: dvs, t :: ts => mosF C ar N I K j M dv t ++ mosFs ar N I K (j + 1) ms dvs ts
  | _, _, _, _ => []

/-- The region forms of every MOS, in netlist order. -/
def devForms {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) :
    List (α × α) :=
  N.mosList.map fun M => C.dv ar (devIn C ar N I M)

/-- The tube pass (spec §6.2). -/
def circuitForms {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) : TubeOut :=
  let ms := N.mosList
  let L0 := tubeL0 n nx
  let ar := tubeAr L0 (L0 + 3 * ms.length)
  let I := mkInputs ar N L0 (7 + nx) (leafSyms N B) L
    (fun i => unitNums n i (L.w.getD i 0 * D))
  let dev := devForms C ar N I
  { X := I.X
    dev := dev
    jac := mosJs C ar N I L0 0 ms dev L.regions ++ N.elems.flatMap (elemJ ar) }

/-- The residual pass (spec §6.5). -/
def residualForms {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) :
    List (Nat × QForm) :=
  let ms := N.mosList
  let K := resK nx
  let ar := resAr K (K + ms.length)
  let I := mkInputs ar N K (7 + nx) (leafSyms N B) L (fun _ => [])
  let dev := devForms C ar N I
  mosFs C ar N I K 0 ms dev L.regions ++ N.elems.flatMap (elemF ar N I)

/-- The guard lower bounds of all MOS in netlist order (lists of different lengths give the
failing bound `0`). -/
def regionGuards : List Region → List (Form × Form) → List Int
  | t :: ts, dv :: dvs => C.guards t dv ++ regionGuards ts dvs
  | [], [] => []
  | _, _ => [0]

/-- §6.3: every guard lower bound is `> 0`. -/
def guardsOk (L : LeafData) (T : TubeOut) : Bool :=
  (regionGuards C L.regions T.dev).all (fun x => decide (0 < x))

/-- §6.4 stage function: `B2` of a leaf. -/
def boundB {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) : List (List Int) :=
  boundBOf n (tubeLt N) L.C (circuitForms C N B L).jac

/-- §6.5 stage function: `ρ2` of a leaf. -/
def residualRho {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) : List Int :=
  residualRhoOf n (resK nx) (resK nx + N.mosList.length) L.C (residualForms C N B L)

/-- The specs of one MOS: exempt if triode by design, else the record's spec. -/
def specAt {n r : Nat} (exempt : List String) (dmin margin : Int) (M : Mos n r)
    (dv : Form × Form) : Bool :=
  exempt.contains M.name || C.spec dmin margin dv

/-- The specs of the MOS devices in netlist order (lists of different lengths fail). -/
def specsAll {n r : Nat} (exempt : List String) (dmin margin : Int) :
    List (Mos n r) → List (Form × Form) → Bool
  | M :: ms, dv :: dvs => specAt C exempt dmin margin M dv && specsAll exempt dmin margin ms dvs
  | [], [] => true
  | _, _ => false

/-- §6.7. -/
def specsOk {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (T : TubeOut) : Bool :=
  specsAll C Sp.triodeByDesign (fromRatioUp Sp.dMin.num Sp.dMin.den)
    (fromRatioUp Sp.margin.num Sp.margin.den) N.mosList T.dev

/-- §6.8 stage function: the per-node tube bounds of a leaf. -/
def nodeBounds {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) : List (Int × Int) :=
  nodeBoundsOf (circuitForms C N B L).X

/-- The stages after the structure checks (spec §6.2–§6.8). -/
def leafStagesOk {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (Sp : Spec n) :
    Bool :=
  let T := circuitForms C N B L
  let B2 := boundBOf n (tubeLt N) L.C T.jac
  let rho := residualRho C N B L
  guardsOk C L T && contractionOk n B2 L.w && selfMapOk n B2 rho L.w && specsOk C N Sp T &&
    claimOk Sp T.X L.w

/-- The leaf check (spec §4.3, §6). -/
def checkLeaf {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (Sp : Spec n) :
    Bool :=
  structureOk N B L Sp && leafStagesOk C N B L Sp

/-- Check a tree over box `B` with at most `k` more splits on the path (spec §7). -/
def checkTree {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) : Nat → Tree → Box → Bool
  | _, .leaf d, B => checkLeaf C N B d Sp
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkTree N Sp k lo (lowerBox B dim cut) &&
      checkTree N Sp k hi (upperBox B dim cut)

/-- The cover check (spec §7). -/
def checkCover {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (t : Tree) :
    Bool :=
  specSignsOk N Sp && N.plainVals && layoutOk C N && rangesOk R && checkTree C N Sp Parse.maxSplits t (rootBox R)

/-- Parse a certificate text (spec §8.1) and check it. -/
def checkCert {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (s : String) :
    Bool :=
  match parseCert s with
  | some t => checkCover C N R Sp t
  | none => false

end

end NetCheck.Dev
