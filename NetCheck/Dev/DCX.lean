import NetCheck.Dev.DC
import NetCheck.Dev.DioCheck

/-!
# The generic DC check with extra branches and vt0 offsets (spec §16, §17)

`NetCheck.Dev.checkCertX C Dc` is the one checker of `Net.IsDCSolutionX` (trusted semantics in
`AnalogLean/Net/Dev/SemanticsX.lean`): `NetCheck.Dev.checkCert C` with

* each MOS evaluated on its own inputs `offIn` (spec §16.3): its polarity's `vt0` slot raised by
  its offset `N.mosOffs.getD j (const 0)`; the inputs unchanged for the literal `const 0`;
* after every element, the extra branches in family order (spec §16.4, §17.3–§17.4): the ranged
  resistors (`branchStampsF`/`branchStampsJ`, no aux symbol), then the diodes (`dioStampsF`/
  `dioStampsJ`, aux symbol `K + nM + j` in the residual pass, `L0 + 3·nM + j` in the tube pass);
* the diode guards (§17.5) after the MOS region guards;
* each MOS's polarity `mucox` slot scaled by one plus its gain-factor offset
  `N.mosBetas.getD j (const 0)` (`Inputs.muShift`, after the vt0 shift);
* the cover check: `vtOffOk N` (item 13), `betaOffOk N R` (item 13b) and the diode law's `Dc.valsOk` for every diode in
  place of `plainVals`.

Every definition that does not touch a device, a branch or an offset is the original one. On a
plain netlist (`N.plainVals`) every definition here computes what its `Dev/DC.lean` namesake
does. The Python reference is `gen/net/check.py` `circuit_forms` (offsets through `dev_off`,
branches through `stamp_branches`); bit-exact, vectors `NetCheckTests/Ranged.lean` and `NetCheckTests/Diode.lean`.
-/

namespace NetCheck.Dev

section
variable (C : DevCheck) (Dc : DioCheck)

/-- The inputs MOS number `j` sees (spec §16.3): `I` with its polarity's `vt0` raised by its
offset `N.mosOffs.getD j (const 0)` (`Inputs.vtShift`), then its polarity's `mucox` scaled by one
plus its gain-factor offset `N.mosBetas.getD j (const 0)` (`Inputs.muShift`); each step is the
identity for the literal `const 0`. -/
def offIn {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) (j : Nat)
    (M : Mos n r) : Inputs α :=
  (I.vtShift ar (polBase M.pol) (N.mosOffs.getD j (.const 0))).muShift ar (polBase M.pol)
    (N.mosBetas.getD j (.const 0))

/-- `J` entries of the MOS devices from number `j` on, each on its own inputs (`offIn`). -/
def mosJsX {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) (L0 : Nat) :
    Nat → List (Mos n r) → List (α × α) → List Region → List (Nat × Nat × α)
  | j, M :: ms, dv :: dvs, t :: ts =>
    mosJ C ar N (offIn ar N I j M) L0 j M dv t ++ mosJsX ar N I L0 (j + 1) ms dvs ts
  | _, _, _, _ => []

/-- `F` entries of the MOS devices from number `j` on, each on its own inputs (`offIn`). -/
def mosFsX {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) (K : Nat) :
    Nat → List (Mos n r) → List (α × α) → List Region → List (Nat × α)
  | j, M :: ms, dv :: dvs, t :: ts =>
    mosF C ar N (offIn ar N I j M) K j M dv t ++ mosFsX ar N I K (j + 1) ms dvs ts
  | _, _, _, _ => []

/-- The region forms of every MOS in netlist order, each on its own inputs (`offIn`). -/
def devFormsX {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) :
    List (α × α) :=
  N.mosList.mapIdx fun j M => C.dv ar (devIn C ar N (offIn ar N I j M) M)

/-- Full length of the tube pass: `L0`, three aux symbols per MOS, one per diode. -/
def tubeLtX {n r nx : Nat} (N : Netlist n r nx) : Nat := tubeLt N + N.diodes.length

/-- Full length of the residual pass: `K`, one aux symbol per MOS, one per diode. -/
def resLtX {n r nx : Nat} (N : Netlist n r nx) : Nat :=
  resK nx + N.mosList.length + N.diodes.length

/-- The tube pass (spec §6.2, §16.4, §17.4), and the diode guards (§17.5). -/
def circuitFormsX {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) :
    TubeOut × List Int :=
  let ms := N.mosList
  let L0 := tubeL0 n nx
  let ar := tubeAr L0 (tubeLtX N)
  let I := mkInputs ar N L0 (7 + nx) (leafSyms N B) L
    (fun i => unitNums n i (L.w.getD i 0 * D))
  let dev := devFormsX C ar N I
  ({ X := I.X
     dev := dev
     jac := mosJsX C ar N I L0 0 ms dev L.regions ++ N.elems.flatMap (elemJ ar) ++
       branchStampsJ ar N I ++ dioStampsJ ar N I (L0 + 3 * ms.length) },
   dioGuards ar N I)

/-- The residual pass (spec §6.5, §16.4, §17.3). -/
def residualFormsX {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) :
    List (Nat × QForm) :=
  let ms := N.mosList
  let K := resK nx
  let ar := resAr K (resLtX N)
  let I := mkInputs ar N K (7 + nx) (leafSyms N B) L (fun _ => [])
  let dev := devFormsX C ar N I
  mosFsX C ar N I K 0 ms dev L.regions ++ N.elems.flatMap (elemF ar N I) ++
    branchStampsF ar N I ++ dioStampsF ar N I (K + ms.length)

/-- §6.3 with §17.5: every MOS guard and every diode guard lower bound is `> 0`. -/
def guardsOkX (L : LeafData) (T : TubeOut × List Int) : Bool :=
  (regionGuards C L.regions T.1.dev ++ T.2).all (fun x => decide (0 < x))

/-- §6.4 stage function. -/
def boundBX {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) : List (List Int) :=
  boundBOf n (tubeLtX N) L.C (circuitFormsX C N B L).1.jac

/-- §6.5 stage function. -/
def residualRhoX {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) : List Int :=
  residualRhoOf n (resK nx) (resLtX N) L.C (residualFormsX C N B L)

/-- §6.8 stage function: the per-node tube bounds of a leaf. -/
def nodeBoundsX {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) :
    List (Int × Int) :=
  nodeBoundsOf (circuitFormsX C N B L).1.X

/-- The stages after the structure checks. -/
def leafStagesOkX {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (Sp : Spec n) :
    Bool :=
  let T := circuitFormsX C N B L
  let B2 := boundBOf n (tubeLtX N) L.C T.1.jac
  let rho := residualRhoX C N B L
  guardsOkX C L T && contractionOk n B2 L.w && selfMapOk n B2 rho L.w && specsOk C N Sp T.1 &&
    claimOk Sp T.1.X L.w

/-- The leaf check. -/
def checkLeafX {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (Sp : Spec n) :
    Bool :=
  structureOk N B L Sp && leafStagesOkX C N B L Sp

/-- Check a tree (spec §7). -/
def checkTreeX {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) : Nat → Tree → Box → Bool
  | _, .leaf d, B => checkLeafX C N B d Sp
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkTreeX N Sp k lo (lowerBox B dim cut) &&
      checkTreeX N Sp k hi (upperBox B dim cut)

/-- The cover check (spec §7, §16.6 item 13, §17.1). -/
def checkCoverX {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (t : Tree) :
    Bool :=
  specSignsOk N Sp && vtOffOk N && betaOffOk N R && N.diodes.all (fun d => Dc.valsOk d.vals) && layoutOk C N &&
    rangesOk R &&
    checkTreeX C N Sp Parse.maxSplits t (rootBox R)

/-- Parse a certificate text (spec §8.1) and check it. -/
def checkCertX {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (s : String) :
    Bool :=
  match parseCert s with
  | some t => checkCoverX C Dc N R Sp t
  | none => false

end

end NetCheck.Dev
