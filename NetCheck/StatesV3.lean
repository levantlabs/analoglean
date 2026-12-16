import NetCheck.Gain
import NetCheck.Dev.DC

/-!
# States v3 (spec §14.15): checker pieces (core only)

The box pass of §14.15.3 runs in the tube arithmetic (`tubeAr`, affine forms), so a row of
`C·F` accumulates to an affine form (`rowSumF`, scale `D²`) and its range is
`[c − Σ|a| − r, c + Σ|a| + r]` (the general `lo`/`hi` test of §14.15.3 with no quadratic part).

* `rowExclF`: the row's range excludes `0` (applied to `rowSumF u` for a row `u`: `D·e_j`
  (`unitRow j`) for tag `F j`, `C_i` for tag `K`).
* `tubeLeafOk`: §14.15.2 item 1.
* `fexclOk`: §14.15.3 on box leaf data (structure items of the box, guards, row test).
-/

namespace NetCheck

/-- Lower end (scale `D²`) of an accumulated affine row form. -/
def rowLoF (acc : Form) : Int := acc.c - sumAbs acc.a - acc.r

/-- Upper end (scale `D²`) of an accumulated affine row form. -/
def rowHiF (acc : Form) : Int := acc.c + sumAbs acc.a + acc.r

/-- The row form's range excludes `0`. -/
def rowExclF (acc : Form) : Bool :=
  decide (0 < rowLoF acc) || decide (rowHiF acc < 0)

/-- Lower end (scale `D²`) of an accumulated quadratic row form (as `rhoOf`, spec §6.5): the
diagonal of the quadratic part between `sumNeg` and `sumPos`, the rest bounded by absolute
values. -/
def rowLoQ (K : Nat) (acc : QForm) : Int :=
  let dg := splitDiag K acc.b
  acc.c + sumNeg dg.1 - sumAbs acc.a - sumAbs dg.2 - acc.r

/-- Upper end (scale `D²`) of an accumulated quadratic row form. -/
def rowHiQ (K : Nat) (acc : QForm) : Int :=
  let dg := splitDiag K acc.b
  acc.c + sumPos dg.1 + sumAbs acc.a + sumAbs dg.2 + acc.r

/-- The quadratic row form's range excludes `0`. -/
def rowExclQ (K : Nat) (acc : QForm) : Bool :=
  decide (0 < rowLoQ K acc) || decide (rowHiQ K acc < 0)

/-- The unit row `j` at scale `D` (`C` with one coefficient 1 at `j`). -/
def unitRow (j : Nat) : List Int := (List.range (j + 1)).map fun l => if l = j then D else 0

/-- An exclusion tag (§14.15.3): one region (`0`–`2`), a union (`3`: sat or triode,
`4`: cutoff or sat, `5`: any), or `7` (`rowLocal`): the device enters as cutoff with no guards,
allowed only where the row is `0` at its free drain and source nodes (`freeRowOk`), so its current
enters no row the test weighs. -/
inductive UTag where
  | one (r : Region)
  | u3
  | u4
  | u5
  | rowLocal
  deriving DecidableEq, Repr

/-- The regions of a tag, in region order. -/
def UTag.regions : UTag → List Region
  | .one r => [r]
  | .u3 => [.triode, .sat]
  | .u4 => [.cutoff, .sat]
  | .u5 => [.cutoff, .triode, .sat]
  | .rowLocal => [.cutoff]

def UTag.isUnion : UTag → Bool
  | .one _ => false
  | .rowLocal => false
  | _ => true

/-- A representative region (for the box leaf data's `regions`, read by no pass). -/
def UTag.rep : UTag → Region
  | .one r => r
  | _ => .cutoff

/-- Every combination of the tags' regions, the first tag outermost. -/
def combos : List UTag → List (List Region)
  | [] => [[]]
  | u :: us => u.regions.flatMap fun r => (combos us).map (r :: ·)

end NetCheck

namespace NetCheck.Dev

variable {n r nx : Nat}

/-- §14.15.2 item 1: the §4.3 structure checks without the spec (items 1–4, 6–8 less
`claimShapeOk`) and §6.2–§6.6 (guards, `B`, `ρ`, contraction, self-map); no spec, no claim. -/
def tubeLeafOk (C : DevCheck) (N : Netlist n r nx) (B : Box) (L : LeafData) :
    Bool :=
  shapeOk N B L && wPosOk L && etaOk B && thetaOk N B && netOk N B &&
    (let T := circuitForms C N B L
     let B2 := boundBOf n (tubeLt N) L.C T.jac
     guardsOk C L T && contractionOk n B2 L.w && selfMapOk n B2 (residualRho C N B L) L.w)


/-- The guard lower bounds of one exclusion tag on `(d, vds)`: a region's guards (the record's),
or a union's (`3`: `d`, `vds`; `4`: `vds`, `vds − d`; `5`: `vds`). Each must be `> 0`. -/
def uGuards (C : DevCheck) : UTag → Form × Form → List Int
  | .one r, dv => C.guards r dv
  | .u3, dv => [dv.1.lo, dv.2.lo]
  | .u4, dv => [dv.2.lo, (dv.2.sub dv.1).lo]
  | .u5, dv => [dv.2.lo]
  | .rowLocal, _ => []

/-- The guard lower bounds of all MOS (lists of different lengths give the failing bound `0`). -/
def xGuards (C : DevCheck) : List UTag → List (Form × Form) → List Int
  | t :: ts, dv :: dvs => uGuards C t dv ++ xGuards C ts dvs
  | [], [] => []
  | _, _ => [0]

/-- Whether the row `u` is `0` at a node (true at a rail or ground). -/
def nodeZero (u : List Int) : Node n r → Bool
  | .free i => u.getD i.val 0 == 0
  | _ => true

/-- Tag `7`'s row condition: `u` is `0` at the free drain and source nodes of every MOS tagged
`rowLocal` (MOS and tags paired in order). -/
def freeRowOk (u : List Int) : List (Mos n r) → List UTag → Bool
  | M :: ms, .rowLocal :: ts => nodeZero u M.d && nodeZero u M.s && freeRowOk u ms ts
  | _ :: ms, _ :: ts => freeRowOk u ms ts
  | _, _ => true

/-- §14.15.3: the form exclusion of the box of leaf data `Lb` by the row `u`, with exclusion tags
`xt` (one per MOS; union tags only when `allowU`):
* union tags only if allowed, one tag per MOS;
* tag `7` only where the row is `0` at the device's free drain and source (`freeRowOk`);
* the structure items of the box (shape, `rB > 0`, θ, netlist);
* the guards of each tag on the box pass's device forms (`xGuards`, tag-independent forms);
* for every combination `regs` of the tags' regions (`combos`), the row test on
  `Σ_l u_l·F_l(regs)`.
The box pass is `tubeAr L0 (L0 + nM)`, one aux symbol per MOS. -/
def fexclOk (Cd : DevCheck) (allowU : Bool) (N : Netlist n r nx) (B : Box) (Lb : LeafData)
    (xt : List UTag) (u : List Int) : Bool :=
  (allowU || !(xt.any UTag.isUnion)) && xt.length == N.mosList.length &&
  freeRowOk u N.mosList xt &&
  shapeOk N B Lb && wPosOk Lb && thetaOk N B && netOk N B &&
    (let L0 := tubeL0 n nx
     let Lt := L0 + N.mosList.length
     let ar := tubeAr L0 Lt
     let I := mkInputs ar N L0 (7 + nx) (leafSyms N B) Lb
       (fun i => unitNums n i (Lb.w.getD i 0 * D))
     let dev := devForms Cd ar N I
     (xGuards Cd xt dev).all (fun x => decide (0 < x)) &&
       (combos xt).all fun regs =>
         rowExclF (rowSumF u (Form.const 0 Lt)
           (mosFs Cd ar N I L0 0 N.mosList dev regs ++ N.elems.flatMap (elemF ar N I))))

/-- §14.15.3 with the row test in the quadratic arithmetic: as
`fexclOk` (union check, structure items, guards on the tube pass's device forms), but the `F`
pass of each combination runs in `resAr L0 (L0 + nM)`: the box's δ symbols are product symbols,
so the `ε·ε`, `ε·δ`, `δ·δ` coefficients stay signed and cancel in `Σ_l u_l·F_l`. -/
def fexclQOk (Cd : DevCheck) (allowU : Bool) (N : Netlist n r nx) (B : Box) (Lb : LeafData)
    (xt : List UTag) (u : List Int) : Bool :=
  (allowU || !(xt.any UTag.isUnion)) && xt.length == N.mosList.length &&
  freeRowOk u N.mosList xt &&
  shapeOk N B Lb && wPosOk Lb && thetaOk N B && netOk N B &&
    (let L0 := tubeL0 n nx
     let Lt := L0 + N.mosList.length
     let ar := tubeAr L0 Lt
     let I := mkInputs ar N L0 (7 + nx) (leafSyms N B) Lb
       (fun i => unitNums n i (Lb.w.getD i 0 * D))
     let arQ := resAr L0 Lt
     let IQ := mkInputs arQ N L0 (7 + nx) (leafSyms N B) Lb
       (fun i => unitNums n i (Lb.w.getD i 0 * D))
     (xGuards Cd xt (devForms Cd ar N I)).all (fun x => decide (0 < x)) &&
       (combos xt).all fun regs =>
         rowExclQ L0 (rowSumQ u ⟨0, List.replicate Lt 0, List.replicate (nbOf L0) 0, 0⟩
           (mosFs Cd arQ N IQ L0 0 N.mosList (devForms Cd arQ N IQ) regs ++
             N.elems.flatMap (elemF arQ N IQ))))

end NetCheck.Dev
