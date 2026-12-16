/-!
# Netlist checker: data types (core only)

The data types of netlists, ranges, specs and certificates, in a library that imports
nothing outside Lean core. The semantics (`AnalogLean/Net/`, Mathlib) interprets these values;
the checker (`NetCheck`) computes on them. Rationals are core `Rat` (Mathlib's `ℚ` is the same
type), used only for exact constants (geometry, conductances, technology constants, range
ends); the checker's arithmetic is on `Int` at `D = 10^12` (`docs/net-checker-spec.md` §2).

Index convention: a netlist is indexed by `n` (unknown nodes), `r` (rails: nodes held by an
ideal voltage source to ground) and `nx` (external parameters: the ranged sources). Terminals
and source values refer to nodes, rails and parameters by `Fin` indices. Per-index tables
(names, rail values, ranges of the external parameters, spec windows and radii) are `List`s;
their accessors (`Netlist.railVal`, `Spec.lo`, …) are total and are the single definition both
the semantics and the checker use; the checker additionally requires every table to have the
length its index type says (so no default value is ever reached on a passing check).

Parameter vector (spec §4.2), `m = 7 + nx` entries in this order:
`n.mucox, n.vt0, n.eta, p.mucox, p.vt0, p.eta, T`, then external parameter `k` at `7 + k`.
Units: µA, V, µS, K; µCox in µA/V²; geometry in µm.
-/

namespace NetCheck

/-- Polarity. -/
inductive Pol
  | n
  | p
  deriving DecidableEq, Repr, Inhabited

/-- Device model tag of a MOS card. No semantics reads it: the model of a
statement is the one the statement names (`Net.IsDCSolution` is `Level1T`; `Net.IsDCSolutionM M`
is the model `M`, e.g. `Net.Dev.Level1Lin.model`). The checker enforces it as a label:
`.level1t` for the reference model, `.named s` for another, `s` the checker record's name
(`"level1lin"`, `"level1bd"`); in every check that calls `layoutOk`/`layoutOkD` (DC, gain,
forced, UGF S1/S2, PM, PMX, DCX, dead) a record other than the reference one requires its own
tag on every MOS card (`Netlist.tagsOk`), so a module over another model cannot carry the
reference tag or a third model's. The states v2 check (`layoutOkS`, `DevCheckS`) does not test
the tag; there the certificate audit's tag pin is the only check. The reference record accepts
any tag, as the original checks always did; the certificate audit pins `.level1t` on every card
of a reference module. -/
inductive ModelId
  | level1t
  | named (s : String)
  deriving DecidableEq, Repr, Inhabited

/-- A terminal: ground, a rail (a node held by an ideal voltage source to ground), or a free
node (an unknown). -/
inductive Node (n r : Nat)
  | gnd
  | rail (j : Fin r)
  | free (i : Fin n)
  deriving DecidableEq, Repr

/-- The value of an ideal source: a rational constant (V or µA) or external parameter `k`
(parameter `7 + k` of the parameter vector). -/
inductive SrcVal (nx : Nat)
  | const (c : Rat)
  | ext (k : Fin nx)
  deriving DecidableEq, Repr

/-- A parameter expression (spec §16.1): a rational constant, external parameter `k`
(parameter `7 + k`), or the sum, difference or product of two expressions. No division. -/
inductive PExpr (nx : Nat)
  | const (c : Rat)
  | ext (k : Fin nx)
  | add (a b : PExpr nx)
  | sub (a b : PExpr nx)
  | mul (a b : PExpr nx)
  deriving DecidableEq, Repr

/-- Circuit elements. Units: V, µA, µS; geometry `wl = W·m/L` (multiplicity included) and `l`
(µm) are exact rational constants per device. Ideal voltage sources are not elements: each
one is a rail of the netlist. -/
inductive Elem (n r nx : Nat)
  /-- MOS transistor with drain, gate, source, bulk. -/
  | mos (name : String) (model : ModelId) (pol : Pol) (d g s b : Node n r) (wl l : Rat)
  /-- Resistor between `a` and `b` with conductance `g` in µS (`g = 10⁶ / R[Ω]`). -/
  | res (name : String) (a b : Node n r) (g : Rat)
  /-- Ideal current source, SPICE convention: `val` µA flows from `a` through the source to `b`. -/
  | isrc (name : String) (a b : Node n r) (val : SrcVal nx)
  /-- Capacitor (farads); open circuit at DC. -/
  | cap (name : String) (a b : Node n r) (c : Rat)
  deriving DecidableEq, Repr

/-- Process constants per polarity: `λ0` (1/V·µm, so that `λ = λ0 / L`), either a rational
constant (`.const`) or an external parameter (`.ext k`, parameter `7 + k`: a ranged `λ0`, varied
by the theorem like any other external parameter), and `κ` (V/K, threshold temperature
coefficient, a constant). -/
structure Tech (nx : Nat) where
  lambda0 : SrcVal nx
  kappa : Rat
  deriving DecidableEq, Repr

/-- A rail: a node held at `val` by an ideal voltage source to ground. `name` is the node name;
`src` the name of the voltage source. -/
structure Rail (nx : Nat) where
  name : String
  src : String
  val : SrcVal nx
  deriving DecidableEq, Repr

/-- A resistor whose conductance (µS) is the expression `g` at the parameter point (spec §16.4:
a ranged resistor value, by its conductance), between `a` and `b`. Not an `Elem`: it is an
extra two-terminal branch of the netlist (`Netlist.resx`), read only by the generic DC check. -/
structure ResX (n r nx : Nat) where
  name : String
  a : Node n r
  b : Node n r
  g : PExpr nx
  deriving DecidableEq, Repr

/-- A diode (spec §17.1): anode `a`, cathode `b`, and its values `vals` (each a rational
constant or a ranged external parameter), read by the netlist's diode law by position (the
trusted side: `Net.DiodeModel.bind`). The Shockley law (§17.2) reads
`[lnIs, xn, c, ceg, lnA]`. -/
structure Dio (n r nx : Nat) where
  name : String
  a : Node n r
  b : Node n r
  vals : List (SrcVal nx)
  deriving DecidableEq, Repr

/-- Gate overlap capacitances of a polarity (F per µm of gate width, `W = wl·l`): gate–source
`cgso` and gate–drain `cgdo`. Read only by the frequency semantics and checker (`Net.capM`,
`NetCheck.capC`); the DC and gain checks ignore them. -/
structure Overlap where
  cgso : Rat
  cgdo : Rat
  deriving DecidableEq, Repr

/-- A netlist with `n` free nodes, `r` rails and `nx` external parameters. Floating voltage
sources are not representable. Free node `i` is the `i`-th unknown of the checker (spec §4.1
order). -/
structure Netlist (n r nx : Nat) where
  /-- Name of free node `i` (length `n`). -/
  nodeNames : List String
  /-- Rail `j` (length `r`). -/
  rails : List (Rail nx)
  techN : Tech nx
  techP : Tech nx
  /-- Reference temperature of the model (K). -/
  T0 : Rat
  elems : List (Elem n r nx)
  /-- Gate overlap capacitances of NMOS and PMOS devices (default zero: no overlap modelled). -/
  ovN : Overlap := ⟨0, 0⟩
  ovP : Overlap := ⟨0, 0⟩
  /-- Gate-oxide capacitance per unit area of NMOS and PMOS devices (F/µm²; default zero: no
  intrinsic gate capacitance). Read only by the S2 frequency semantics (`Net.CapAdm`) and
  checker; the DC and gain checks ignore it. -/
  coxN : Rat := 0
  coxP : Rat := 0
  /-- Model parameters of NMOS and PMOS devices beyond the process slots and `Tech` (default none):
  each a rational constant or an external parameter (a ranged model parameter, varied by the
  theorem like any other external parameter). A device model reads the first `nq` of its
  polarity's list (`Net.DevModel.nq`, `NetCheck.Dev.DevCheck.nq`); the reference model reads
  none, and no check other than the generic `NetCheck.Dev` ones reads them. -/
  modelN : List (SrcVal nx) := []
  modelP : List (SrcVal nx) := []
  /-- vt0 offsets (V, spec §16.3), positional over `elems`: entry `i` belongs to element `i`; a
  MOS's threshold parameter is its polarity's `vt0` plus the entry's value (`const 0` past the
  end). Entries at positions that are not a MOS must be the literal `const 0` (checked). -/
  vtOff : List (PExpr nx) := []
  /-- Relative gain-factor offsets (spec §16.3), positional over `elems` like `vtOff`: entry `i`
  belongs to element `i`; a MOS's `mucox` parameter is its polarity's `mucox` times one plus the
  entry's value (`const 0` past the end). Entries at positions that are not a MOS must be the
  literal `const 0`, and every entry's range over the ranges must lie in `[−1/2, 1/2]`
  (checked). -/
  betaOff : List (PExpr nx) := []
  /-- Ranged resistors (spec §16.4), stamped after `elems` in list order (default none). -/
  resx : List (ResX n r nx) := []
  /-- Diodes (spec §17), stamped after `resx` in list order (default none). -/
  diodes : List (Dio n r nx) := []
  deriving DecidableEq, Repr

/-- Gate overlap capacitances of a polarity. -/
def Netlist.ov {n r nx : Nat} (N : Netlist n r nx) : Pol → Overlap
  | .n => N.ovN
  | .p => N.ovP

/-- Gate-oxide capacitance per unit area of a polarity (F/µm²). -/
def Netlist.cox {n r nx : Nat} (N : Netlist n r nx) : Pol → Rat
  | .n => N.coxN
  | .p => N.coxP

/-- Model parameters of a polarity (`modelN`/`modelP`). -/
def Netlist.model {n r nx : Nat} (N : Netlist n r nx) : Pol → List (SrcVal nx)
  | .n => N.modelN
  | .p => N.modelP

/-- Process constants of a polarity. -/
def Netlist.tech {n r nx : Nat} (N : Netlist n r nx) : Pol → Tech nx
  | .n => N.techN
  | .p => N.techP

/-- Value of rail `j` (the constant `0` if the list is too short; the checker rejects such a
netlist). -/
def Netlist.railVal {n r nx : Nat} (N : Netlist n r nx) (j : Fin r) : SrcVal nx :=
  match N.rails[j.val]? with
  | some rl => rl.val
  | none => .const 0

/-- A window on the difference of two terminal voltages: `lo ≤ V a − V b ≤ hi` (V). A terminal
is ground, a rail (its source value) or a free node. -/
structure DiffWin (n r : Nat) where
  a : Node n r
  b : Node n r
  lo : Rat
  hi : Rat
  deriving DecidableEq, Repr

/-- A closed rational interval `[lo, hi]`. -/
structure Interval where
  lo : Rat
  hi : Rat
  deriving DecidableEq, Repr

/-- Ranges of the varied process values of one polarity. -/
structure ProcRange where
  mucox : Interval
  vt0 : Interval
  eta : Interval
  deriving DecidableEq, Repr

/-- The parameter ranges (spec §4.2): per-polarity process, temperature (K) and the external
parameters (length `nx`, in parameter order). The root box of the checker is computed from
these (`from_ratio_dn` of each lower end, `from_ratio_up` of each upper end). -/
structure Ranges (nx : Nat) where
  nmos : ProcRange
  pmos : ProcRange
  T : Interval
  ext : List Interval
  deriving DecidableEq, Repr

/-- The ranges as one interval per parameter, in parameter order (`7 + nx` entries when `ext`
has length `nx`). -/
def Ranges.params {nx : Nat} (R : Ranges nx) : List Interval :=
  [R.nmos.mucox, R.nmos.vt0, R.nmos.eta, R.pmos.mucox, R.pmos.vt0, R.pmos.eta, R.T] ++ R.ext

/-- Range of parameter `j` (parameter order of `Ranges.params`; `⟨0, 0⟩` if the list is too
short; the checker rejects such ranges). The root box of the checker (`from_ratio_dn` of `lo`,
`from_ratio_up` of `hi`, spec §4.2) and the semantics' `Params.In` both use this accessor. -/
def Ranges.param {nx : Nat} (R : Ranges nx) (j : Fin (7 + nx)) : Interval :=
  match R.params[j.val]? with
  | some I => I
  | none => ⟨0, 0⟩

/-- The specs (spec §6.7 and the claims of the final theorem): every MOS not named in
`triodeByDesign` has `vdsat ≥ dMin` (the overdrive for Level1T and Level1Lin; `d/m` for Level1BD,
so overdrive `≥ m·dMin` there) and `vds − vdsat ≥ margin` (V); free node `i` lies in
`windows[i]`; the isolation radius of node `i` is `rads[i]` (V). `windows` and `rads` have
length `n`. -/
structure Spec (n : Nat) where
  margin : Rat
  dMin : Rat
  triodeByDesign : List String
  windows : List Interval
  rads : List Rat
  deriving DecidableEq, Repr

/-- Lower end of the window of node `i` (`0` if the list is too short; the checker rejects
such a spec). -/
def Spec.lo {n : Nat} (Sp : Spec n) (i : Fin n) : Rat :=
  match Sp.windows[i.val]? with
  | some w => w.lo
  | none => 0

/-- Upper end of the window of node `i` (`0` if the list is too short). -/
def Spec.hi {n : Nat} (Sp : Spec n) (i : Fin n) : Rat :=
  match Sp.windows[i.val]? with
  | some w => w.hi
  | none => 0

/-- Isolation radius of node `i` (`0` if the list is too short). -/
def Spec.rad {n : Nat} (Sp : Spec n) (i : Fin n) : Rat :=
  match Sp.rads[i.val]? with
  | some x => x
  | none => 0

/-- Operating region of a MOS on a leaf. -/
inductive Region
  | cutoff
  | triode
  | sat
  deriving DecidableEq, Repr, Inhabited

/-- Certificate data of one leaf (spec §4.3), all fixed-point integers at `D = 10^12`. The
parameter box is not stored: it comes from the split tree. Shapes (checked by the leaf check,
failure `structure`): `c0`, `w` have `n` entries; `S` has `n` rows of `m + 1` entries (column
`m` is the θ column); `C` has `n` rows of `n` entries; `regions` has one tag per MOS in netlist
order. -/
structure LeafData where
  c0 : List Int
  S : List (List Int)
  C : List (List Int)
  w : List Int
  regions : List Region
  deriving DecidableEq, Repr

/-- Cover tree (spec §7): a split of parameter `dim` at the fixed-point value `cut` (children:
`lo` gets `[lo_dim, cut]`, `hi` gets `[cut, hi_dim]`), or a leaf. -/
inductive Tree
  | split (dim : Nat) (cut : Int) (lo hi : Tree)
  | leaf (d : LeafData)
  deriving DecidableEq, Repr

/-! ## Gain specs and the loop break

The meaning of a gain spec is `Net.MeetsGain` (`AnalogLean/Net/Gain.lean`). -/

/-- What gain is specified. `loop dev`: the return ratio of the loop broken at the gate of the
MOS named `dev` (form 1 of the design). `transfer src out`: the DC transfer gain from external
parameter `src` (a ranged source, index into `Ranges.ext`; parameter `7 + src`) to free node
`out` (form 2). -/
inductive GainKind (n : Nat)
  | loop (dev : String)
  | transfer (src : Nat) (out : Fin n)
  deriving DecidableEq, Repr

/-- A gain spec: with `g` the gain of kind `kind` (signed), `g ≥ min` when `inverting` is
false and `−g ≥ min` when it is true (an inverting stage with `inverting = true, min = 20` has
gain at most −20). Units of `min`: V/V for a loop gain and for a transfer gain from a voltage
source; V/µA for a transfer gain from a current source (the parameter is in µA). -/
structure GainSpec (n : Nat) where
  kind : GainKind n
  inverting : Bool
  min : Rat
  deriving DecidableEq, Repr

/-- An output-forced solve (gain form 3, open loop over an output swing): the value of external
parameter `free` (a ranged source; parameter `7 + free`) is solved for so that free node `node`
sits at every voltage of the swing `[lo, hi]`; the offset `u − (value of external parameter
`ref`)` is bounded by `offsetMax`. The range of `free` in the ranges file plays no role in the
conclusion (its value is overwritten), but it must be a non-empty range: an empty one makes the
statement (`Net.MeetsForced`) false. The checker's box carries the output voltage in that
slot. -/
structure SolveSpec (n : Nat) where
  free : Nat
  ref : Nat
  node : Fin n
  lo : Rat
  hi : Rat
  offsetMax : Rat
  deriving DecidableEq, Repr

/-- Gain certificate data of one leaf (spec §9.7), fixed-point integers at `D = 10^12`: the
preconditioner `C` (`n` rows of `n`), the approximate solution `x` and the weights `w` (`n`
entries each, `w > 0`). -/
structure GainData where
  C : List (List Int)
  x : List Int
  w : List Int
  deriving DecidableEq, Repr

/-- Cover tree of a gain certificate: the split structure of `Tree`, with every leaf carrying
the DC leaf data and the gain data of that leaf. -/
inductive GTree
  | split (dim : Nat) (cut : Int) (lo hi : GTree)
  | leaf (d : LeafData) (g : GainData)
  deriving DecidableEq, Repr

/-- A terminal of a netlist with one more rail (the new rail is the last, `Fin.last r`). -/
def Node.liftRail {n r : Nat} : Node n r → Node n (r + 1)
  | .gnd => .gnd
  | .rail j => .rail j.castSucc
  | .free i => .free i

/-- An expression of a netlist with one more external parameter (the new one is the last). -/
def PExpr.liftExt {nx : Nat} : PExpr nx → PExpr (nx + 1)
  | .const c => .const c
  | .ext k => .ext k.castSucc
  | .add a b => .add a.liftExt b.liftExt
  | .sub a b => .sub a.liftExt b.liftExt
  | .mul a b => .mul a.liftExt b.liftExt

/-- Whether external parameter `k` occurs in the expression. -/
def PExpr.usesExt {nx : Nat} (k : Nat) : PExpr nx → Bool
  | .const _ => false
  | .ext j => j.val == k
  | .add a b => a.usesExt k || b.usesExt k
  | .sub a b => a.usesExt k || b.usesExt k
  | .mul a b => a.usesExt k || b.usesExt k

/-- Whether external parameter `k` occurs in any vt0 offset or gain-factor offset expression of
the netlist (`vtOff`, `betaOff`). -/
def Netlist.offUses {n r nx : Nat} (N : Netlist n r nx) (k : Nat) : Bool :=
  N.vtOff.any (PExpr.usesExt k) || N.betaOff.any (PExpr.usesExt k)

/-- A source value of a netlist with one more external parameter (the new one is the last). -/
def SrcVal.liftExt {nx : Nat} : SrcVal nx → SrcVal (nx + 1)
  | .const c => .const c
  | .ext k => .ext k.castSucc

/-- The process constants with a ranged `λ0`'s parameter index kept (`liftExt`). -/
def Tech.liftExt {nx : Nat} (t : Tech nx) : Tech (nx + 1) :=
  { lambda0 := t.lambda0.liftExt, kappa := t.kappa }

/-- Whether an element is a MOS named `dev`. -/
def Elem.isMosNamed {n r nx : Nat} (dev : String) : Elem n r nx → Bool
  | .mos name .. => name == dev
  | _ => false

/-- An element of the broken netlist: a MOS named `dev` has its gate on the new rail
`Fin.last r`; every other terminal, and every other element, is unchanged. -/
def Elem.breakGate {n r nx : Nat} (dev : String) : Elem n r nx → Elem n (r + 1) (nx + 1)
  | .mos name m pol d g s b wl l =>
      .mos name m pol d.liftRail (if name == dev then .rail (Fin.last r) else g.liftRail)
        s.liftRail b.liftRail wl l
  | .res name a b g => .res name a.liftRail b.liftRail g
  | .isrc name a b v => .isrc name a.liftRail b.liftRail v.liftExt
  | .cap name a b c => .cap name a.liftRail b.liftRail c

/-- The netlist with the loop broken at the gate of the MOS named `dev`: that gate is moved to a
new rail (the last, `Fin.last r`), held by an ideal voltage source whose value is a new external
parameter (the last, `Fin.last nx`), the test voltage. Drain, source and bulk of `dev`, and
every other element (including other gates on the same node), are unchanged; the free nodes
and their order are unchanged. Rail `j < r` keeps its value (`Netlist.railVal`) and name. The
ranged resistors, the vt0 and gain-factor offsets and the diodes are carried over, every rail and
external parameter reindexed (`liftRail`, `liftExt`). -/
def Netlist.breakAt {n r nx : Nat} (N : Netlist n r nx) (dev : String) :
    Netlist n (r + 1) (nx + 1) where
  nodeNames := N.nodeNames
  rails := List.ofFn (fun j : Fin r =>
      ({ name := (N.rails.getD j.val ⟨"", "", .const 0⟩).name,
         src := (N.rails.getD j.val ⟨"", "", .const 0⟩).src,
         val := (N.railVal j).liftExt } : Rail (nx + 1))) ++
    [{ name := dev ++ ".g", src := dev ++ ".vt", val := .ext (Fin.last nx) }]
  techN := N.techN.liftExt
  techP := N.techP.liftExt
  T0 := N.T0
  elems := N.elems.map (Elem.breakGate dev)
  ovN := N.ovN
  ovP := N.ovP
  coxN := N.coxN
  coxP := N.coxP
  modelN := N.modelN.map SrcVal.liftExt
  modelP := N.modelP.map SrcVal.liftExt
  vtOff := N.vtOff.map PExpr.liftExt
  betaOff := N.betaOff.map PExpr.liftExt
  resx := N.resx.map fun x => { name := x.name, a := x.a.liftRail, b := x.b.liftRail,
                                g := x.g.liftExt }
  diodes := N.diodes.map fun d => { name := d.name, a := d.a.liftRail, b := d.b.liftRail,
                                    vals := d.vals.map SrcVal.liftExt }

/-- The free node of the gate of the MOS named `dev`: `some g` iff exactly one element of `N`
is a MOS named `dev` and its gate is the free node `g`; `none` otherwise (no such device, a
duplicate name, or a gate on ground or a rail, where no loop passes through the gate). -/
def Netlist.brkGate {n r nx : Nat} (N : Netlist n r nx) (dev : String) : Option (Fin n) :=
  match N.elems.filter (Elem.isMosNamed dev) with
  | [.mos _ _ _ _ (.free g) _ _ _ _] => some g
  | _ => none

/-- No ranged resistor, no vt0 offset, no gain-factor offset and no diode (spec §16.6, §17.6):
`resx`, `vtOff`, `betaOff` and `diodes` empty. Every check except the generic DC one requires it
(the gain and frequency semantics evaluate every device at `p` and would ignore the offsets). -/
def Netlist.plainVals {n r nx : Nat} (N : Netlist n r nx) : Bool :=
  N.resx.isEmpty && N.vtOff.isEmpty && N.betaOff.isEmpty && N.diodes.isEmpty

/-- The MOS cards carry the tag `t` of the checker record (`ModelId`): always true for the
reference tag `.level1t`; for another tag, every MOS card's tag is `t`. -/
def Netlist.tagsOk {n r nx : Nat} (N : Netlist n r nx) : ModelId → Bool
  | .level1t => true
  | t => N.elems.all fun e => match e with
    | .mos _ m _ _ _ _ _ _ _ => m == t
    | _ => true

end NetCheck
