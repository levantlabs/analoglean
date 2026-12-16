import NetCheck.Leaf

/-!
# Device-model interface of the checker (`DevCheck`)

The checker evaluates a MOS device only through a `DevCheck` record: functions over any pass
arithmetic `Ar α` (affine forms in the tube pass, quadratic forms in the residual pass) and the
region guards and specs on the tube-pass forms. The generic checker (`NetCheck.Dev.*`) takes the
record as an argument; `NetCheck.Dev.level1t` (`Dev/Level1T.lean`) is the instance with today's
formulas, operation for operation, so that the generic checker at `level1t` computes the same
integers as the original checker (bridge lemmas in `Dev/Bridge.lean`).

What a device function sees (`DevIn`): its polarity, the forms of its four terminals as wired
(drain, gate, source, bulk; the model sign-normalises), the forms of its polarity's process
values (the three slots µCox, vt0, η, in the order of `Ranges.params`), the derived leaf
symbols (`[θ, T − T0, T]`), the tech constants of its polarity (`[κ, λ0]`, then the first `nq`
model parameters of the netlist's `modelN`/`modelP`; each a rational or, when ranged, a form)
and its geometry (`wl`, `l`).

What a device function returns: the region forms (`dv`, two forms per device; Level1T: the
overdrive `d` and `vds`), the channel current from drain to source of the sign-normalised device
in a region (`cur`), and its derivatives `(∂I/∂vgs, ∂I/∂vds, ∂I/∂vsb)` (`der`). The
assembly (rows, the gate column `∂I/∂vgs`, the drain column `∂I/∂vds`, the source column
`∂I/∂vsb − ∂I/∂vgs − ∂I/∂vds`, PMOS signs) is generic: it uses only that the current depends on
voltage differences. The bulk is on a fixed node (a rail or ground), so there is no bulk
column.

Still model-shaped in the generic checker (generalised later): the three region tags of
`Region` (certificate grammar), θ as the one derived leaf symbol (column `m` of `S`), the
parameter layout `7 + nx` (three slots per polarity, then `T`), and `Tech`'s two fields as the
first two tech constants.
-/

namespace NetCheck.Dev

/-- A tech constant: rational, or a form (a ranged value read from an external parameter). -/
inductive TechVal (α : Type) where
  | q (x : Rat)
  | f (x : α)

/-- The inputs of one device function for one MOS in one pass. -/
structure DevIn (α : Type) where
  pol : Pol
  xd : α
  xg : α
  xs : α
  xb : α
  /-- the process slots of the device's polarity (three forms: µCox, vt0, η) -/
  P : List α
  /-- derived leaf symbols: `[θ, T − T0, T]` -/
  Dv : List α
  /-- tech constants of the polarity: `[κ, λ0]`, then the model parameters (`nq` of them) -/
  tc : List (TechVal α)
  wl : Rat
  l : Rat

/-- The device record of the checker. -/
structure DevCheck where
  /-- model parameters per polarity read from the netlist (`Netlist.model`), after `[κ, λ0]` -/
  nq : Nat
  /-- region forms of a device (both passes) -/
  dv : {α : Type} → Ar α → DevIn α → α × α
  /-- channel current of a conducting device in region `tag` (residual pass) -/
  cur : {α : Type} → Ar α → DevIn α → Region → α × α → α
  /-- `(∂I/∂vgs, ∂I/∂vds, ∂I/∂vsb)` of a conducting device in region `tag` (tube pass) -/
  der : {α : Type} → Ar α → DevIn α → Region → α × α → α × α × α
  /-- lower bounds of the region guards of tag `tag` on the tube-pass region forms (each must
  be `> 0`) -/
  guards : Region → Form × Form → List Int
  /-- the overdrive and headroom specs (`dmin`, `margin` fixed point) on the tube-pass region
  forms of a device that is not exempt -/
  spec : Int → Int → Form × Form → Bool
  /-- intrinsic gate capacitances by region tag (spec §13.10): `(centre, radius)` multiples of
  `X = cox·W·L` for the pairs `(g, s)`, `(g, d)`, `(g, b)` -/
  meyer : Region → List (Rat × Rat)
  /-- the record's MOS card tag (`ModelId`): `.level1t` for the reference
  record, `.named` the record's name for another. No default: a record that forgot it would
  silently accept any tag. -/
  tag : ModelId

/-- The netlist's model parameters fit the record (the first conjunct of every `checkCover*`): a
record that reads model parameters (`nq > 0`) needs exactly `nq` of them per polarity in the
netlist; one that reads none ignores the lists. The parameter layout itself is fixed (`7 + nx`:
three process slots per polarity, then `T`, then the external parameters). A record other than
the reference one also needs its own tag on every MOS card (`Netlist.tagsOk`). The soundness
proof does not use this check. -/
def layoutOk {n r nx : Nat} (C : DevCheck) (N : Netlist n r nx) : Bool :=
  (C.nq == 0 || (N.modelN.length == C.nq && N.modelP.length == C.nq)) && N.tagsOk C.tag

/-- A tech value from a netlist source value: a constant, or the form of external parameter
`k` (parameter `7 + k`). -/
def techVal {α : Type} {nx : Nat} (ar : Ar α) (P : List α) : SrcVal nx → TechVal α
  | .const c => .q c
  | .ext k => .f (P.getD (7 + k.val) ar.zero)

/-- The device inputs of MOS `M` from the pass inputs `I`. -/
def devIn {α : Type} {n r nx : Nat} (C : DevCheck) (ar : Ar α) (N : Netlist n r nx)
    (I : Inputs α) (M : Mos n r) : DevIn α :=
  let x := nodeForm ar N I
  let base := match M.pol with | .n => 0 | .p => 3
  { pol := M.pol, xd := x M.d, xg := x M.g, xs := x M.s, xb := x M.b
    P := (List.range 3).map fun j => I.P.getD (base + j) ar.zero
    Dv := [I.TH, I.Tm, I.P.getD tIdx ar.zero]
    tc := [.q (N.tech M.pol).kappa, techVal ar I.P (N.tech M.pol).lambda0] ++
      ((N.model M.pol).take C.nq).map (techVal ar I.P)
    wl := M.wl, l := M.l }

end NetCheck.Dev
