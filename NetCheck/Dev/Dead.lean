import NetCheck.Dead

/-!
# Dead-state check over a device-model record (core only)

The generic form of `NetCheck.Dead.checkDead` (spec §15): the model's off rule comes from a
checker record `DevCheckD` instead of `Level1T`'s threshold. Everything above the device
(candidate point, terminal values, the interval of a difference with its "same source value ⇒
`[0, 0]`" rule, resistors, current sources, capacitors, table lengths, non-empty ranges) is the
existing check's and is not repeated: the generic check calls the same definitions.

What a device function sees (`DevInQ`): the four oriented differences in the order
`σ(Vg − Vs)`, `σ(Vg − Vd)`, `σ(Vs − Vb)`, `σ(Vd − Vb)` as rational intervals over the ranges
(`σ = +1` NMOS, `−1` PMOS), the intervals of its polarity's process slots (`µCox, vt0, η`), of
`T`, its tech values (`κ`, `λ0`, then the model's `nq` parameters from `modelN`/`modelP`), its
`W/L`, `L` and the netlist's `T0`. `offQ` answers: is the channel current exactly zero for every
value in those intervals (the contract obligation `off_cur`, proof side). A model with
subthreshold conduction has no such rule and answers `false` (fails closed).

`level1tD` is the reference record: `offQ` is the existing off rule in both orientations
(`gs.hi ≤ vtLo(sb)` and `gd.hi ≤ vtLo(db)`). The bridge `checkDead_level1tD` says the generic
check at `level1tD` is `checkDead`.
-/

namespace NetCheck.Dev

open NetCheck.Dead

/-- A tech value over the ranges: an exact rational (a constant) or an interval (a ranged
external parameter). -/
inductive TechQ where
  | q (x : Rat)
  | iv (I : Interval)
  deriving DecidableEq, Repr

/-- What a device's off rule sees (module docstring). -/
structure DevInQ where
  /-- `σ(Vg − Vs)` -/
  gs : Interval
  /-- `σ(Vg − Vd)` -/
  gd : Interval
  /-- `σ(Vs − Vb)` -/
  sb : Interval
  /-- `σ(Vd − Vb)` -/
  db : Interval
  /-- process slots of the polarity (`µCox, vt0, η`) -/
  slots : List Interval
  /-- temperature (°C or K as the ranges; the same unit as `T0`) -/
  T : Interval
  /-- tech values: `κ`, `λ0`, then the model's `nq` model parameters -/
  tc : List TechQ
  wl : Rat
  l : Rat
  T0 : Rat

/-- A dead-state checker record for MOS devices with an exact-zero off rule. (Families without
one, e.g. diodes, get their dead statement from a DC leaf with every MOS tagged cutoff and the
other elements smooth, `|I| ≤ ε`; not this record.) Process slots are fixed: `µCox, vt0, η`. -/
structure DevCheckD where
  /-- model parameters per polarity read from `modelN`/`modelP` -/
  nq : Nat
  /-- the off rule: `true` only if the channel current is exactly zero on the whole input -/
  offQ : DevInQ → Bool
  /-- the record's MOS card tag (as `DevCheck.tag`) -/
  tag : ModelId := .level1t

variable {n r nx : Nat}

/-- The layout the generic dead check implements (as `layoutOk` of the DC records): exactly `nq`
model parameters per polarity when `nq > 0`. -/
def layoutOkD (C : DevCheckD) (N : Netlist n r nx) : Bool :=
  (C.nq == 0 || (N.modelN.length == C.nq && N.modelP.length == C.nq)) && N.tagsOk C.tag

/-- Process-slot intervals of a polarity, in slot order. -/
def slotIvs (R : Ranges nx) (pol : Pol) : List Interval :=
  [(procR R pol).mucox, (procR R pol).vt0, (procR R pol).eta]

/-- A source value as a tech value: a constant exactly, a ranged parameter as its interval. -/
def techQ (R : Ranges nx) : SrcVal nx → TechQ
  | .const c => .q c
  | .ext k => .iv (extIv R k)

/-- Tech values of a polarity for a record reading `nq` model parameters. -/
def techIvs (nq : Nat) (N : Netlist n r nx) (R : Ranges nx) (pol : Pol) : List TechQ :=
  [.q (N.tech pol).kappa, techQ R (N.tech pol).lambda0] ++ ((N.model pol).take nq).map (techQ R)

/-- The device input of a MOS at the candidate point. -/
def devInQ (C : DevCheckD) (N : Netlist n r nx) (R : Ranges nx) (cand : List (SrcVal nx))
    (pol : Pol) (d g s b : Node n r) (wl l : Rat) : DevInQ :=
  let t := termVal N cand
  { gs := diffIv R pol (t g) (t s), gd := diffIv R pol (t g) (t d)
    sb := diffIv R pol (t s) (t b), db := diffIv R pol (t d) (t b)
    slots := slotIvs R pol, T := R.T, tc := techIvs C.nq N R pol, wl := wl, l := l
    T0 := N.T0 }

/-- Element `e` is dead at the candidate point over the ranges, with the record's off rule for a
MOS. -/
def deadElemBD (C : DevCheckD) (N : Netlist n r nx) (R : Ranges nx) (cand : List (SrcVal nx)) :
    Elem n r nx → Bool
  | .mos _ _ pol d g s b wl l => C.offQ (devInQ C N R cand pol d g s b wl l)
  | e => deadElemB N R cand e

/-- The generic dead-state check: `checkDead` with the record's off rule and its layout. -/
def checkDeadD (C : DevCheckD) (N : Netlist n r nx) (R : Ranges nx) (cand : List (SrcVal nx)) :
    Bool :=
  layoutOkD C N && N.plainVals && N.nodeNames.length == n && N.rails.length == r && cand.length == n &&
    rangesNonempty R && N.elems.all (deadElemBD C N R cand)

/-- `Level1T`'s threshold lower bound from a device input and an exact `κ = k`:
`vt0.lo − kt + mulLo(η, S)` with `kt = κ·(T.hi − T0)` for `κ ≥ 0`, else `κ·(T.lo − T0)` (as
`vtLo`). -/
def vtLoQ (di : DevInQ) (k : Rat) (S : Interval) : Rat :=
  let kt := if 0 ≤ k then k * (di.T.hi - di.T0) else k * (di.T.lo - di.T0)
  (di.slots.getD 1 ⟨0, 0⟩).lo - kt + mulLo (di.slots.getD 2 ⟨0, 0⟩) S

/-- The reference record: `Level1T`'s exact-zero cutoff in both orientations. `κ` must be an
exact rational (it always is: `Tech.kappa` is a constant), else `false`. -/
def level1tD : DevCheckD where
  nq := 0
  offQ di := match di.tc.head? with
    | some (.q k) => decide (di.gs.hi ≤ vtLoQ di k di.sb) && decide (di.gd.hi ≤ vtLoQ di k di.db)
    | _ => false

theorem deadElemBD_level1tD (N : Netlist n r nx) (R : Ranges nx) (cand : List (SrcVal nx))
    (e : Elem n r nx) : deadElemBD level1tD N R cand e = deadElemB N R cand e := by
  cases e with
  | mos _ _ pol d g s b wl l =>
      cases pol <;> rfl
  | res => rfl
  | isrc => rfl
  | cap => rfl

/-- Bridge: the generic check at the reference record is `checkDead`. -/
theorem checkDead_level1tD (N : Netlist n r nx) (R : Ranges nx) (cand : List (SrcVal nx)) :
    checkDeadD level1tD N R cand = checkDead N R cand := by
  have h : N.elems.all (deadElemBD level1tD N R cand) = N.elems.all (deadElemB N R cand) := by
    congr 1
    funext e
    exact deadElemBD_level1tD N R cand e
  unfold checkDeadD checkDead
  rw [h]
  rfl

end NetCheck.Dev
