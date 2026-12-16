import NetCheck.Data

/-!
# Dead-state check (core only)

`checkDead N R cand`: the candidate point `cand` (one value per free node: a rational constant or
a ranged source `.ext k`) is a *dead* state of `N` at every parameter point of `R`: every element
carries zero current there. Exact rational arithmetic, no fixed point, no search.

Per element (terminal values are source values: ground is `.const 0`, a rail its value, a free
node its candidate value):
* MOS of polarity `pol` (sign `σ = +1` NMOS, `−1` PMOS): for both channel terminals `X ∈ {s, d}`,
  the upper end of the interval of `σ·(Vg − VX)` is at most `vtLo`, a lower bound of the
  threshold `vt0 − kappa·(T − T0) + eta·σ·(VX − Vb)` over the ranges. Interval of a difference
  `σ·(a − b)`: `[0, 0]` if `a` and `b` are the same source value, else from the two intervals.
  This is `Level1T`'s off rule (cutoff, exactly zero current, when the gate drive is at most
  `vt`). It is specific to a model with an exact-zero cutoff; see spec §15.2.
* resistor: both ends the same source value;
* current source: value `.const 0`;
* capacitor: nothing.
Plus: the netlist's tables have the lengths its type says (`nodeNames` `n`, `rails` `r`, as every
other checker), `cand` has one entry per free node, and every interval of `R` is non-empty (so
the statement is never vacuous).
-/

namespace NetCheck.Dead

variable {n r nx : Nat}

/-- Interval of external parameter `k` (`⟨0, 0⟩` if `R.ext` is too short, as the semantics). -/
def extIv (R : Ranges nx) (k : Fin nx) : Interval :=
  match R.ext[k.val]? with
  | some I => I
  | none => ⟨0, 0⟩

/-- Interval of a source value over the ranges. -/
def ivOf (R : Ranges nx) : SrcVal nx → Interval
  | .const c => ⟨c, c⟩
  | .ext k => extIv R k

/-- Source value of a terminal at the candidate point. -/
def termVal (N : Netlist n r nx) (cand : List (SrcVal nx)) : Node n r → SrcVal nx
  | .gnd => .const 0
  | .rail j => N.railVal j
  | .free i => cand.getD i.val (.const 0)

/-- Interval of `a − b`. -/
def subIv (A B : Interval) : Interval := ⟨A.lo - B.hi, A.hi - B.lo⟩

/-- Interval of `σ·(a − b)` (`[0, 0]` when `a = b` as source values). -/
def diffIv (R : Ranges nx) (pol : Pol) (a b : SrcVal nx) : Interval :=
  if a = b then ⟨0, 0⟩
  else match pol with
    | .n => subIv (ivOf R a) (ivOf R b)
    | .p => subIv (ivOf R b) (ivOf R a)

def rmin (a b : Rat) : Rat := if a ≤ b then a else b

/-- Lower bound of `e·v` for `e ∈ E`, `v ∈ V`. -/
def mulLo (E V : Interval) : Rat :=
  rmin (rmin (E.lo * V.lo) (E.lo * V.hi)) (rmin (E.hi * V.lo) (E.hi * V.hi))

/-- Process ranges of a polarity. -/
def procR (R : Ranges nx) : Pol → ProcRange
  | .n => R.nmos
  | .p => R.pmos

/-- Lower bound of the threshold `vt0 − kappa·(T − T0) + eta·vsb` over the ranges, for `vsb` in
the interval `S`. -/
def vtLo (N : Netlist n r nx) (R : Ranges nx) (pol : Pol) (S : Interval) : Rat :=
  let k := (N.tech pol).kappa
  let kt := if 0 ≤ k then k * (R.T.hi - N.T0) else k * (R.T.lo - N.T0)
  (procR R pol).vt0.lo - kt + mulLo (procR R pol).eta S

/-- Off rule for one orientation (source terminal `x`): `σ·(Vg − Vx) ≤ vt(σ·(Vx − Vb))` over the
ranges. -/
def offSide (N : Netlist n r nx) (R : Ranges nx) (pol : Pol) (g x b : SrcVal nx) : Bool :=
  decide ((diffIv R pol g x).hi ≤ vtLo N R pol (diffIv R pol x b))

/-- Element `e` is dead at the candidate point over the ranges. -/
def deadElemB (N : Netlist n r nx) (R : Ranges nx) (cand : List (SrcVal nx)) :
    Elem n r nx → Bool
  | .mos _ _ pol d g s b _ _ =>
      let t := termVal N cand
      offSide N R pol (t g) (t s) (t b) && offSide N R pol (t g) (t d) (t b)
  | .res _ a b _ => decide (termVal N cand a = termVal N cand b)
  | .isrc _ _ _ val => decide (val = .const 0)
  | .cap .. => true

/-- Every interval of the ranges is non-empty. -/
def rangesNonempty (R : Ranges nx) : Bool :=
  let ok := fun (I : Interval) => decide (I.lo ≤ I.hi)
  ok R.nmos.mucox && ok R.nmos.vt0 && ok R.nmos.eta && ok R.pmos.mucox && ok R.pmos.vt0 &&
    ok R.pmos.eta && ok R.T && R.ext.all ok

/-- The dead-state check (module docstring). -/
def checkDead (N : Netlist n r nx) (R : Ranges nx) (cand : List (SrcVal nx)) : Bool :=
  N.plainVals && N.nodeNames.length == n && N.rails.length == r && cand.length == n &&
    rangesNonempty R &&
    N.elems.all (deadElemB N R cand)

/-- The dead candidate lies outside a DC spec's node windows at some node: for some free node `i`
the candidate's interval over the ranges lies strictly below `Sp.lo i` or strictly above
`Sp.hi i`. Then a DC solution meeting `Sp` and the dead point are different solutions. -/
def apartDC (Sp : Spec n) (R : Ranges nx) (cand : List (SrcVal nx)) : Bool :=
  (List.finRange n).any fun i =>
    let I := ivOf R (cand.getD i.val (.const 0))
    decide (I.hi < Sp.lo i) || decide (Sp.hi i < I.lo)

end NetCheck.Dead
