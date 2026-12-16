import NetCheck.Dev.Dead
import NetCheck.Dev.DioCheck

/-!
# Dead-state check with extra two-terminal branches (core only, spec §15 with §16/§17)

`checkDeadX C N R cand`: `checkDeadD` for a netlist that may carry ranged resistors (`resx`) and
diodes (`diodes`): instead of `plainVals` it requires
* no vt0 offsets (`vtOff = []`; a MOS with an offset would need its `vt0` slot widened by the
  offset's interval; not implemented) and no gain-factor offsets (`betaOff = []`),
* every diode's value list of the shape the diode model's checker record accepts
  (`Dc.valsOk`; `shockleyDio`: five, all constants but `lnIs`), so that no module states a diode
  whose missing values the law would read as 0 (the soundness does not need it: `ContractDioD`
  holds for every record), and
* every extra branch's two ends at the same candidate source value (`branchesDead`): its branch
  voltage is exactly 0, and every branch law carries no current at zero voltage (`g·0` for a
  ranged resistor; for a diode, the diode model's contract `ContractDioD`, which the Shockley law
  meets with `exp ψ − exp ψ`, clamps included).
Everything else is `checkDeadD`'s.
-/

namespace NetCheck.Dev

open NetCheck.Dead

variable {n r nx : Nat}

/-- Every extra branch has both ends at the same candidate source value. -/
def branchesDead (N : Netlist n r nx) (cand : List (SrcVal nx)) : Bool :=
  (N.resx.all fun x => decide (termVal N cand x.a = termVal N cand x.b)) &&
    N.diodes.all fun d => decide (termVal N cand d.a = termVal N cand d.b)

/-- The dead-state check with extra branches (module docstring). -/
def checkDeadX (C : DevCheckD) (Dc : DioCheck) (N : Netlist n r nx) (R : Ranges nx)
    (cand : List (SrcVal nx)) : Bool :=
  layoutOkD C N && N.vtOff.isEmpty && N.betaOff.isEmpty && N.diodes.all (fun d => Dc.valsOk d.vals) &&
    branchesDead N cand &&
    N.nodeNames.length == n && N.rails.length == r && cand.length == n && rangesNonempty R &&
    N.elems.all (deadElemBD C N R cand)

end NetCheck.Dev
