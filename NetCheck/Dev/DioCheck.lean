import NetCheck.Data

/-!
# Diode records of the checker (spec §17): the shape of a diode's values

A diode carries its values as a list (`NetCheck.Dio.vals`), read by the netlist's diode law by
position; in the trusted law a missing value reads as `0`, so a short list is a different (and
usually meaningless) diode, not an error. The checker record of a diode law says which lists
the law accepts (`valsOk`); every check that admits a netlist with diodes requires it of each
diode, so no module with a malformed diode can be produced.
-/

namespace NetCheck.Dev

/-- The checker side of a diode law: the shape of an admissible value list. -/
structure DioCheck where
  /-- the value list is of the law's shape (arity, which positions must be constants) -/
  valsOk : {nx : Nat} → List (SrcVal nx) → Bool

/-- The Shockley law's shape (§17.1): exactly five values `[lnIs, xn, c, ceg, lnA]`, `lnIs` a
constant or an external parameter, the other four constants. -/
def shockleyDio : DioCheck where
  valsOk vs := vs.length == 5 && (vs.drop 1).all fun v => match v with
    | .const _ => true
    | .ext _ => false

end NetCheck.Dev
