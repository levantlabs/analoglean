import NetCheck.Dev.Dead

/-!
# The dead-state record of the second device model `Level1Lin`

`NetCheck.Dev.level1linD`: `Level1Lin` shares `Level1T`'s threshold and exact-zero cutoff, so its
off rule is `level1tD`'s (both orientations against the threshold's lower bound); it reads one
model parameter per polarity (the mobility slope), which the off rule does not need.
Contract: `NetSound.level1linContractD` (`AnalogLean/Net/Dev/Level1LinDead.lean`).
-/

namespace NetCheck.Dev

/-- The dead-state record of `Level1Lin`: `level1tD`'s off rule, one model parameter. -/
def level1linD : DevCheckD where
  nq := 1
  offQ := level1tD.offQ
  tag := .named "level1lin"

end NetCheck.Dev
