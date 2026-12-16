import AnalogLean.Net.Dev.Models.Shockley
import AnalogLean.Net.Dev.DeadXSound

/-!
# The Shockley diode law meets the dead-state contract

`Net.Dev.Shockley.model` carries exactly zero current at zero branch voltage, clamps included, so
the dead-state check with diodes (`NetSound.checkDeadX_soundM`) applies to it.
-/

namespace NetSound

theorem shockleyContractDioD : ContractDioD Net.Dev.Shockley.model :=
  ⟨fun q T => Net.Dev.Shockley.cur_zero q T⟩

end NetSound
