import AnalogLean.Net.Sound.Fixed
import AnalogLean.Net.Sound.Form
import AnalogLean.Net.Sound.QForm
import AnalogLean.Net.Sound.Theta
import AnalogLean.Net.Sound.Device
import AnalogLean.Net.Sound.Assembly
import AnalogLean.Net.Sound.Jacobian
import AnalogLean.Net.Sound.Matrix
import AnalogLean.Net.Sound.Cover
import AnalogLean.Net.Sound.Leaf
import AnalogLean.Net.Sound.GainForms
import AnalogLean.Net.Sound.GainRHS
import AnalogLean.Net.Sound.Gain
import AnalogLean.Net.Sound.Nonempty
import AnalogLean.Net.Sound.ForcedInputs
import AnalogLean.Net.Sound.Forced

/-!
# Soundness of the netlist checker

Re-exports every file of `AnalogLean/Net/Sound/`. The final theorems are
`NetSound.checkCover_sound` (from `checkCover N R Sp t = true`) and `NetSound.checkCert_sound`
(from `checkCert N R Sp s = true`, a certificate text), in `Sound/Leaf.lean`; with gain
(spec §9), `NetSound.checkCoverGain_sound` and `NetSound.checkGCert_sound` in `Sound/Gain.lean`;
output-forced (spec §12, gain form 3), `NetSound.checkCoverForced_sound` and
`NetSound.checkFCert_sound` (conclusion `Net.MeetsForced`) in `Sound/Forced.lean`.
-/
