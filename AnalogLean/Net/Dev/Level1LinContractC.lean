import AnalogLean.Net.Dev.ContractC
import AnalogLean.Net.Dev.Level1LinContract
import AnalogLean.Net.Dev.Models.Level1LinCap

/-! # The capacitance contract of `Level1Lin` (from `level1tContractC` on `P.base`) -/

namespace NetSound

open Net

/-- `level1lin`'s Meyer table (the same `meyerTab`) meets the capacitance contract over
`Level1Lin.capModel`. -/
theorem level1linContractC : ContractC level1linContract Net.Dev.Level1Lin.capModel where
  shape := ⟨rfl, rfl⟩
  meyer_len := level1tContractC.meyer_len
  guard_fwd P T b tag h := level1tContractC.guard_fwd P.base T b tag h
  meyer_box P T b tag g M h hM := level1tContractC.meyer_box P.base T b tag g M h hM
  adm_nonempty P T b g hx := level1tContractC.adm_nonempty P.base T b g hx

end NetSound
