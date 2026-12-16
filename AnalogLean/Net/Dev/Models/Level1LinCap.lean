import AnalogLean.Net.Dev.Models.Level1Lin
import AnalogLean.Net.Dev.FreqS2Sem

/-!
# The capacitance model of `Level1Lin` (trusted definition)

`Level1Lin`'s gate capacitances are `Level1T`'s (`level1tCap`) evaluated on the base record
`P.base`: Meyer's boxes by the region of the overdrive `vgs − vt(P.base, T, vsb)` and `vds`, as
the terminal matrix of the three two-terminal capacitors gate–source, gate–drain, gate–bulk,
scale `X = cox·wl·l·l` (`cvals 0 = cox`, F/µm²; no `dvals`). The mobility slope does not
enter: Meyer's capacitances do not depend on `k`. Same shape (`ncv = 1`, `ndv = 0`), same
limits as `level1tCap` (no junction or overlap capacitances in the set; overlaps and explicit
capacitors are in `capM`).
-/

namespace Net.Dev.Level1Lin

open Net

/-- `Level1Lin`'s capacitance model: `level1tCap` on `P.base`. -/
noncomputable def capModel : CapModel model where
  ncv := 1
  ndv := 0
  adm P T b g M := level1tCap.adm P.base T b g M

end Net.Dev.Level1Lin
