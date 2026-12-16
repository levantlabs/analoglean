import NetCheck.Data

/-!
# Fit data of a fitted MOS card (trusted data layout; core only)

One `FitData` is one local fit of one MOS card's drain terminal current: a window (a closed box) in the
card's NMOS-normalised bias `u = (vgs, vds, vbs)` and a quadratic polynomial in the centred
coordinates `x = vgs − g0`, `y = vds − d0`, `z = vbs − b0`, with error bands. Its meaning (what a
device function must satisfy) is `Net.LocalFit` (`AnalogLean/Net/Dev/LocalFit.lean`).

Units: voltages V, current µA, conductances µS (µA/V). `vbs = vb − vs` (not `vsb`).

NMOS-normalised (mirrored) convention. The fitted function `f` is the current of the mirrored
device: for an NMOS card, `f(u)` is the drain terminal current (into the drain) at bias `u`;
for a PMOS card, `f(u) = −Id(−u)`, where `Id(w)` is the physical drain terminal current into the
PMOS drain at the physical bias `w = (vgs, vds, vbs)`. The drain terminal current includes the
drain junction current, so the derivatives of `f` include the junction conductances. So a PMOS in saturation has `vgs`, `vds` of the mirrored
bias positive and `f > 0`, and the semantics stamps `sgn pol · f(fitBias …)` (`Net.elemOutF`) as
the current into the drain. The derivatives of `f` in the mirrored coordinates enter
unnegated (positive for an on device in either polarity). The fitter's derivative evidence is
the simulator's channel gm, gds, gmbs, which differ from the partials of `f` by the junction
conductances (gbd, gbs) and any gate conductances; the fitter records the largest |gbd| and
|gbs| on each window and adds them to the derivative bands. The fitter samples a PMOS at mirrored biases by applying `−u` to it and
stores `−(current into its drain)`; its test compares the stamped current with ngspice's drain
current in the circuit.

The data are rationals copied from the fit file; nothing here constrains them (a negative band
or half-width makes `LocalFit` unsatisfiable or the window empty; the theorem template states
non-vacuity separately, `Net.FitsAllF`).
-/

namespace NetCheck

/-- One local fit: centre `(g0, d0, b0)`, half-widths `(hg, hd, hb)`, the ten coefficients of
`P = c0 + cg·x + cd·y + cb·z + cgg·x² + cgd·x·y + cdd·y² + cgb·x·z + cdb·y·z + cbb·z²`, and the
bands: `epsI` on the current (µA), `epsGm`, `epsGds`, `epsGmb` on its derivatives in
`vgs`, `vds`, `vbs` (µS). -/
structure FitData where
  g0 : Rat
  d0 : Rat
  b0 : Rat
  hg : Rat
  hd : Rat
  hb : Rat
  c0 : Rat
  cg : Rat
  cd : Rat
  cb : Rat
  cgg : Rat
  cgd : Rat
  cdd : Rat
  cgb : Rat
  cdb : Rat
  cbb : Rat
  epsI : Rat
  epsGm : Rat
  epsGds : Rat
  epsGmb : Rat
  deriving DecidableEq, Repr

/-- The fit table of a netlist: pairs (MOS card name, its windows). -/
abbrev FitTable := List (String × List FitData)

/-- Every window listed for the card named `nm`, from every entry with that name, in order.
A card with no entry has no window. -/
def fitsOf (fits : FitTable) (nm : String) : List FitData :=
  (fits.filter (fun q => q.1 == nm)).flatMap (·.2)

end NetCheck
