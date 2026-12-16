import NetCheck.Data

/-!
# Coordinate fit tables of the PVT-box kind (trusted data layout; core only)

The data of a fit whose window centre and coefficients are polynomials in the normalised
coordinates of a parameter point (spec §18.8). The meaning of every field (what a device family must satisfy) is in
`AnalogLean/Net/Dev/LocalFit.lean`: `Net.coordVal`, `Net.normCoord`, `NetCheck.CPoly.eval`,
`NetCheck.FitDataC.atPt`, `Net.FitsAllFP`, `Net.MeetsWindowsFC`. The types live here, in Lean
core, so that the checker and the generated module's `fits` literal can use them; nothing here
constrains the data (the checker's `fitsOkC` does, spec §18.8 item 1).

Units as `NetCheck.FitData`: voltages V, temperature K, current µA, conductances µS.
-/

namespace NetCheck

/-- A fit coordinate: the temperature (K) or an external parameter. -/
inductive Coord (nx : Nat) | temp | ext (k : Fin nx)
  deriving DecidableEq, Repr

/-- A polynomial in the normalised coordinates: a list of monomials, each an exponent list
(positional over the coordinates) with a rational coefficient. -/
abbrev CPoly := List (List Nat × Rat)

/-- One fit whose centre and coefficients are polynomials in the normalised coordinates.
`coords`: each coordinate with its `(mid, half)`; the normalised coordinate is
`(x(p) − mid) / half`.
`terms`: monomials `x^i y^j z^k` in the centred, unscaled bias `x = vgs − g0(p)`,
`y = vds − d0(p)`, `z = vbs − b0(p)` (V), each with a coefficient polynomial (µA / V^(i+j+k)).
Half-widths and bands are constant. -/
structure FitDataC (nx : Nat) where
  coords : List (Coord nx × Rat × Rat)
  g0 : CPoly
  d0 : CPoly
  b0 : CPoly
  hg : Rat
  hd : Rat
  hb : Rat
  terms : List ((Nat × Nat × Nat) × CPoly)
  epsI : Rat
  epsGm : Rat
  epsGds : Rat
  epsGmb : Rat
  deriving DecidableEq, Repr

/-- The coordinate fit table of a netlist: pairs (MOS card name, its windows). -/
abbrev FitTableC (nx : Nat) := List (String × List (FitDataC nx))

/-- Every window listed for the card named `nm`, from every entry with that name, in order.
A card with no entry has no window. -/
def fitsOfC {nx : Nat} (fits : FitTableC nx) (nm : String) : List (FitDataC nx) :=
  (fits.filter (fun q => q.1 == nm)).flatMap (·.2)

end NetCheck
