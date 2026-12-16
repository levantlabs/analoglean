import NetCheck.Leaf
import NetCheck.Parse

/-!
# Netlist checker: the cover (spec §7)

The root box is computed from the ranges (spec §4.2: `from_ratio_dn` of each lower end,
`from_ratio_up` of each upper end, in parameter order). A split of parameter `dim` at `cut`
requires `dim` to be a parameter and `lo_dim < cut < hi_dim`; the children get the closed boxes
`[lo_dim, cut]` and `[cut, hi_dim]`. At most `maxSplits = 200` splits on a root-to-leaf path
(spec §8). The cover passes iff every split is valid and every leaf passes `checkLeaf` with its
box. Boxes are lists of `(lo, hi)` pairs in parameter order (`Box`).
-/

namespace NetCheck

/-- The root box of the ranges (spec §4.2), one pair per entry of `Ranges.params`. -/
def rootBox {nx : Nat} (R : Ranges nx) : Box :=
  R.params.map fun I => (fromRatioDn I.lo.num I.lo.den, fromRatioUp I.hi.num I.hi.den)

/-- A split of parameter `dim` at `cut` is valid: `dim` is a coordinate of the box and
`lo_dim < cut < hi_dim`. -/
def splitOk (B : Box) (dim : Nat) (cut : Int) : Bool :=
  match B[dim]? with
  | some p => decide (p.1 < cut) && decide (cut < p.2)
  | none => false

/-- Lower child box: the upper end of `dim` becomes `cut`. -/
def lowerBox (B : Box) (dim : Nat) (cut : Int) : Box :=
  B.set dim ((B.getD dim (0, 0)).1, cut)

/-- Upper child box: the lower end of `dim` becomes `cut`. -/
def upperBox (B : Box) (dim : Nat) (cut : Int) : Box :=
  B.set dim (cut, (B.getD dim (0, 0)).2)

/-- Check a tree over box `B` with at most `k` more splits allowed on the path. -/
def checkTree {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) : Nat → Tree → Box → Bool
  | _, .leaf d, B => checkLeaf N B d Sp
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkTree N Sp k lo (lowerBox B dim cut) &&
      checkTree N Sp k hi (upperBox B dim cut)

/-- `lo ≤ hi` of a range, exactly in the rationals (`lo.num·hi.den ≤ hi.num·lo.den`); the
fixed-point root box could pass with `lo > hi` by less than `1/D`, which would make the
parameter set empty and the theorem vacuous. -/
def intervalOk (I : Interval) : Bool := decide (I.lo.num * I.hi.den ≤ I.hi.num * I.lo.den)

/-- The ranges have one interval per external parameter and every interval has `lo ≤ hi`
exactly (the Python ranges loader rejects `lo > hi`). -/
def rangesOk {nx : Nat} (R : Ranges nx) : Bool :=
  R.ext.length == nx && R.params.all intervalOk

/-- The cover check (spec §7): the ranges are well formed (`rangesOk`), and the tree, from the
root box of the ranges, passes `checkTree` with the split limit of spec §8. -/
def checkCover {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (t : Tree) :
    Bool :=
  specSignsOk N Sp && N.plainVals && rangesOk R && checkTree N Sp Parse.maxSplits t (rootBox R)

/-- Parse a certificate text (spec §8.1) and check it; a text that does not parse fails. -/
def checkCert {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (s : String) :
    Bool :=
  match parseCert s with
  | some t => checkCover N R Sp t
  | none => false

end NetCheck
