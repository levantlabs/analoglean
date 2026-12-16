import NetCheck.Cover
import NetCheck.Parse

/-!
# The slice cover of a sliced confinement claim

`NetCheck.checkSliceCover R Rs t`: the slices `Rs` (parameter ranges) cover the ranges `R`. The
witness `t` is a split tree over `R.params` with rational cuts, exact (no fixed point): a split
of parameter `dim` at `cut` (`lo ≤ cut ≤ hi`) gives `[lo, cut]` and `[cut, hi]`; a leaf `k`
requires `Rs[k].params` to equal its box exactly and `Rs[k].ext` to have `nx` entries. Each
slice's confinement is an ordinary `checkCCert` on `Rs[k]`, separately.
-/

namespace NetCheck

/-- A split tree over the parameter box whose leaves name slices. -/
inductive SliceTree where
  | split (dim : Nat) (cut : Rat) (lo hi : SliceTree)
  | leaf (k : Nat)
  deriving Repr

/-- The tree covers the box `Bx` with the slices `Rs`. -/
def pcoverOk {nx : Nat} (Rs : List (Ranges nx)) : Nat → SliceTree → List Interval → Bool
  | _, .leaf k, Bx =>
    match Rs[k]? with
    | some Rk => Rk.params == Bx && Rk.ext.length == nx
    | none => false
  | 0, .split _ _ _ _, _ => false
  | f + 1, .split dim cut lo hi, Bx =>
    match Bx[dim]? with
    | some I =>
      decide (I.lo ≤ cut) && decide (cut ≤ I.hi) &&
        pcoverOk Rs f lo (Bx.set dim ⟨I.lo, cut⟩) && pcoverOk Rs f hi (Bx.set dim ⟨cut, I.hi⟩)
    | none => false

/-- **The slice cover check**: the ranges are well formed and the tree covers them with the
slices. -/
def checkSliceCover {nx : Nat} (R : Ranges nx) (Rs : List (Ranges nx)) (t : SliceTree) : Bool :=
  rangesOk R && pcoverOk Rs Parse.maxSplits t R.params

end NetCheck
