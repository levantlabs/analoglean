/-
Phase margin in degrees (docs/net-checker-spec.md §13.13): the rational check
`degOk t θ us`, which proves `θ·π/180 < arctan t` (soundness: `NetSound.Degrees.degOk_sound`,
`AnalogLean/Net/Sound/Degrees.lean`). Exact core `Rat` arithmetic; bit-exact with `gen/net/degrees.py`.

With `x₀ = t`, each witness `uᵢ` must satisfy `0 ≤ uᵢ < 1` and `2·uᵢ ≤ xᵢ₋₁·(1 − uᵢ²)` (then
`2·arctan uᵢ = arctan(2uᵢ/(1 − uᵢ²)) ≤ arctan xᵢ₋₁`), `xᵢ = uᵢ`; finally
`θ·3.141593 ≤ 180·2^k·P(x_k)` with `P(x) = x − x³/3 + x⁵/5 − x⁷/7 ≤ arctan x` for `x ≥ 0` and
`π < 3.141593`. Core only: imports nothing outside Lean core.
-/
namespace NetCheck

/-- `P(x) = x − x³/3 + x⁵/5 − x⁷/7`, a lower bound of `arctan x` for `x ≥ 0`. -/
def atanLo (x : Rat) : Rat :=
  let x2 := x * x
  x * (1 - x2 * (1 / 3 - x2 * (1 / 5 - x2 / 7)))

/-- The halving chain from `x`: `some x_k` when every witness passes, else `none`. -/
def halvings : Rat → List Rat → Option Rat
  | x, [] => some x
  | x, u :: us =>
    if decide (0 ≤ u) && decide (u < 1) && decide (2 * u ≤ x * (1 - u * u)) then halvings u us
    else none

/-- The upper bound `3.141593` of `π` (Mathlib `Real.pi_lt_d6`). -/
def piHi6 : Rat := 3141593 / 1000000

/-- `degOk t θ us`: `θ > 0`, the halving chain from `t` passes, its end `x_k ≥ 0` (needed when
`k = 0`: `P(x) ≥ arctan x` for `x < 0`), and `θ·3.141593 ≤ 180·2^k·P(x_k)` (`k` the number of
witnesses). -/
def degOk (t θ : Rat) (us : List Rat) : Bool :=
  decide (0 < θ) &&
    match halvings t us with
    | some x => decide (0 ≤ x) && decide (θ * piHi6 ≤ 180 * ((2 ^ us.length : Nat) : Rat) * atanLo x)
    | none => false

end NetCheck
