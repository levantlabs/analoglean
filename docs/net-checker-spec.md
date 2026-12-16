# Netlist DC checker — bit-exact specification

Status: normative. The Lean checker (`NetCheck/`) implements this document, and so does the
Python reference (`gen/net/check.py` with `gen/net/fixed.py`, `gen/net/affine.py`, the
certificate reader and cover check `gen/net/cert.py`, and the input loaders
`gen/net/netlist.py`, `gen/net/ranges.py`), which was written alongside it. An implementation
written only from this document must give the same `ok`, the same failure stage and the same
integers (windows, headroom bounds, B, ρ; with a gain spec also Bg, Rg and the gain bound, §9).
`ops` (§3.7, §6.10) is a cost measure and is also defined exactly.

The document was written from an earlier mathematical design note (not published); §10 lists
every place where it refines that design (each refinement is inside the design's framework, and
its soundness is part of the Lean proof) and the options that switch the refinements on.

Notation: `⌊·⌋`, `⌈·⌉` floor and ceiling; `//` integer division rounding toward −∞ (Python);
all quantities are mathematical integers (unbounded) unless said otherwise.

**The normative check** is the variant `rule = tight`, `aux = true`, `quad = true` (quadratic
forms in the residual pass, §3.8 and §6.5; tight products, §3.4–3.5; device remainder symbols,
§5.4) with the constants `q = 9/10`, `η = 1/10`. This is the check the Lean checker
implements, the default of `check.Settings` and of the command line, and the only variant a
conforming checker must accept. The other combinations of `rule`/`aux`/`quad` are
**non-normative**: they are kept for measurements, and `cli check` rejects a certificate
naming one unless `--allow-non-normative` is given.

## 1. What a passing check means

For a netlist `N` with unknown node voltages `x ∈ ℝⁿ` and a parameter vector `p ∈ ℝᵐ`, let
`F(x, p) ∈ ℝⁿ` be the sum of the currents leaving each unknown node (§5). A leaf is a closed
box `P` of parameters plus certificate data. If `check_leaf` accepts it then for every
`p ∈ P` (with `θ = (T/T0)^(−3/2)` at the temperature `T = p_T`):

- with `c(p) = c0 + S·(p − p0) + s_θ·(θ − θm)` the map `g(y) = y − C·F(c(p) + y, p)`
  maps the tube `{|y_i| ≤ w_i}` into `{|y_i| ≤ (1 − η)·w_i}` and is a contraction there in
  the `w`-weighted max norm (factor ≤ q), so `F(·, p)` has exactly one zero `x*(p)` in
  `c(p) + tube`;
- every MOS is, at every point of the tube, in the region named by its tag;
- every MOS not declared triode-by-design has `vgs − vt ≥ d_min` and
  `vds − (vgs − vt) ≥ margin` at every point of the tube, hence at `x*(p)`;
- any zero `z` of `F(·, p)` with `|z_i − x*_i(p)| ≤ η·w_i` for all `i` equals `x*(p)`
  (it lies in the tube because `x*` lies in the `(1 − η)` tube).

Argument (for the Lean proof): every entry of `I − C·J(z, p)` is bounded in absolute value
by `B` (§6.4) for every `z` in the tube and `p ∈ P`, because each entry of `J` is an affine
form over symbols that range over `[−1, 1]`; by the mean-value theorem applied row by row
(each row of the averaged Jacobian along a segment lies in the convex hull of the pointwise
rows), `|g(y) − g(y')| ≤ B·|y − y'|` componentwise; `|g(0)| ≤ ρ` (§6.5). Then
`|g(y)| ≤ ρ + B·w ≤ (1 − η)·w` and `B·w ≤ q·w` (§6.6) give the self-map and the contraction
in the norm `max_i |y_i|/w_i`. Inside the tube every device stays in its tagged region, so
`F` is a polynomial there and `J` is its derivative.

A cover (§7) is a binary tree of closed boxes; a passing cover gives the statements above for
every `p` in the root box (each `p` lies in at least one leaf).

## 2. Number format

A number `v` is stored as the integer `V` with `v = V / D`, `D = 10¹²` ("fixed").
Rationals that are part of the input (W/L, λ0/L, κ, conductances) are kept as exact pairs
`(num, den)` of integers with `den > 0`.

Primitive roundings (all exact integer operations):

- `rnd(num, den)` for `den > 0`: `q = (2·num + den) // (2·den)` (nearest, ties up) and the
  exact error `e = |num − q·den|` (`0 ≤ e ≤ den/2`).
- `ceil_div(a, b)` for `b > 0`: `−((−a) // b)`.
- `from_ratio_dn(n, d) = (n·D) // d`, `from_ratio_up(n, d) = ceil_div(n·D, d)`.
- `mul_dn(a, b) = (a·b) // D`, `mul_up = ceil_div(a·b, D)`; `div_dn(a, b) = (a·D) // b`,
  `div_up(a, b) = ceil_div(a·D, b)` with the signs of `a, b` normalised so that `b > 0`.
  (These four are provided by `fixed.py`; the checker itself uses `rnd` and `ceil_div`.)
- `isqrt(n)`: largest `s ≥ 0` with `s² ≤ n`; `isqrt_up(n)`: smallest `s ≥ 0` with `s² ≥ n`.

## 3. Affine forms

A form `A = (c, a[0..L−1], r)` of length `L` with `r ≥ 0` represents every real number
`c/D + Σ_s (a[s]/D)·ε_s + e/D` with `ε_s ∈ [−1, 1]` (the symbols) and `|e| ≤ r`.

Each operation below returns a form that contains the exact result for every value of the
symbols and of the operands' remainders. All sums run over `s = 0..L−1`; operands of a binary
operation have the same length. `rnd` errors are accumulated exactly and rounded up once.

### 3.1 Exact operations

- `add(A, B) = (cA + cB, aA + aB, rA + rB)`, `sub` likewise with `−`, `neg(A) = (−c, −a, r)`.
- `add_const(A, k) = (c + k, a, r)` for a fixed `k`.
- `lo(A) = c − Σ|a[s]| − r`, `hi(A) = c + Σ|a[s]| + r`.

### 3.2 `scale(A, num, den)` — multiply by the rational `num/den` (`den > 0`)

`(c', e0) = rnd(c·num, den)`; for each `s`: `(a'[s], e_s) = rnd(a[s]·num, den)` (a zero
`a[s]·num` gives `0` with error `0`); `r' = ceil_div(|num|·r + e0 + Σ e_s, den)`.

### 3.3 `mul(A, B, "plain")`

With `sA = Σ|aA[s]|`, `sB = Σ|aB[s]|`, all at scale D²:

- centre `(c, e0) = rnd(cA·cB, D)`;
- coefficients `(a[s], e_s) = rnd(cA·aB[s] + cB·aA[s], D)`;
- `rem = |cA|·rB + |cB|·rA + (sA + rA)·(sB + rB)`;
- `r = ceil_div(rem + e0 + Σ e_s, D)`.

### 3.4 `mul(A, B, "tight")`

With `t_s = aA[s]·aB[s]`, `Pp = Σ_{t_s > 0} t_s`, `Pn = Σ_{t_s < 0} t_s`, `st = Pp − Pn`
(the diagonal terms `t_s·ε_s²` lie in `[Pn, Pp]`; the off-diagonal ones are bounded by
`sA·sB − st`):

- `(c, e0) = rnd(2·cA·cB + Pp + Pn, 2·D)` (scale 2·D²);
- `(a[s], e_s) = rnd(cA·aB[s] + cB·aA[s], D)`;
- `rem2 = 2·(|cA|·rB + |cB|·rA + sA·sB − st + sA·rB + sB·rA + rA·rB) + st`;
- `r = ceil_div(rem2 + e0 + 2·Σ e_s, 2·D)`.

### 3.5 `sqr(A, rule)`

`"plain"`: `mul(A, A, "plain")`. `"tight"`: with `R = Σ|a[s]| + r`
(`(L + e)² ∈ [0, R²]` for `L = Σ a[s]·ε_s`):

- `(c, e0) = rnd(2·c² + R², 2·D)`;
- `(a'[s], e_s) = rnd(2·c·a[s], D)`;
- `r' = ceil_div(4·|c|·r + R² + e0 + 2·Σ e_s, 2·D)`.

### 3.6 `lift(A, Lt, k)`

Pads `a` with zeros to length `Lt ≥ L`. If `k` is given, sets `a[k] = r` and `r = 0` (the
remainder's value `e` is written as `r·ε_k`; sound when symbol `k` is used by no other
quantity, §5.4).

### 3.7 Operation count `ops`

Per call, with `L` the operands' length: `add`, `sub`, `neg`, `scale`, `lo`, `hi`: `L + 2`;
`add_const`: 1; `mul` plain: `2L + 4`; `mul` tight: `3L + 6`; `sqr` tight: `L + 4`
(`sqr` plain counts as `mul` plain); `lift`: 1; `combo` (§5.3): number of terms + 2.
Quadratic forms (§3.8), with `L` the linear length and `nb` the number of quadratic
coefficients: `q_add`, `q_sub`, `q_neg`, `q_scale`, `q_bounds`: `L + nb + 2`;
`q_add_const`, `q_lift`: 1; `q_mul` (also used for squares): `K² + 2L + 2·nb + 8`.
Matrix steps are counted in §6.
The Lean checker (`NetCheck`) does not compute `ops`; `ops` is a cost measure of the Python
reference and takes no part in the verdict.

### 3.8 Quadratic forms (residual pass with `quad`)

Form type: a dense polynomial of degree ≤ 2 in the product symbols (degree 1 in the
linear-only symbols) with integer coefficients at scale D, plus a remainder radius `r ≥ 0`.
Soundness is the same single property as for affine forms: if `x ∈ ⟦A⟧` and `y ∈ ⟦B⟧` for the
same symbol values, then `x ± y`, `x·num/den`, `x·y` are in the result's set; `q_bounds`
encloses `⟦Q⟧` over all symbol values. Each rule below states its remainder.

A quadratic form `Q = (c, a[0..L−1], b[0..nb−1], r)` over `K ≤ L` "product" symbols
represents every number
`c/D + Σ_s (a[s]/D)·ε_s + Σ_{s ≤ t < K} (b[(s,t)]/D)·ε_s·ε_t + e/D`, `|e| ≤ r`, all
`ε ∈ [−1, 1]`. `nb = K·(K+1)/2`; `b` is ordered `(0,0), (0,1), …, (0,K−1), (1,1), …,
(K−1,K−1)`. Symbols `s ≥ K` occur only linearly (device remainder symbols).

- `q_add`, `q_sub`, `q_neg`, `q_add_const`: exact, elementwise (remainders add).
- `q_scale(Q, num, den)`: every coefficient `x` (c, each a, each b) becomes
  `rnd(x·num, den)`; `r' = ceil_div(|num|·r + Σ errors, den)`.
- `q_mul(A, B)` (both operands with `a[s] = 0` for `s ≥ K`; a square is `q_mul(A, A)`),
  exact at scale D² then each coefficient `rnd(·, D)` with errors summed:
  `c = cA·cB`; `a[s] = cA·aB[s] + cB·aA[s]`;
  `b[(s,s)] = cA·bB[(s,s)] + cB·bA[(s,s)] + aA[s]·aB[s]`;
  `b[(s,t)] = cA·bB[(s,t)] + cB·bA[(s,t)] + aA[s]·aB[t] + aA[t]·aB[s]` (`s < t`);
  with `Sa = Σ|a|`, `Sb = Σ|b|`, `M = |c| + Sa + Sb` of each operand:
  `rem = SaA·SbB + SbA·SaB + SbA·SbB + MA·rB + MB·rA + rA·rB` (degree 3 and 4 terms and the
  operands' remainders); `r = ceil_div(rem + Σ errors, D)`.
- `q_lift(Q, Lt, k)`: as `lift` (§3.6) on the linear part; `b` unchanged.
- `q_bounds(Q)`: with `P+ = Σ_s max(b[(s,s)], 0)`, `P− = Σ_s min(b[(s,s)], 0)` (as
  `ε_s² ∈ [0, 1]`) and `Soff = Σ|a| + Σ_{s<t} |b[(s,t)]| + r`:
  `lo = c + P− − Soff`, `hi = c + P+ + Soff`.

### 3.9 Unary functions (`una`)

A unary function is a tag `f` from `UFun`:

| Tag | Meaning `f(x)` (trusted, `AnalogLean/Net/Sound/Unary.lean`) | Smooth domain |
|---|---|---|
| `exp` | `exp(min(x, 128))` | `x ≤ 128` |
| `ln e` (`e ≥ 0`) | `log(max(x, ε))`, `ε = (e + 1)/D` | `x ≥ ε` |
| `recip e` (`e ≥ 0`) | `1 / max(x, ε)`, `ε = (e + 1)/D` | `x ≥ ε` |

Every function is total, so every finite range has a finite enclosure, and `una` never fails.
Inside the smooth domain each `f` is differentiable with a monotone derivative:
`exp' = exp`, `ln' = recip`, and `recip' = −recip²`. Below, `E = e + 1` is the clamp at scale D, and
`fd`/`cd` are `//` and `ceil_div` (§2). `iabs` is the absolute value.
`log2(n)` for a natural `n` is the bit length minus one, with `log2(0) = 0`.

**Contract of the scalar layer.** Each function returns `(lo, hi)` with
`lo ≤ S·f(x/D) ≤ hi`, where `S` is the scale stated with the function.

#### 3.9.1 `exp`

Internal scale `Q = D²`.

- `mulQ(a1, a2, b1, b2)`: with the four products `a_i·b_j`, return
  `(fd(min, Q), cd(max, Q))`.
- `horner(t1, t2, n, s)`: for `i = n, n−1, …, 1` in that order, set `p = mulQ(t1, t2, s.lo, s.hi)` and then
  `s = (Q + fd(p.lo, i), Q + cd(p.hi, i))`.
- `sq_iter(k, s)`: repeat `k` times: `l = max(s.lo, 0)`,
  `s = (fd(l·l, Q), cd(s.hi·s.hi, Q))`.
- `shift(c) = log2(⌊iabs(c) / D⌋) + 2`, so that `|c/D| < 2^(shift − 1)` and
  `|t| ≤ 1/2` below.
- `expQ(c)` encloses `Q·exp(c/D)` as follows:
  1. `k = shift(c)` and `den = D·2^k`.
  2. `t = (fd(c·Q, den), cd(c·Q, den))`.
  3. `s = horner(t.lo, t.hi, 24, (Q, Q))`. This gives the terms `t^j/j!` for `j = 0..24`.
  4. `s = (s.lo − 1, s.hi + 1)` (Taylor remainder, by the bound of Mathlib's `Real.exp_bound` for
     `|t| ≤ 1`: `|t|^25 · 26/(25!·25) ≤ 2^{−25} · 26/(25!·25) < 1/Q`).
  5. Return `sq_iter(k, s)`.
- `expD(c)` encloses `D·exp(min(c/D, 128))`:
  - if `c < −128·D`, return `(0, 1)`;
  - otherwise, with `q = expQ(min(c, 128·D))`, return `(fd(q.lo, D), cd(q.hi, D))`.

#### 3.9.2 `ln` and `recip`

- `newton(x, n, y)`: repeat `n` times:
  1. `q = expQ(y)` and `m = fd(q.lo + q.hi, 2)`;
  2. if `m ≤ 0`, stop with `y`;
  3. otherwise `y = y + fd(x·Q, m) − D`.
- `lnD(x)` encloses `D·log(x/D)` for `x > 0`. For `x ≤ 0` it returns `(0, 0)`, which is never used.
  1. Start value: `y0 = (log2(x) − 39)·693147180560`. The constant is `D·ln 2` rounded; it is not trusted, because only the certificate in step 3 is.
  2. `y = newton(x, 6, y0)`.
  3. If `expQ(y − 2).hi ≤ x·D` and `x·D ≤ expQ(y + 2).lo`, return `(y − 2, y + 2)`.
  4. Otherwise return `(D − cd(D², x), x − D)`, from `1 − 1/u ≤ log u ≤ u − 1`.
  The cost of `lnD` is not bounded by a clamp: `ln` has no upper clamp, so the Newton steps and the
  `exp` certificate work on numbers of the bit length of `x` (polynomial in it; about 46 ms in
  the Python reference at `x = 10^100000`). A certificate controls the arguments it passes.
- `recipD(x) = (fd(D², x), cd(D², x))` encloses `D·(D/x)` for `x > 0`.
- `valD(f, x)` encloses `D·f(x/D)`:
  - `expD(x)` for `exp`;
  - `lnD(max(x, E))` for `ln e`;
  - `recipD(max(x, E))` for `recip e`.
- `derD(f, x)` encloses `D·f'(x/D)` and is used only inside the smooth domain:
  - `expD(x)` for `exp`;
  - `recipD(x)` for `ln e`;
  - `(−cd(D³, x²), −fd(D³, x²))` for `recip e`.

#### 3.9.3 Lift to a form

The lift is the same for affine forms and quadratic forms. It reads only `[lo, hi]`, where:

- for an affine form, `lo = lo(A)` and `hi = hi(A)` (§3.1);
- for a quadratic form, `(lo, hi) = q_bounds(A)` (§3.8).

`smooth(f, lo, hi)` holds when:

- `hi ≤ 128·D` for `exp`;
- `E ≤ lo` for `ln e` and `recip e`.

`plan(f, lo, hi)` returns `(p, num, den, fm, rad)`:

- **Chord mode** (`lo < hi` and `smooth(f, lo, hi)`):
  1. `a = valD(f, lo)` and `b = valD(f, hi)`.
  2. `fa = fd(a.lo + a.hi, 2)`, `fb = fd(b.lo + b.hi, 2)` and `m = max(a.hi − fa, b.hi − fb)`.
  3. `d = (min(dl.lo, dh.lo), max(dl.hi, dh.hi))`, where:
     - for `exp`, `dl = a` and `dh = b` (`exp' = exp`, so the value enclosures are reused);
     - otherwise `dl = derD(f, lo)` and `dh = derD(f, hi)`.

     Because `f'` is monotone on the smooth domain, `d` encloses `f'` on `[lo, hi]`.
  4. `L = hi − lo`, `g = cd(L·(d.hi − d.lo), 4·D)` and `h = fd(g, 2)`.
  5. Return `(lo, fb − fa, L, c, m + (g − h))`, where:
     - `c = fa − h` for `exp` and `recip e`, which are convex;
     - `c = fa + h` for `ln e`, which is concave.
- **Hull mode** (otherwise):
  1. `v = (min(a.lo, b.lo), max(a.hi, b.hi))` with `a = valD(f, lo)` and `b = valD(f, hi)`. This is the range of `f`, because every tag is monotone.
  2. `fm = fd(v.lo + v.hi, 2)`.
  3. Return `(0, 0, 1, fm, v.hi − fm)`.

The result is computed in this operation order:

`una(f, A) = widen(add_const(scale(add_const(A, −p), num, den), fm), rad)`

- `widen(A, k)` adds `k` to the remainder radius.
- For quadratic forms, the operations are `q_add_const`, `q_scale` and `q_widen`.
- In hull mode, `scale(·, 0, 1)` zeroes every coefficient and the remainder, so the result is the constant `fm` with radius `v.hi − fm`.

**Why chord mode is sound.** Let `ℓ(x) = fa + (fb − fa)·(x − lo)/L`.

- *The line and the chord.* `ℓ` differs from the chord of `f` by at most `m` at both ends, so by at most `m` on `[lo, hi]`.
- *The gap to the chord, for convex `f`.* Write `α = s − f'(lo)` and `β = f'(hi) − s`, where `s` is the chord's slope. Then:
  - `0 ≤ chord(x) − f(x) ≤ min(α·(x − lo), β·(hi − x))`;
  - this is at most `L·α·β/(α + β)`;
  - which is at most `L·(α + β)/4 ≤ g/D` (scale D).
- *For concave `f`*, the same bound holds with the signs reversed.

So `f(x)` lies in `ℓ(x) ∓ h ± (m + g − h)`. The rounding of `scale` is inside its own remainder (§3.2).

**Tightness.** The band is `L·Δf'/8` on each side, half of the mid-point mean-value form's `L·Δf'/4`. On the toy diode (`test_unary`), the value remainder halves. The interval Newton contraction factor is dominated by the real variation of `exp` over the box: it goes from 0.55 to 0.46 at ±10 mV and from 0.039 to 0.038 at ±1 mV.

Python reference: `gen/net/unary.py` (`form_una`, `qform_una`), bit-exact with
`NetCheck/Unary.lean`. Vectors: `NetCheckTests/Unary.lean` (`vectors.py unary`). In the pass
arithmetic `Ar` (§5) the operation is the field `una : UFun → α → α`. It is `Form.una` in the tube pass and
`QForm.una K` in the residual pass. No device of `level1t` or `level1lin` calls it; `level1bd`
calls `una(recip 0, ·)` for a ranged bulk-charge factor (§5.4).

## 4. Inputs

### 4.1 Netlist

SPICE subset (`gen/net/netlist.py`): `M d g s b model W= L= [m=]`, `R a b ohms`,
`V a 0 volts`, `I a b amps` (current flows from `a` through the source into `b`); ground
`0`. Grammar: the file is UTF-8; each line is cut at the first `;`, then stripped; empty lines
and lines starting with `*` are comments; a line starting with `+` continues the previous
card; `.end` ends the netlist (any other dot card is rejected); tokens are separated by
whitespace. The card's first letter (`M`, `R`, `V`, `I`, either case) gives its kind; element
and node names are case-sensitive and must be unique. Numbers: `[+-]?(d+.?d*|.d+)([eE][+-]?d+)?`
read exactly; R, V and I values may carry one SPICE suffix (`f p n u m k meg g t`,
case-insensitive, letters after the suffix ignored; `m`/`M` is milli). A suffix starting with
`mil` (SPICE's 25.4·10⁻⁶) and any other letter are rejected with a `NetlistError` naming the
element and the token. `W=`, `L=`, `m=` (keys case-insensitive)
take plain numbers only, W and L in µm: a suffix there (e.g. `L=1u`) is a `NetlistError`
naming the element. Each MOS has polarity `n` or `p` from the ranges file's
`[models]`, `W/L = W·m/L` and `L` as exact rationals. A resistor's value is its conductance
`10⁶/R` µS; a current source's value is in µA; a voltage source's in V.

Fixed nodes: `0` and the positive terminal of every V source. Unknown nodes: every other node
on a drain, gate or source of a MOS or on an R or I terminal, in order of first appearance
in the file (MOS terminals in the order d, g, s). Rejected with `NetlistError(element,
message)`: unknown model, NMOS bulk not at `0`, PMOS bulk not at a fixed node, a V source
whose negative terminal is not `0`, a node fixed twice, drain = source, an unknown node with
no drain/source/R/I terminal or with fewer than two terminals ("floating"), a ranged source
that is not a V or I element, a triode-by-design name that is not a MOS, a duplicate element
name, a geometry suffix. The file hash (`netlist_sha256`) is SHA-256 of the file's raw bytes;
likewise `ranges_sha256` for the ranges TOML.

### 4.2 Parameters and the root box

Parameter order (`Ranges.param_names`): `n.mucox, n.vt0, n.eta, p.mucox, p.vt0, p.eta, T`,
then each `[sources.<name>]` in file order, then the ranged channel-length coefficients:
`lambda0_n` if `[process.n] lambda0` is a range, then `lambda0_p` if `[process.p] lambda0` is a
range. The external parameters (Lean `Ranges.ext`, index `k` = parameter `7 + k`) are the
sources followed by these, then the ranged model parameters (§5.4, "Model parameters": the
parameter `<key>_n` for each key of the device model's parameter list in its order, then
`<key>_p`; a point range `[v, v]` is the constant `v`, as for `lambda0`), then the variables of ranged element values and device offsets
(§16: `[params]` in file order, then the variables `[elements]` and `[devices]` create, in file
order), then the ranged diode saturation currents (§17.5a: `lnis_<model>` in `[diodes]` file
order). `lambda0 = <number>` or a point range `lambda0 = [v, v]` is a
constant (the loader turns a point range into the constant `v`, so the integers equal those of
`lambda0 = v`); `lambda0 = [lo, hi]` with `lo < hi` is ranged. A `[sources.lambda0_n]` or
`[sources.lambda0_p]` is rejected (`RangesError`), and so is `lo > hi`. A negative `lambda0` (a constant below 0, or a range with
`lo < 0`) is rejected (`RangesError` naming `process.<pol>.lambda0`), as a non-physical device
(like `mucox ≤ 0`); 0 is allowed (λ = 0 is a legitimate idealisation). Units: λ0 in V⁻¹·µm. `T` is in K (`°C + 273.15`, exact). Units: µCox
in µA/V², vt0 in V, η dimensionless, sources in V or µA. Root box: for each parameter
`[from_ratio_dn(lo), from_ratio_up(hi)]` of its exact range. Every range (process
parameters, temperature, sources) has `lo ≤ hi` as exact rationals, and the temperature range
has `lo > 0` K; otherwise the ranges are rejected (`RangesError`; fixed-point rounding alone
could otherwise accept `lo > hi` by less than `10⁻¹²` and leave an empty parameter set). A
`--t-slice` must lie inside the temperature range with `lo < hi`. `T0 = ref_c + 273.15` must be
exact at `D` (else the check refuses). Constants per polarity: `κ` as an exact rational, and
`λ0` either an exact rational (constant) or the external parameter `lambda0_<pol>` (ranged);
per MOS with a constant `λ0`, `λ = λ0 / L` (exact rational). Spec constants:
`margin_fx = from_ratio_up(margin)`, `dmin_fx = from_ratio_up(d_min)`.

### 4.3 Leaf data and settings

A leaf is `(box, c0, S, C, w, regions)`: `box` = `m` pairs `(lo, hi)` with `lo ≤ hi`
(supplied by the cover, §7, never read from a certificate); `c0` (n), `S` (n rows of
`m + 1` entries; column `m` is the θ column), `C` (n × n), `w` (n, every entry `> 0`), all
fixed integers; `regions` maps every MOS to `cutoff`, `triode` or `sat`. With a gain spec
(§9) a leaf also carries `(Cg, xg, wg)` (§9.6, §9.7). A shape or type error is the failure
`structure`.

A leaf whose box has a negative lower bound for `n.eta` or `p.eta` is the failure
`structure` (the semantics assumes `η ≥ 0`).

Constants of the check: `q = (9, 10)`, `η = (1, 10)` (recorded in the header, never read
from it). Settings stored in the header: `rule ∈ {plain, tight}` (§3), `aux ∈ {false, true}`
(§5.4), `quad ∈ {false, true}` (§3.8, §6.5); the normative check is `tight, true, true`.

Order of the structure checks (the first failing one is reported, all as `structure`):
1. shapes and types: `box` has `m` pairs of ints with `lo ≤ hi`; `c0`, `w` have `n` ints; `S`
   has `n` rows of `m + 1` ints; `C` has `n` rows of `n` ints (`type(x) is int`);
2. every `w_i > 0`;
3. every MOS, in netlist order, has a region tag in `{cutoff, triode, sat}`; then `regions`
   names nothing else (a tag for a name that is not a MOS of the netlist is a failure);
4. for each parameter named `*.eta`, in parameter order: box lower bound `≥ 0`;
5. settings: `rule ∈ {plain, tight}`, `aux` and `quad` booleans;
6. the θ certificate of §5.2 (`theta_bounds` raising is a structure failure);
7. netlist facts the Lean semantics relies on: MOS names are pairwise distinct (the
   `triode_by_design` exemption matches by name); every MOS has `l > 0` and `wl > 0` (as exact
   rationals `(num, den)` with `den > 0`: `num > 0`); `T0 > 0` (as the fixed integer
   `from_ratio_dn(T0)`, and exactly: `T0` is exact at `D`, §4.2); the leaf's lowest temperature
   `box[T][0] > 0`; every MOS bulk is a fixed node (ground `0` or the positive terminal of a
   voltage source; the Jacobian has no bulk column, so a bulk on an unknown node would be
   unsound). The loader's stricter rule (NMOS bulk at `0`, PMOS bulk at a source node, §4.1)
   implies this;
8. the claim, if one is given (§4.4): it names exactly the unknown nodes, every window has
   `lo ≤ hi`, every radius is `≥ 0`;
9.–12. the gain data and gain spec (§9.6), only relevant when the ranges file has `[spec.gain]`.

An implementation that holds these inputs in positional tables instead of name-keyed maps
(e.g. the Lean checker) also checks, as `structure`, that every table has its length: one
entry per voltage-source rail, one range per ranged source, one name per unknown node, one
claim window and one radius per unknown node, exactly one region tag per MOS. In the Python
reference these are maps keyed by name and the checks are the name checks above.

The region guards of §6.3 are listed, in check order, by `check.region_guards(ar, net, dev,
regions)` (a generator of `(device, tag, guard_name, form)`). Operation order, which fixes
the `ops` of a leaf failing at a guard: for each MOS in netlist order, all of its guard forms
are built (sat: `sub(vds, d)`; triode: `sub(d, vds)`; cutoff: `neg(d)`), then `lo` is taken of
each in the order listed; the check stops at the first `lo ≤ 0`.

For conformance tests, `check.leaf_stages(net, rg, leaf)` returns every stage quantity of a
leaf whatever its verdict — θ bounds, every guard's `lo` (all MOS, not stopping at a failure),
`B2`, `ρ2`, `(B·w)_i`, overdrive and headroom lower bounds, windows, isolation radii — computed
by the same helper functions `check_leaf` calls (`leaf_structure`, `tube_pass`,
`region_guards`, `bound_B`, `residual_rho`, `spec_bounds`, `node_windows`).

### 4.4 The claim (verified, not trusted)

The theorem states, besides `margin`, `d_min` and `triode_by_design`, per unknown node `i` a
window `[lo_i, hi_i]` (volts) and an isolation radius `rad_i > 0` (volts; §7 spec signs). They are exact
rationals (`(num, den)`, `den > 0`), read from the claim file (§8.2). The check verifies them
on every leaf (§6.8); it never takes them from the certificate. Without a claim the check
verifies only §6.1–6.7, and windows and radii are reported but **not** verified.

## 5. Circuit forms

### 5.1 Symbols

`L0 = m + 1 + n` base symbols: `ε_j` (index `j < m`) for parameter `j`, `ε_θ` (index `m`),
`δ_i` (index `m + 1 + i`) for unknown node `i`. With `aux`, the residual pass (§6.5) has
`L0 + nM` symbols and the tube pass (§6.2) `L0 + 3·nM` (`nM` = number of MOS); otherwise
both have `L0`. Device evaluation (§5.4) works on length `L0`; assembled `F` and `J`
entries have the full length. With `quad`, the residual pass uses quadratic forms (§3.8)
with `K = m + 1` product symbols (parameters and θ) and linear length `K` (+ `nM` with
`aux`): it has no tube symbols, so the `δ` indices are dropped; the aux symbol of the
`j`-th MOS is then `K + j`.

### 5.2 Centres and the θ certificate

For each parameter: `p0_j = (lo_j + hi_j) // 2`, `rad_j = hi_j − p0_j`
(so `[p0 − rad, p0 + rad] ⊇ [lo, hi]`).

θ: with `X = T0³·D²` and the leaf's `[Tlo, Thi]`:
`thlo = isqrt(X // Thi³)`, `thhi = isqrt_up(ceil_div(X, Tlo³))`. These satisfy
`thlo²·Thi³ ≤ X ≤ thhi²·Tlo³`, which by `θ²·(T/T0)³ = 1` and monotonicity gives
`thlo/D ≤ θ(T) ≤ thhi/D` on `[Tlo, Thi]`; they are the tightest such integers.
`θm = (thlo + thhi) // 2`, `θr = thhi − θm`.

### 5.3 Input forms (`combo`)

`combo(c, terms)` with `terms = [(s, f, g)]`: `num[s] = Σ f·g` over the terms of symbol `s`
(scale D²); `(a[s], e_s) = rnd(num[s], D)`; `r = ceil_div(Σ e_s, D)`; the result is
`(c, a, r)` of length `L0`.

- Parameter `j`: `combo(p0_j, [(j, rad_j, D)])` (exact: `a[j] = rad_j`).
- θ: `combo(θm, [(m, θr, D)])`.
- Fixed nodes: `0` is the zero form; a V source's node is its parameter's form if the source
  is ranged, else `const_q(value)` = `(rnd(num·D, den).q, 0, ceil_div(rnd error, den))`.
- Unknown node `i`: `combo(c0_i, terms)` with terms `(j, S[i][j], rad_j)` for `j < m`,
  `(m, S[i][m], θr)`, and in the tube pass `(m + 1 + i, w_i, D)` (in this order; terms with a
  zero factor are omitted, which changes only `ops`).

### 5.4 Devices (normative order)

`Tm = add_const(P_T, −T0_fx)`. For each MOS in netlist order (index `j`), with
`σ = +1` (n) or `−1` (p), polarity parameters `µ, vt0, η` and constants `κ = (κn, κd)`,
`λ = (λn, λd)`, `W/L = (wn, wd)`:

1. `vgs, vds, vsb = sub(X_g, X_s), sub(X_d, X_s), sub(X_s, X_b)` for NMOS;
   `sub(X_s, X_g), sub(X_s, X_d), sub(X_b, X_s)` for PMOS.
2. `vt = add(add(vt0, scale(Tm, −κn, κd)), mul(η, vsb))`; `d = sub(vgs, vt)`. With a vt0
   offset (§16.3) `vt0` here is `add(vt0, O_j)`.
3. Cutoff: nothing more (current and partials are exactly 0).
4. `k = scale(mul(µ, θ), wn, wd)`; then the λ action, by the polarity's `λ0`:
   - constant `λ0`, `λ = λ0/L = (λn, λd)`: `lam(A) = scale(A, λn, λd)`;
   - ranged `λ0` (external parameter `lambda0_<pol>`, form `P_λ`), `L = (ln, ld)`:
     `Λ = scale(P_λ, ld, ln)` (the form of `λ0/L`, computed here, once per device) and
     `lam(A) = mul(A, Λ)` (the form `A` first).

   `s = add_const(lam(vds), D)`.
5. Saturation: `e2 = mul(k, sqr(d))`.
   Residual pass: `I = scale(mul(e2, s), 1, 2)`.
   Tube pass: `gm = mul(mul(k, d), s)`; `gds = scale(lam(e2), 1, 2)` for a ranged `λ0`, and
   `gds = scale(e2, λn, 2·λd)` (one rounding, as before) for a constant one.
6. Triode: `q = sub(mul(d, vds), scale(sqr(vds), 1, 2))`.
   Residual pass: `I = mul(mul(k, q), s)`.
   Tube pass: `gm = mul(mul(k, vds), s)`;
   `gds = mul(k, add(mul(sub(d, vds), s), lam(q)))`.
7. Tube pass: `gsb = neg(mul(η, gm))`.

With every `λ0` constant the integers and `ops` are exactly those of the constant formulas
(nothing new is evaluated). A ranged `λ0` whose interval is a point would round differently
(`mul` by a zero-radius form is not `scale`); the loader therefore makes a point range a
constant. In the residual pass with `quad`, `Λ` is a quadratic form and `mul` is the quadratic
product (§3.8): `λ0` is a parameter symbol below `K`, so `s` and the currents carry its
products like those of any other parameter.

`mul` and `sqr` use the certificate's `rule`. Then (`lift` to the full length; with `aux`
the remainder goes to the device's own symbol, without `aux` it stays in `r`):
residual pass `I ← lift(I, L0 + j)`; tube pass `gm ← lift(gm, L0 + 3j)`,
`gds ← lift(gds, L0 + 3j + 1)`, `gsb ← lift(gsb, L0 + 3j + 2)`, then
`js = sub(gsb, add(gm, gds))`.

These are the level-1 model of `gen/models/level1t.py` (`id = 0` if `d ≤ 0`,
`k·(d·vds − vds²/2)·(1 + λ·vds)` if `vds < d`, `k/2·d²·(1 + λ·vds)` otherwise, with
`k = µCox·(W/L)·θ`, `vt = vt0 − κ·(T − T0) + η·vsb`) and its exact partial derivatives
with respect to `vgs`, `vds`, `vsb`.

**Device model `level1lin`** (ranges file `device_model = "level1lin"`; Lean record
`NetCheck.Dev.level1lin`, model `Net.Dev.Level1Lin.model`; Python
`gen/net/devmodels/level1lin.py`). Steps 1–3, the λ action of step 4, step 7, the lifts and
the assembly are as above; θ is not used. One model parameter per polarity (`nq = 1`): the
mobility slope `s` (1/K; ranges file `[process.<pol>] mu_slope`, a number or `[lo, hi]`, a ranged
one the external parameter `mu_slope_<pol>` after the ranged λ0s). Steps 4–6 become:

4'. `sTm = scale(Tm, −sn, sd)` for a constant slope `s = (sn, sd)`, `neg(mul(Tm, P_s))` for a
    ranged one; `k = scale(mul(µ, add_const(sTm, D)), wn, wd)` (`µCox·(1 − s·(T − T0))·W/L`).
5'. Saturation: `s = add_const(lam(sub(vds, d)), D)` (`1 + λ·(vds − d)`).
   Residual pass: `I = scale(mul(mul(k, sqr(d)), s), 1, 2)`.
   Tube pass: `gds = scale(lam(mul(k, sqr(d))), 1, 2)` for a ranged `λ0`,
   `scale(mul(k, sqr(d)), λn, 2·λd)` for a constant one; `gm = sub(mul(mul(k, d), s), gds)`.
6'. Triode: residual pass `I = mul(k, sub(mul(d, vds), scale(sqr(vds), 1, 2)))`;
   tube pass `gm = mul(k, vds)`, `gds = mul(k, sub(d, vds))`.

These are `id = 0` if `d ≤ 0`, `k·(d·vds − vds²/2)` if `vds < d`, `k/2·d²·(1 + λ·(vds − d))`
otherwise, with `k = µCox·(W/L)·(1 − s·(T − T0))`, and their exact partial derivatives. The
loader rejects ranges where `s·(T − T0) ≥ 1` at a corner of the slope and temperature ranges.

**Device model `level1bd`** (ranges file `device_model = "level1bd"`; Lean record
`NetCheck.Dev.level1bd`, model `Net.Dev.Level1BD.model`, contract `NetSound.level1bdContract`;
Python `gen/net/devmodels/level1bd.py`). Two model parameters per polarity (`nq = 2`, ranges file
`[process.<pol>] bulk_m` then `dibl_sigma`, each a number or `[lo, hi]`; the loader requires
`m ≥ 1`, `σ_D ≥ 0` and `σ_D < m`; the DIBL coefficient is written `σ_D` here, the Lean
and Python `σ`, to keep it apart from the polarity sign `σ` of step 1). For a model parameter
`v` (a constant `(vn, vd)` or a ranged form `V`): `times(X, v) = scale(X, vn, vd)` or
`mul(V, X)`; `over(X, v) = scale(X, vd, vn)` for a constant `v ≥ 1`,
`mul(X, una(recip 0, const_q(v)))` for a constant below 1, `mul(X, una(recip 0, V))` for a
ranged one. With `(vgs, vds, vsb)` from step 1:

2''. `vt = sub(vtForm(vt0, Tm, η, vsb, κ), times(vds, σ_D))`, `d = sub(vgs, vt)`; the region forms
    are `(u, vds)` with `u = over(d, m)` (the saturation voltage `d/m`). The guards and specs
    (§6.3, §6.7) are `level1t`'s on `(u, vds)`.
4''. `k = scale(mul(µ, θ), wn, wd)`, `s = add_const(lam(vds), D)` (as `level1t`); `d` is
    recomputed as in 2''.
5''. Saturation: residual pass `I = scale(mul(mul(k, mul(d, u)), s), 1, 2)`; tube pass
    `a = mul(mul(k, u), s)`, `gl = satGds(mul(k, mul(d, u)))` (step 5's `gds` form).
6''. Triode: `q = sub(mul(d, vds), scale(times(sqr(vds), m), 1, 2))`; residual pass
    `I = mul(mul(k, q), s)`; tube pass `a = mul(mul(k, vds), s)`,
    `gl = mul(k, add(mul(sub(d, times(vds, m)), s), lam(q)))`.
7''. `gm = a`, `gds = add(times(a, σ_D), gl)`, `gsb = neg(mul(η, a))`.

These are `id = 0` if `d ≤ 0`, `k·(d·vds − m·vds²/2)·(1 + λ·vds)` if `vds < d/m`,
`k·d²/(2m)·(1 + λ·vds)` otherwise, with `vt` lowered by `σ_D·vds`, and their exact partial
derivatives (`a = ∂I/∂d`; `∂d/∂vds = σ_D`, `∂d/∂vsb = −η`). The trusted `1/m` is
`UFun.eval (recip 0) m`, which is `1/m` for every `m ≥ 10⁻¹²`. Conformance vectors:
`NetCheckTests/DevBD.lean` (`vectors.py devbd`).

**Layout.** The parameter vector is `7 + nx` long (three process slots per polarity, then the
temperature and the external parameters) for every model; a model may ignore any process slot
and takes its own parameters as model parameters (below).

**Model parameters.** A model may read `nq` parameters per polarity beyond the process slots and
`κ`, `λ0` (record field `nq`; `level1t`: 0, `level1lin`: 1, `level1bd`: 2). The netlist carries them per
polarity (Lean `Netlist.modelN`/`modelP`, default empty), each a constant or an external
parameter (a ranged model parameter `<key>_<pol>`, after the sources and the ranged λ0s, NMOS
first, in the model's order); the device function
sees them after `[κ, λ0]` in its tech constants, in list order, the first `nq` only. With
`nq > 0`, `layoutOk` also requires each list to have exactly `nq` entries. A source that the gain
stage or the forced solve moves (a transfer gain's source; `[solve]`'s `free` and `ref`) must not
be one of those parameters (`modelFree`, conjuncts of `checkCoverGain`, `checkCoverForced`,
`checkCoverUgf`, `checkCoverUgf2`, `checkCoverPM2`), as it must not be a ranged `λ0`. With
`nq = 0` none of this reads the netlist, and the checks are those above.

### 5.5 Assembly

Residual pass (`F`, one form per unknown node, initially zero, full length):
MOS: `sI = I` (n) or `neg(I)` (p); `F_d ← add(F_d, sI)`, `F_s ← sub(F_s, sI)` for the
terminals that are unknown nodes. Then, in netlist order over all elements: resistor
`a, b` with conductance `G`: `cur = lift(scale(sub(X_a, X_b), Gn, Gd))`, `F_a ← add`,
`F_b ← sub` (a resistor with a ranged conductance: §16.4); current source `a → b`: `cur = lift(P_name or const_q(value))`,
`F_a ← add(F_a, cur)`, `F_b ← sub(F_b, cur)`.

Tube pass (`J`, a map from (row, column) to forms; a missing entry is exactly 0). For each
MOS, for row `i ∈ (d, +), (s, −)` and column `k ∈ (g, gm), (d, gds), (s, js)` with both
nodes unknown, add the form (negated for the `s` row) to `J[i][k]` (`add` onto an existing
entry, in this order). For each resistor (after all MOS): `g = const_q(G)` of full length,
`J[a][a] += g`, `J[a][b] += neg(g)`, `J[b][b] += g`, `J[b][a] += neg(g)` (only unknown
nodes; a resistor with a ranged conductance: §16.4). Voltage and current sources add nothing to
`J`.

## 6. The leaf check

Order of the stages; the first failing stage ends the check with that `failed` value:
`structure` (§4.3), then 6.1–6.7.

### 6.1 Symbols and θ (§5.1, §5.2).

### 6.2 Tube pass

Build the input forms with `w`, evaluate §5.4 (tube pass) and §5.5 (`J`).

### 6.3 Region guards

For each MOS in netlist order, with its tube-pass `d` and `vds`:
`sat`: `lo(d) > 0`, `lo(sub(vds, d)) > 0`; `triode`: `lo(d) > 0`, `lo(sub(d, vds)) > 0`,
`lo(vds) > 0`; `cutoff`: `lo(neg(d)) > 0`, `lo(vds) > 0`. (For `sat`, `d > 0` and
`vds − d > 0` give `vds > 0`; `vds` is in the netlist's orientation. `vds > 0` thus holds for every
device on the whole tube, so a semantics with source/drain swap for `vds < 0` agrees with the
unswapped formulas used here.) The first guard that fails gives failure
`region` with reason `"<device>: region <tag> guard <guard> not verified (lower bound …)"`.

### 6.4 The bound B (scale D²)

For each row `i`, accumulate over `l` with `C[i][l] ≠ 0` and every entry `J[l][k]`:
`Σc[k] += C[i][l]·J[l][k].c`, `Σa[k][s] += C[i][l]·J[l][k].a[s]`,
`Σr[k] += |C[i][l]|·J[l][k].r`. Then
`B2[i][k] = |δ_ik·D² − Σc[k]| + Σ_s |Σa[k][s]| + Σr[k]`. Exact; `B = B2/D²` bounds
`|I − C·J|` entrywise over all symbol values.

### 6.5 Residual along the centre

Build the input forms without the tube terms (`w = 0`), evaluate §5.4 (residual pass) and
§5.5 (`F`), with affine forms (§3.1–3.7) or, with `quad`, quadratic forms (§3.8; every
`mul` and `sqr` of §5.4 is `q_mul`, `scale` is `q_scale`, etc.; `rule` does not apply).
For each row `i`, with `c = Σ_l C[i][l]·F_l.c`, `a[s] = Σ_l C[i][l]·F_l.a[s]`,
`R = Σ_l |C[i][l]|·F_l.r` (scale D², exact):

- affine: `ρ2_i = |c| + Σ_s |a[s]| + R`;
- quadratic: with `g[(s,t)] = Σ_l C[i][l]·F_l.b[(s,t)]`, `P± ` the sums of the positive /
  negative diagonal `g[(s,s)]`: `ρ2_i = max(|c + P+|, |c + P−|) + Σ_s |a[s]| +
  Σ_{s<t} |g[(s,t)]| + R`.

ops: see §6.10.

### 6.6 Contraction and self-map

For each node `i` in order, with `bw3_i = Σ_k B2[i][k]·w_k` (scale D³), `q = (qn, qd)`,
`η = (en, ed)`:

- `bw3_i·qd ≤ qn·w_i·D²`, else failure `contraction`;
- `(ρ2_i·D + bw3_i)·ed ≤ (ed − en)·w_i·D²`, else failure `self-map`.

(With the default settings `q = 1 − η`, so the second condition implies the first; both are
checked as the reference states.)

### 6.7 Specs

For each MOS in netlist order: `dlo = lo(d)`, `hlo = lo(sub(vds, d))` (tube-pass forms).
For devices not in `triode_by_design`: `dlo ≥ dmin_fx`, else failure `spec`
(`d_min`); `hlo ≥ margin_fx`, else failure `spec` (`margin`).

### 6.8 Claim (only if a claim is given)

For each unknown node `i` in node order, with `X_i` the tube-pass node form (§5.3, with `w`;
it encloses `c(p)_i + y_i` for every `p` in the leaf box and every `|y_i| ≤ w_i/D`, in volts
after division by `D`), `L_i = lo(X_i)`, `H_i = hi(X_i)` (fixed integers, §3), claimed window
`lo_i = (a, b)`, `hi_i = (c, e)` and radius `rad_i = (r, s)`:

- window: `a·D ≤ L_i·b` and `H_i·e ≤ c·D`, else failure `claim` with reason
  `"<node>: window [<lo_i>, <hi_i>] not verified (tube [<L_i>, <H_i>])"`;
- radius: `r·D·ed ≤ w_i·en·s` (i.e. `rad_i ≤ η·w_i/D` exactly), else failure `claim` with
  reason `"<node>: isolation radius <rad_i> exceeds eta·w"`.

Both comparisons are exact (no rounding): passing implies `lo_i ≤ (c(p) + y)_i ≤ hi_i` and
`rad_i ≤ η·w_i` as real numbers. Nodes are checked in order, window before radius; the first
failure is reported. These comparisons are not counted in `ops` (`L_i`, `H_i` are the same
`lo`/`hi` calls as the window outputs of §6.9).

### 6.9 Outputs of a passing leaf

`headroom[dev] = hlo`, `overdrive[dev] = dlo` (all MOS), `windows[node] = (lo(X_i), hi(X_i))`
of the tube-pass node forms, `isolation[node] = (w_i·en) // ed`, `ops`.

### 6.10 ops

`ops` = the §3.7 counts of every form operation of §6.2–6.9 (including `lo`/`hi` in guards,
specs and windows), plus `L + 2` per accumulated `(i, l, k)` triple in §6.4 and per `(i, l)` pair
in §6.5 (L = full length of the pass), plus `nb` per `(i, l)` pair in §6.5 with `quad`, plus
`n·(L + 2)` per row in §6.4 and `n` per row in §6.6.
The θ certificate is not counted. Failing leaves report the ops spent up to the failure.

## 7. The cover

A tree node is either `{"leaf": …}` or `{"split": {"param": name, "at": v}, "lo": …,
"hi": …}`. Starting from the root box (§4.2), a split of parameter `j` at the integer `v`
requires `lo_j < v < hi_j`; the children get `[lo_j, v]` and `[v, hi_j]` (closed boxes that
share the face `p_j = v`: no gap). Each leaf is checked with the box its path gives. The
cover passes iff every split is valid and every leaf passes (with the claim, if given, checked
on every leaf by §6.8). Aggregates: windows are the hull of the leaf windows; isolation radius
per node the minimum over leaves; headroom and overdrive per device the minimum over leaves.
The aggregates are reports; what is verified is the claim.

**Spec signs (cover precondition).** With a claim (every Lean check has
one: the `Spec`), the cover fails before any leaf unless the spec values mean what the theorem
says, in this order: `margin ≥ 0`; `d_min > 0`; every isolation radius `> 0` (at radius 0 the
isolation clause of §1 is vacuous); the netlist has no MOS or some MOS is not in
`triode_by_design` (else no device is required to be in saturation). A gain check (§9, §12)
also requires `[spec.gain] min > 0` (the sign of an inverting gain is `inverting`, §9.2). Lean:
`NetCheck.specSignsOk N Sp`, then `decide (0 < G.min.num)`, as the first conjuncts of every
theorem-stating cover (`checkCover`, `checkCoverGain`, `checkCoverForced`, `checkCoverUgf`,
`checkCoverUgf2`, `checkCoverPM2`, `checkCoverPMX`, their `NetCheck.Dev` twins and
`Dev.checkCoverX`); the states checks (§14) are not covered by this rule (their DC records use
`minSpec`: radius 0, `d_min = 0`, every MOS exempt). Python: `check.spec_signs`, failure path
`root`, stage `spec-signs`.

**Producing a claim.** `python -m gen.net.cli claim <netlist> <ranges> [--t-slice lo hi]
-c cert.json -o claim.json` checks the certificate without a claim, then writes the
aggregates rounded so that the claim is implied by every leaf's check: windows rounded
outward to 0.1 mV (`lo = ⌊L/10⁸⌋/10⁴`, `hi = ⌈H/10⁸⌉/10⁴` V from the fixed integers), radii
rounded down to 1 µV (`⌊iso/10⁶⌋/10⁶` V; a radius of 0 is reported, and a check with that
claim fails the spec-sign precondition above; `prove` refuses it). `search -o
cert.json` writes `cert.json.claim.json` the same way. `check --claim claim.json` verifies
the certificate against netlist, ranges and claim and prints the claim it checked.

## 8. Certificate JSON

```
{"format": "analoglean-net-cert/1", "D": "1000000000000", "q": [9, 10], "eta": [1, 10],
 "rule": "plain" | "tight", "aux": false | true, "quad": false | true,
 "netlist_sha256": hex, "ranges_sha256": hex, "params": [names], "nodes": [names],
 "root": [["lo", "hi"], ...],
 "tree": T, "search": {...informational...}}
T = {"split": {"param": name, "at": "int"}, "lo": T, "hi": T}
  | {"leaf": {"c0": ["int"], "S": [["int"]], "C": [["int"]], "w": ["int"],
              "regions": {"M1": "sat", ...}}}     (a gain certificate: §8.3)
  | {"open": [["lo", "hi"], ...]}     (a box the search did not cover: the cover fails)
  | {"part": "relative/path.json"}    (a subtree T stored in its own file)
```

A `part` node is a shard: the file (path relative to the certificate's directory) holds one
JSON value `T`, which is checked exactly as if it were written in place, with the box of the
node's position in the tree. The search writes one part per worker subtree.

Field types (anything else is rejected; the reader is `cert.read`):

| field | type and value |
|---|---|
| `format` | the string `"analoglean-net-cert/1"` |
| `D` | decimal string equal to `"1000000000000"` |
| `q`, `eta` | JSON arrays of exactly two JSON integers (`type(x) is int`, booleans excluded), equal to `[9, 10]` and `[1, 10]`. They are constants of the check, recorded for information only; no other value is accepted |
| `rule` | `"plain"` or `"tight"` |
| `aux`, `quad` | JSON `true` / `false` (not strings, not numbers) |
| `netlist_sha256`, `ranges_sha256` | lowercase hex strings equal to SHA-256 of the raw bytes of the netlist and ranges files (no newline translation; files are UTF-8) |
| `params`, `nodes` | arrays of strings equal to the parameter order (§4.2) and node order (§4.1) |
| `root` | one `["lo", "hi"]` pair of decimal strings per parameter, equal to the root box (§4.2) computed from the ranges file and the temperature slice given to the check |
| `tree` | `T` |
| `search` (optional) | object whose values are strings, integers or booleans; informational, never read by the check |

Decimal strings match `-?(0|[1-9][0-9]*)` exactly (no `+`, leading zeros, spaces or
exponents). The JSON parser rejects every non-integer number literal (e.g. `1.0`, `1e3`),
`NaN`, `Infinity`, `-Infinity` and duplicate object keys; unknown header fields are rejected.
A tree node has exactly the keys shown (a leaf exactly `c0`, `S`, `C`, `w`, `regions`; in a
gain certificate also `gain`, §8.3; a split exactly `param`, `at`). The JSON reader
(`cert.tree_from_json`) accepts a leaf with or without `gain` in either format; a leaf whose
`gain` key does not match the ranges file (present without `[spec.gain]`, missing with it) is
rejected at the structure stage of the leaf check (§9.6 item 9), so the cover fails there. A `part` value matches `[A-Za-z0-9_.-]+(/[A-Za-z0-9_.-]+)*` with no
`.` or `..` component (no absolute paths); every part path, at any depth, is relative to the
directory of the certificate file. A part that cannot be read or parsed under these rules is a
failure of the cover at that node (the rest of the cover is still checked and reported), and
so is an `open` node. Header errors reject the certificate as a whole.

**Limits.** A conforming reader stops at exactly these limits (all failures, never a crash):

| limit | value | on violation |
|---|---|---|
| digits per number (decimal string or JSON integer literal, sign excluded) | 40 | reject the file |
| nesting of `[`/`{` in one JSON file (brackets inside strings not counted) | 512 | reject the file |
| splits on one root-to-leaf path, counted across part files | 200 | cover failure at the node where the 201st split would be |
| part files open on one path (a part inside a part inside …) | 32 | cover failure at the 33rd part node |
| a part file already open on the current path (cycle, e.g. a part referencing itself) | none allowed | cover failure at that part node |

"Reject the file" means: for the certificate file, the certificate is rejected (`cli check`
exits 2, `certificate rejected: …`); for a part file, the cover fails at the part node and the
rest of the cover is still checked. The search stays far below them: split depth ≤
`--max-depth` (default 40); the fc_unity full-range certificate has numbers of at most 15
digits and parts nested one deep.

**Temperature slices.** `--t-slice lo hi` (°C, plain decimals `[+-]?(d+(.d*)?|.d+)` read
exactly; exponents, `nan`, `inf` are rejected) replaces the temperature range of the ranges
file before the root box is computed; the certificate's `root` records the box it was made
for, and `check` must be given the same slice (else "root box differs"). `check` prints the
root box it checked, per parameter, before the result.

### 8.1 Lean certificate text format

The Lean checker (`NetCheck`, core Lean only) receives the certificate tree as a `String`
literal and parses it with `NetCheck.parseCert : String → Option Tree` (`NetCheck/Parse.lean`).
The text carries only the tree; the header of the JSON certificate (format, `D`, `q`, `η`,
settings, hashes, names, root) has no counterpart: the Lean checker implements the normative
check with its constants fixed, takes the netlist, ranges and specs as Lean values, and
computes the root box from the ranges. Writer: `gen/net/vectors.py` `to_lean_text(tree, net,
rg, base=None)`; reference decoder `parse_lean_text`.

```
cert := "NC1" n m nmos tree
tree := "S" dim cut tree tree
      | "L" c0[n] S[n·(m+1)] C[n·n] w[n] tag[nmos]
```

- Tokens are maximal runs of bytes other than whitespace; whitespace is space, tab, line feed
  and carriage return (ASCII 32, 9, 10, 13), any amount before, between and after tokens.
  `NC1`, `S`, `L` are literal tokens.
- Numbers are decimal tokens `-?(0|[1-9][0-9]*)` with at most 40 digits (the digit limit of
  §8). `n` (unknown nodes), `m` (parameters), `nmos` (MOS devices), `dim` and the tags have no
  sign.
- A split `S dim cut lo hi` is the JSON split of parameter number `dim` (0-based, parameter
  order of §4.2) at `cut`; `lo` and `hi` follow in prefix order. At most 200 splits on one
  root-to-leaf path (the tree-depth limit of §8).
- A leaf `L` is followed by exactly `n + n·(m+1) + n·n + n + nmos` tokens: `c0`, then `S` row by
  row, then `C` row by row, then `w`, then one region tag per MOS in netlist order (`0` cutoff,
  `1` triode, `2` sat). The header's `n`, `m`, `nmos` fix these counts; the leaf check still
  compares the shapes with the netlist (§4.3, failure `structure`).
  The parser checks only the syntax; the checker, not the parser, verifies `dim < m` and that
  the header's `n`, `m`, `nmos` equal the netlist's node, parameter and MOS counts (a mismatch
  fails the leaf as `structure`, or the split as an invalid split).
- `parseCert` returns `none` (the cover check then fails) on any other input: an empty or
  whitespace-only string, a wrong magic token, a non-digit character in a number (including
  non-ASCII characters; the parser reads the UTF-8 bytes), `+`, leading zeros, a lone `-`, a
  decimal point or exponent, more than 40 digits, a negative count, dimension or tag, a tag
  above 2, too few tokens, trailing tokens after the tree, or more than 200 splits on a path.
  (`-0` is a valid number and reads as 0, as in §8.)
- No `open` or `part` node exists in the format: `to_lean_text` reads `part` files (relative to
  the certificate's directory, with the nesting and cycle limits of §8) and writes their trees
  in place, and raises on an `open` node, a split of an unknown parameter, a leaf of the wrong
  shape, a missing or unknown region tag, a region tag for a name that is not a MOS of the
  netlist (rejected as `structure` by the Python check, §4.3 item 3) and every violated
  reader limit: each of these makes the Python cover check fail, so
  no Lean certificate is written for it.

### 8.2 Claim JSON

```
{"format": "analoglean-net-claim/1",
 "netlist_sha256": hex, "ranges_sha256": hex, "nodes": [names],
 "root": [["lo", "hi"], ...],
 "windows": {"<node>": ["<lo>", "<hi>"], ...},
 "isolation": {"<node>": "<rad>", ...}}
```

Windows and radii are exact decimals in volts, strings matching `-?(0|[1-9][0-9]*)(\.[0-9]+)?`
(at most 40 digits in total), read as `(num, 10^k)`. `netlist_sha256`, `ranges_sha256`,
`nodes` and `root` must equal those of the files and slice being checked (§8); `windows` and
`isolation` must have exactly the unknown nodes as keys. The same strict JSON rules as §8 apply
(no floats, NaN, Infinity, duplicate keys; nesting and digit limits). Any violation rejects
the claim (`cli check` exits 2).

### 8.3 Gain certificate JSON

For a ranges file with `[spec.gain]` (§9). Exactly as §8 except:

- `format` is `"analoglean-net-gain-cert/1"` (a DC certificate's `"analoglean-net-cert/1"` is
  rejected for a ranges file with a gain spec, and a gain certificate for one without);
- every leaf must have exactly the keys `c0`, `S`, `C`, `w`, `regions`, `gain` (a leaf without
  `gain` is read, then rejected at the structure stage, §9.6 item 9), with
  `"gain": {"C": [["int"]], "x": ["int"], "w": ["int"]}` (`Cg` n × n, `xg` n, `wg` n; decimal
  strings; exactly these three keys). Part files hold trees of the same kind.

The DC data of each leaf is checked exactly as a DC leaf (§6), then the gain stage (§9.5).

### 8.4 Lean text format of a gain certificate (`NC2`)

```
gcert := "NC2" n m nmos gtree
gtree := "S" dim cut gtree gtree
       | "L" c0[n] S[n·(m+1)] C[n·n] w[n] tag[nmos] Cg[n·n] xg[n] wg[n]
```

Tokens, numbers, limits and failures as in §8.1; a leaf is followed by exactly
`n + n·(m+1) + n·n + n + nmos + n·n + 2·n` tokens (`Cg` row by row; `xg`, `wg` signed numbers;
the checker, not the parser, requires `wg > 0`). Lean type: `GTree := split … | leaf
(LeafData) (GainData)`. `NC1` text is not a gain certificate and `NC2` text is not a DC
certificate (the parser of each returns `none`).

## 9. Gain (small-signal DC gain at the proven operating point)

Status: normative. The Python reference is `gen/net/gain.py` with hooks in `check.py`, `cert.py`, `ranges.py`. A ranges
file without `[spec.gain]` gives exactly the check of §4–§8 (same verdicts, outputs, `ops`,
certificate bytes); everything in this section applies only when `[spec.gain]` is present.

### 9.1 What a passing gain stage means

Let `J(z, p) = ∂F/∂x (z, p)` (§1). With `M(z, p)` and `r(z, p)` the matrix and right-hand side
of §9.3 (both functions of `J`'s entries and of the device partials at `(z, p)`), `σ`, `o` the
sign and output node of the form, and `s = −1` if the spec says `inverting = true`, else
`s = +1`, a leaf whose gain stage passes gives, for every `p` in
the leaf box and every `z = c(p) + y` with `|y_i| ≤ w_i/D` (the DC tube, so in particular at
the DC solution `x*(p)` of §1):

- `M(z, p)` is invertible;
- `x = M(z, p)⁻¹ · r(z, p)` satisfies `|x_i − xg_i/D| ≤ wg_i/D` for every `i`;
- hence `s·σ·x_o ≥ (s·σ·xg_o − wg_o)/D ≥ min`: the bounded quantity is the gain `g = σ·x_o`
  when `inverting = false` and `−g` when `inverting = true`.

The quantities (`gen/net/numgain.py` evaluates the same definitions in floating point for the
ngspice cross-checks):

- **Form 1, loop gain** broken at the gate of the MOS `Q` named in `break` (gate node `g`,
  drain `d`, source `s_Q`): `J'` is `J` with `Q`'s gate transconductance removed from column `g`
  (`J'[d][g] = J[d][g] − gm_Q`, `J'[s_Q][g] = J[s_Q][g] + gm_Q`, rows only for unknown nodes;
  `Q` keeps its drain, source and body terms; every other device keeps its gate term on `g`),
  and `b` is the removed column (`b[d] = +gm_Q`, `b[s_Q] = −gm_Q`). The gate of `Q` driven by a
  test voltage `v_t` gives the linearised circuit `J'·x + b·v_t = 0`; the return ratio is
  `T = −x_g / v_t = (J'⁻¹·b)_g`, positive for negative feedback. This is
  `numgain.loop_gain` (`np.linalg.solve(Jp, b)[ig]`). In this section: `M := J'`,
  `r := −b`, `σ = −1`, `o = g`; then `x = M⁻¹r = −J'⁻¹b` and `T = −x_g = σ·x_o`.
- **Form 2, transfer gain** from the ranged source `u` to the unknown node `o`:
  `x = J⁻¹·(−∂F/∂u)`, gain `x_o = dx*_o/du` (`numgain.transfer_gain`). `M := J`, `r := −∂F/∂u`,
  `σ = +1`. Units: V/V for a voltage source, V/µA for a current source.

`min` is compared against a bound valid over the whole leaf box and the whole tube, never
against a sampled or centre value.

Argument (the matrix lemma, for the Lean proof). Let `|I − Cg·M| ≤ B` entrywise (from §9.4,
`B = Bg2/D²`) and `|Cg·(M·x̃ − r)| ≤ R` (`x̃ = xg/D`, `R = Rg3/D³`), `v = wg/D > 0`,
(a) `B·v ≤ q·v` and (b) `B·v + R ≤ v`. By (a) the spectral radius of `B` is at most `q < 1`,
so `I − Cg·M` has spectral radius `< 1`, `Cg·M` is invertible and so are `Cg` and `M`. With
`e = M⁻¹r − x̃`: `e = (I − Cg·M)·e + Cg·(r − M·x̃)`, so `|e| ≤ B·|e| + R`. Let
`t = max_i |e_i|/v_i`; if `t > 1`, at the maximising `i`: `t·v_i ≤ t·(B·v)_i + R_i ≤
t·(B·v)_i + v_i − (B·v)_i`, i.e. `(t − 1)·v_i ≤ (t − 1)·(B·v)_i ≤ (t − 1)·q·v_i`, impossible.
So `|e| ≤ v`. Condition (a) is necessary: without it `Cg = 0` gives `B = I`, `R = 0`, and (b)
holds for every `M`, singular ones included. If the enclosure of `M` contains a singular
matrix `M_s`, then `I − Cg·M_s` has the eigenvalue 1, `B ≥ |I − Cg·M_s|` has spectral radius
`≥ 1`, and no `v > 0` satisfies (a): such a leaf always fails.

### 9.2 The gain spec (ranges file)

```toml
[spec.gain]
break = "M2.g"      # form 1: loop broken at this MOS gate
min = 1000          # required gain, exact rational (TOML integer or decimal, read exactly)
```

```toml
[spec.gain]
from = "vin"        # form 2: a ranged source ([sources.<name>]), V or I element
to = "OUT"          # an unknown node
min = 20
```

Optional in both forms: `inverting = true | false` (default `false`, a TOML boolean): with
`true` the bounded quantity is `−g` (an inverting stage states `inverting = true, min = 20` for
a gain of at most −20). The table has exactly the keys `{break, min}` or `{from, to, min}`,
each optionally with `inverting` (anything else, a missing key, a non-string name, a
non-boolean `inverting` or a non-number `min` is a `RangesError` of the loader). `break` is
`<device>.g` with the device name non-empty and the suffix exactly `.g` (only gate breaks are
defined). At most one gain spec per ranges file. `min = (num, den)`, `den > 0`, any sign.

### 9.3 The gain system (forms)

Everything is built from the **tube pass** of the same leaf (§6.2: the same `ar`, the same
input forms with `w`, the same `J` and device records), after the region guards (§6.3) have
passed. `Lt` is the full length of the tube pass (§5.1). For MOS number `j` (netlist order)
with a tag other than `cutoff`, its lifted partials are exactly the forms §5.5 adds to `J`:
`gmL_j = lift(gm_j, Lt, L0 + 3j)`, `gdsL_j = lift(gds_j, Lt, L0 + 3j + 1)`,
`gsbL_j = lift(gsb_j, Lt, L0 + 3j + 2)` (without `aux`: `lift(·, Lt)` with no symbol), and
`jsL_j = sub(gsbL_j, add(gmL_j, gdsL_j))`. A `cutoff` device has no partials (all exactly 0).
`Z` is the zero form of length `Lt`; `κ(v) = (v, [0]*Lt, 0)` the exact constant `v`. Rows and
columns are unknown-node indices (§4.1). `M` is a map (row, column) → form like `J` (a missing
entry is exactly 0); `r` is a list of `n` forms. All operations are the exact ones of §3.1
(`add`, `sub`, `neg`), so the order of additions within one entry does not change the result.

**Form 1** (break device `j` with terminals `(d, g, s_)`; `g` is an unknown node, §9.6). The
definition of record is the transformed netlist `N' = breakAt(N, dev)` of the semantics
(`NetCheck.Netlist.breakAt`): the same elements in the same order, except that device `j`'s
gate terminal is a new fixed node `β` (distinct from every node of the deck; in the semantics a
new last rail driven by a new last external parameter, the test voltage). Its input form is
`X_β := X_g` (the test voltage evaluated at the gate node's own voltage). Then:
- `M :=` the `J` of §5.5 for `N'` (the tube pass of §5.4–§5.5 run on `N'` with the leaf's
  regions and input forms plus `X_β`). Every device form is the same form as on `N` (the
  inputs are equal), so `M` differs from `J` only by the missing term `gmL_j` at `(d, g)` and
  `(s_, g)`;
- `b :=` the column of `β` in `N'` (`∂F'/∂v_β`), assembled by the V-source rule of Form 2 below
  with `v = β`, and `r_i := neg(b_i)`. As `β` is only device `j`'s gate: `b_d = gmL_j`,
  `b_s_ = neg(gmL_j)` (unknown rows only; a `cutoff` device gives `b = 0`, `M = J`), so
  `r_d = neg(gmL_j)`, `r_s_ = gmL_j`.
The symbol set is that of `N`'s tube pass: `L0`, `Lt` and the aux indices `L0 + 3j…` are those of
`N` (`N'` has the same MOS list in the same order). `β` adds no symbol and no parameter range: its
input form is `X_g`, a form over `N`'s symbols, not a parameter form of its own (the semantics'
extra external parameter of `breakAt` has no counterpart in the box). In the Lean checker this is
`jacOf (N.breakAt dev)` with `N`'s `L0`, `Lt` and the inputs `brkInputs` (parameter forms
extended by `X_g`).
`σ = −1`, `o = g`. (Equivalent, with the same integers of `Bg2`, `Rg3` when `aux` is on:
`M[d][g] = sub(J[d][g], gmL_j)`, `M[s_][g] = add(J[s_][g], gmL_j)`, other entries of `J`
unchanged; with `aux`, `gmL_j` has `r = 0`, and an entry that becomes the zero form
contributes nothing, like a missing entry. Tested in `test_net_gain.py`.)

**Form 2** (source `u`, output node `o`): `M := J` (the `J` of `N`), `σ = +1`.
- `u` an I element with terminals `(a, b)` (current from `a` through the source into `b`,
  so `∂F_a/∂u = 1`, `∂F_b/∂u = −1`): `r_i := Z`; if `a` is unknown `r_a := add(r_a, κ(−D))`;
  if `b` is unknown `r_b := add(r_b, κ(D))`.
- `u` a V element on node `v` (its positive terminal, a fixed node): the column
  `col = ∂F/∂v` is assembled with `col_i := Z`, then for each MOS `j` in netlist order with a
  tag other than `cutoff`, terminals `(d_, g_, s_, b_)`, for each (terminal, form) in the order
  `(g_, gmL_j)`, `(d_, gdsL_j)`, `(s_, jsL_j)`, `(b_, neg(gsbL_j))` whose terminal equals `v`,
  for each (row, sign) in `(d_, +)`, `(s_, −)` with the row node unknown:
  `col_row := add(col_row, form)` (sign `+`) or `add(col_row, neg(form))` (sign `−`). Then for
  each resistor in netlist order with terminals `(a, b)` and conductance `G`,
  `gf = const_q(G)` of length `Lt` (the same form §5.5 uses): if `a = v` and `b` is unknown,
  `col_b := add(col_b, neg(gf))`; if `b = v` and `a` is unknown, `col_a := add(col_a,
  neg(gf))`. Finally `r_i := neg(col_i)`. (The bulk term: for either polarity the device's
  contribution to `F_d` has `∂/∂v_bulk = −gsb`, as `js = gsb − gm − gds` is its source term;
  the column of a node is the sum of the column contributions of everything attached to it,
  and the four terminal columns of a MOS sum to 0.)

### 9.4 The bounds Bg and Rg (exact, no rounding)

- `Bg2` (scale D²): the formula of §6.4 with `C := Cg` and `J := M`.
- `Rg3` (scale D³): for each row `l`, the form `E_l` at scale D² with
  `E_l.c = Σ_k M[l][k].c·xg_k − D·r_l.c`, `E_l.a[s] = Σ_k M[l][k].a[s]·xg_k − D·r_l.a[s]`,
  `E_l.r = Σ_k M[l][k].r·|xg_k| + D·r_l.r` (sums over the entries present in row `l` of `M`);
  then for each row `i`: `c' = Σ_l Cg[i][l]·E_l.c`, `a'[s] = Σ_l Cg[i][l]·E_l.a[s]`,
  `r' = Σ_l |Cg[i][l]|·E_l.r`, and `Rg3_i = |c'| + Σ_s |a'[s]| + r'`. The combination with
  `Cg` is formed coefficient by coefficient before any absolute value is taken (the
  correlations through shared symbols are kept, as in §6.4–§6.5). `Rg3/D³` bounds
  `|Cg·(M·xg/D − r)|` entrywise over all symbol values.
- `bwg3_i = Σ_k Bg2[i][k]·wg_k` (scale D³).

### 9.5 The comparisons

Stage order: after every stage of §6 (structure, region, contraction, self-map, spec, and the
claim if given), the gain stage. For each row `i` in node order, with `q = (qn, qd) = (9, 10)`:

1. contraction: `bwg3_i·qd ≤ qn·wg_i·D²`, else failure `gain-contraction`;
2. enclosure: `bwg3_i + Rg3_i ≤ wg_i·D²`, else failure `gain-enclosure`

(both for row `i` before row `i + 1`; the first failing comparison is reported). Then the gain
bound `gb = s·σ·xg_o − wg_o` (a fixed integer at scale D: the lower bound of `s·g` times D;
form 1: `s·(−xg_g) − wg_g`, form 2: `s·xg_o − wg_o`) and, with
`min = (mn, md)`: `gb·md ≥ mn·D`, else failure `gain-min` with reason
`"gain bound <gb> below min <min>"` (the number formats in this and the other gain reason
strings are informative, not normative: only the failure stage is part of the conformance).
All three are exact integer comparisons (no rounding
direction to choose; `gb` is exact). A passing leaf outputs `gain_bound = gb`.

`ops` (§3.7, §6.10) does not count the gain stage: `ops` of a leaf is its DC count, and takes
no part in any verdict.

### 9.6 Structure checks of the gain data (additions to §4.3)

After item 8 of §4.3, as `structure` failures in this order:

9. the leaf carries gain data if and only if the ranges have a gain spec (a leaf with gain
   data and no gain spec, or the reverse, fails; with the formats of §8.3–§8.4 this cannot
   happen for a well-formed certificate, the check is kept for in-memory leaves);
10. (with a gain spec) shapes and types: `Cg` has `n` rows of `n` ints, `xg` and `wg` have
    `n` ints (`type(x) is int`);
11. every `wg_i > 0`;
12. the spec against the netlist: form 1: the break device is the name of a MOS of the
    netlist (a missing name or a non-MOS element fails) and its gate node is an unknown node
    (a gate on ground or on a voltage-source node fails: there is no loop through it); form 2:
    `from` names a ranged source (a key of `[sources]`) that is a V or I element of the
    netlist (a ranged `lambda0_<pol>` is an external parameter but no element, so it fails),
    and `to` is an unknown node; `min` is a rational with `den > 0`.

The Lean checker (`NetCheck/Gain.lean`, `gainStructureOk`) states these on its positional data
as: the leaf box has one pair per parameter (`B.length = 7 + nx`; with item 10 and 11 checked
first so that no default accessor value is read); form 1: exactly one element is a MOS named
`dev` and its gate is a free node (`Netlist.brkGate`; a duplicate MOS name fails, which the deck
reader already excludes); form 2: `src < nx` and exactly one source (a rail, i.e. a V source,
or a current source) has the value `.ext src` (`extUses = 1`; the Lean netlist has no source
names, and each ranged source of the deck is its own external parameter; an index used as a
ranged `λ0` by `techN` or `techP` is rejected); `to : Fin n` is a free node by its type. Item 9 holds by the types (`GTree` leaves always carry gain data).

### 9.7 Certificate and text format

A gain certificate is its own document (§8.3, JSON) and its own Lean text (§8.4, `NC2`): one
cover tree whose every leaf carries both the DC leaf data and the gain data `(Cg, xg, wg)`.
DC certificates (§8, §8.1) are untouched. The ranges file decides which is checked: with
`[spec.gain]` only a gain certificate is accepted, without it only a DC certificate.

### 9.8 Cover, outputs and conformance hook

A cover with a gain spec passes iff every split is valid and every leaf passes all stages,
the gain stage included. Aggregate: `gain_bound` = the minimum over the leaves of the leaf
`gain_bound` (fixed). `cli check` prints it rounded toward −∞ to 4 decimals with the signed
convention it checked, e.g. `gain: loop gain broken at M2.g >= X` or, with `inverting = true`,
`gain: -(transfer gain from vin to OUT) >= X` (integer check; minimum over leaves). `check.leaf_stages` is unchanged; the gain stage
quantities of a leaf, whatever its verdict, are returned by `gain.gain_stages(net, rg, leaf)`:
`Bg2`, `Rg3`, `bwg3`, `gb` and the verdict, computed by the helpers `check_leaf` uses
(`gain.leaf_system`, `gain.gain_system`, `gain.bound_Rg`, `check.bound_B`).

## 10. Refinements of the original design (the normative combination is the one the Lean checker implements and its soundness theorems cover)

1. **θ column in the centre.** `c(p) = c0 + S·(p − p0) + s_θ·(θ(T) − θm)`. The design's
   centre `c0 + S·(p − p0)` is the special case `s_θ = 0` (column `m` of `S` all zero).
   `c` is still a function of `p`. Without it the first-order effect of mobility versus
   temperature is not tracked by the centre and lands in ρ.
2. **Box centre rounding** (§5.2): `p0 = ⌊(lo + hi)/2⌋`, `rad = hi − p0`.
3. **Product rule** `tight` (§3.4) and dedicated square (§3.5): optional (`rule`), tighter
   remainder bookkeeping for the same products. `plain` is the design's rule.
4. **Device remainder symbols** (`aux`, §5.4): the remainder of each device current
   (residual pass) and of each of its three partials (tube pass) becomes its own symbol
   instead of a per-entry remainder. The bounds of §6.4–6.5 are the design's formulas
   (sum over symbols plus `|C|·R`) with more symbols; the gain is that the same device
   remainder entering two KCL rows with opposite signs is combined as `|C_id − C_is|·r`
   instead of `(|C_id| + |C_is|)·r`.
5. **Evaluation order** of §5.4 (e.g. `k·d²` as `k·sqr(d)`) is fixed by this document.
6. **Explicit quadratic symbols in the residual pass** (`quad`, §3.8, §6.5). Not a
   refinement inside the design but an extension of it, adopted after measurements: with a lumped remainder, `|C|·r_F` was 1.8–14× (tight,
   aux) and 2.5–56× (plain) the true second-order residual on fc_unity and the slice needed millions of leaves. Keeping the
   degree-2 terms as coefficients lets `C` combine them with their signs before absolute
   values are taken. The tube pass (B, guards, specs) stays affine.
7. **Guards added for the Lean statement**: `vds > 0` for cutoff devices
   (§6.3) and `η ≥ 0` on the leaf box (§4.3).

The normative check (see the top of this document) is items 1–7 together: `rule = tight`,
`aux = true`, `quad = true`; it is the default of `gen/net/check.Settings` and of the command
line. The design as literally written is `rule = plain`, `aux = false`, `quad = false`
(plus items 1, 2, 5, 7) and, like every other combination, is non-normative (measurements
only, `--allow-non-normative`). `q = 9/10` and `η = 1/10` are constants of the check in every
variant.

## 11. Relation to the device-model files

`k0 = µCox·W/L`, `λ = λ0/L`, `vt = vt0 − κ·(T − T0) + η·vsb`, `θ = (T/T0)^(−3/2)` as in
`gen/models/level1t.py` and `AnalogLean/Models/Level1T.lean` (whose `device` has no
source/drain swap: the triode formula is used for every `vds < d`). PMOS use the same
equations on `(vs − vg, vs − vd, vb − vs)`. A netlist semantics that swaps source and drain
when `vds < 0` gives the same currents here, because every device has `vds > 0` verified on
the tube (§6.3).

## 12. Output-forced solve (gain form 3: open-loop gain over an output swing)

A ranges file with `[solve]` turns the DC problem around: the output node `o` is forced to
every value `Vo` of a stated swing and the value `u` of one input source `k` is solved for.
Reference implementation: `gen/net/forced.py` with the hooks `check.leaf_inputs`,
`check.dc_jacobian`, `check.unknown_names`, `check.claim_names` (float twin:
`gen/net/forced_num.py`). Everything not named here is §1–§9 unchanged; a ranges file without
`[solve]` gives exactly the outputs of §1–§9.

### 12.1 What a passing cover means

With `k = free`, `j = ref`, `o = force.node`, swing `[lo, hi]`, offset bound `Y`, and the gain
spec `transfer k o` (§9, form 2): for every parameter point `p` of the ranges and every
`Vo ∈ [lo, hi]` there are `u` and node voltages `v` with `v_o = Vo`, `|u − p_j| ≤ Y`, such that
`v` is a DC solution of the netlist at `p` with source `k` set to `u` (`p.setExt k u`), meets
the DC spec there (§1), and the DC transfer gain from `k` to `o` (every other source, `j`
included, held) at that point satisfies the gain spec (§9.1). The solution is isolated: no other
`(u', v')` with `v'_o = Vo` solves the circuit within the claim's radius of index `o` in `u`
and radius `i` at every node `i ≠ o`. The range of `k` in the ranges file plays no part in the
statement (it is overwritten by `u`); it must still be a non-empty range. Lean: `Net.MeetsForced`
(`AnalogLean/Net/Forced.lean`).

### 12.2 The `[solve]` table and its structure checks

```toml
[solve]
free = "vinp"                                    # source k: its value is solved for
ref = "vinn"                                     # source j: the offset is measured against it
force = { node = "OUT", value = [0.59, 0.96] }   # node o and the swing [lo, hi] (V)
offset_max = 0.001                               # Y (V, or µA for current sources)

[spec.gain]
from = "vinp"                                    # = free
to = "OUT"                                       # = force.node
min = 1000
```

Loader (`RangesError`): exactly the keys `free`, `ref`, `force`, `offset_max`; `free`, `ref`
non-empty strings; `force` exactly `{node, value}` with `node` a non-empty string and `value`
`[lo, hi]` with `lo ≤ hi` (exact rationals); `offset_max ≥ 0`.
Structure checks (a `structure` failure of every leaf, after §4.3 items 1–8, before the gain
data checks §9.6), in this order; they are exactly the checks of the Lean checker, in its
order:
1. every parameter range of the ORIGINAL ranges file is non-empty (`rangesOk`: process,
   temperature and source intervals, the range of `free` included although the box overwrites
   its coordinate);
2. `lo ≤ hi` (exactly: `lo.num·hi.den ≤ hi.num·lo.den`);
3. `0 ≤ offset_max` (`offset_max = (num, den)`, `num ≥ 0`, `den > 0`);
4. `free ≠ ref`;
5. `free` and `ref` are ranged sources (`[sources.<name>]`) and V or I elements of the netlist
   (in Lean: external parameter indices `< nx`, neither used as a ranged `λ0`); a ranged
   `lambda0_<pol>` is no element and fails here;
6. `force.node` is an unknown node;
7. `[spec.gain]` is present and is `from = free`, `to = force.node` (form 2).

Front-end rules (refused by `cli` and `prove` before any search; not checker verdicts, so the
Lean checker need not repeat them): F1. `free` and `ref` are of the same kind (both V or both
I); F2. for a V source `free`, its node is a terminal of exactly one other element (the solved
input drives one element, e.g. one gate).

Non-vacuity: `lo ≤ hi` (item 2) and every range of the ranges file non-empty (item 1), the
range of `free` included; `Y ≥ 0` (the loader and item 3).

### 12.3 Root box

The box coordinate of `free` (its place in the parameter order, §4.2) carries `Vo`: its root
interval is `[from_ratio_dn(lo), from_ratio_up(hi)]` (§4.2's rounding) instead of the source's
range. Splits, leaves and certificates name it by the source's name. All other coordinates are
§4.2 unchanged.

### 12.4 Unknowns and input forms

The unknown vector keeps length `n` and index order; index `o` holds `u` instead of `v_o`
(`unknown_names`: the node names with `o` replaced by `free`). `c0`, `S`, `C`, `w` of a leaf
refer to these unknowns (`c0_o`, `S_o`, `w_o` describe `u`).

Input forms of a pass (tube pass with `w`, residual pass with `w = None`): first `P`, `TH`, `X`
exactly as §5.3 (`make_inputs`). Let `T_o := X_o` (the form §5.3 built for unknown index `o`:
centre `c0_o`, sensitivities `S_o`, tube symbol `δ_o` with `w_o`). Then:
- `X_o := P_free` (the box form of the `free` coordinate: `Vo`);
- `P_free := T_o` (the value of source `free` is `u`);
- if `free` is a V source on node `v`: `X_v := T_o`.
No other form changes. The circuit forms (§5.4–§5.5) are evaluated on these inputs unchanged;
so `F` and `J` are the original residual and Jacobian (every unknown node's KCL row, `J`'s
columns are `∂/∂v_i` for every unknown node `i`, column `o` included) at `v_o = Vo`,
`u_free = T_o`.

### 12.5 The Jacobian of the forced problem

`col := ∂F/∂u_free` (n forms): for a V source on node `v`, the column `col` of §9.3 Form 2
(before its negation); for an I source with terminals `(a, b)`: `col_i := Z`, then if `a` is
unknown `col_a := add(col_a, κ(D))`, if `b` is unknown `col_b := add(col_b, κ(−D))`.
`J_s :=` `J` without every entry of column `o`, then `J_s[(i, o)] := col_i` for every unknown
row `i` in order (all `n` entries present). §6.4 (`B`) uses `J_s` in place of `J`; the ops of
building `col` are counted (§6.10).

### 12.6 The leaf check

§6 in order on the inputs of §12.4 and `J_s`, with these additions:
- after the specs (§6.7): the **offset** `Δ := sub(P_free, P_ref)` on the tube-pass forms
  (`P_free = T_o`); with `Y = (yn, yd)` require `hi(Δ)·yd ≤ yn·D` and `−lo(Δ)·yd ≤ yn·D`,
  else failure `offset` (the `sub`, `lo` and `hi` of `Δ` are counted in ops, §3.7);
- outputs (§6.9): `windows[node]` for every node (node `o`'s is the `Vo` box form's interval),
  plus `windows[free] = (lo(T_o), hi(T_o))` (a report); `isolation[name_i] = (w_i·en) // ed`
  keyed by the unknown names (`isolation[free]` from `w_o`); `offset = (lo(Δ), hi(Δ))`;
- the claim (§6.8): windows for exactly the `n` nodes (node `o`'s window must contain the box
  interval of `Vo`), radii for exactly the unknown names (index `o`: `free`); per index `i`:
  the window of node `i`, then the radius of unknown `i`.
Messages name unknown index `o` by `free`.

### 12.7 The gain stage

§9.3 Form 2 with source `free` and output `o`, on the same tube pass: `M := J` (the original
`J`, column `o` included, evaluated at the inputs of §12.4), `r := neg(col)` (the same `col` as
§12.5), `σ = +1`; then §9.4–§9.5 unchanged. So the gain is that of the original unknown set
(`v_o` free again in the small-signal system) at the forced operating point: `v_o`'s form is
`Vo`'s box form and `u`'s form is `T_o`.

### 12.8 Certificate JSON

As §8.3 (every leaf with `c0`, `S`, `C`, `w`, `regions`, `gain`) with `format`
`"analoglean-net-forced-cert/1"`; a DC or gain certificate is rejected for a ranges file with
`[solve]` and this format for one without. The header's `root` is the root box of §12.3. The
claim JSON (§8.2) has `windows` for exactly the nodes and `isolation` for exactly the unknown
names (index `o`: `free`).

### 12.9 Cover outputs

As §9.8, plus `offset` = the hull of the leaves' `(lo(Δ), hi(Δ))`.

### 12.10 Lean text format of a forced certificate (`NC3`)

```
fcert := "NC3" n m nmos gtree
gtree := "S" dim cut gtree gtree
       | "L" c0[n] S[n·(m+1)] C[n·n] w[n] tag[nmos] Cg[n·n] xg[n] wg[n]
```

The grammar, tokens, limits and leaf length of §8.4 (`NC2`), with the magic `NC3`; the leaf
payload is the same `LeafData` and `GainData`, read with the meanings of §12.4 (`c0_o`, `S_o`,
`w_o` describe `u`; `m` counts the box coordinates, the one of `free` carrying `Vo`, §12.3).
`dim` indexes the box coordinates (parameter order, §4.2). `NC1` and `NC2` texts are not forced
certificates and `NC3` text is neither a DC nor a gain certificate (each parser returns `none`
on another magic). Reference writer and decoder: `vectors.to_lean_forced_text`,
`vectors.parse_forced_text`; reference verdict `vectors.py_forced_verdict`.


## 13. Frequency, stage S1: unity-gain frequency

Normative. Stage S1 is this section's §13.1–§13.9; stage S2 (gate capacitances) is §13.10, the
phase margin (S3) §13.11 and the crossover bracket §13.13. Python reference: `gen/net/freq.py`
(`cap_matrix`, `slices_ok`, `slice_system`, `gauss_jordan`, `tube`, `slice_check`,
`check_ugf_leaf`, `check_ugf_cover`; conformance hook `ugf_stages`; `NC4` text
`to_lean_ugf_text` / `parse_ugf_text`); untrusted slice producer `gen/net/freq_search.py`.
Lean checker: `NetCheck/Freq.lean`. Semantics (trust
anchor): `AnalogLean/Net/Freq.lean` (`capM`, `LoopGainAt`, `MeetsUGF`). Gate (Meyer)
capacitances are stage S2 (§13.10).

### 13.1 What a passing check means

With `[spec.ugf]` (break device `dev`, frequency `f` in Hz): for every parameter point of the
ranges, everything the gain theorem of §9.1 (form 1, the same break) says, and in addition the
loop gain `T(jω)` satisfies `|T(jω)| ≥ 1` for every `ω ∈ [0, 2π·f]`. `T` is the return ratio
of the gate-voltage-controlled current `gm·v_g` of `dev` (the break of §9.3: `gm` leaves the
gate column only, the device keeps its `−gm·v_s`, `gds` and `gsb` terms), with every
capacitor of the ORIGINAL netlist connected, `dev`'s gate capacitances on its original gate
node: `1 + T = det(J + jωC) / det(J' + jωC)`. It is NOT Bode's return ratio of the device's
`gm·v_gs` (that would also cut `−gm·v_s`); the two differ whenever the source is a free node
(a differential pair's tail). The cover is per gain-cover leaf: the leaf box, every point of its
tube and every `ω` of each slice of that leaf (no parameter split per slice).

### 13.2 Inputs

- Capacitors: the netlist's `cap` elements (`c` in F, exact rational) and, per MOS,
  `Cgs = cgso·W`, `Cgd = cgdo·W` with `W = wl·l` (µm, multiplicity included) and `(cgso, cgdo)`
  of its polarity (F/µm, exact rationals; netlist fields `ovN`, `ovP`, default `(0, 0)`: the
  front end takes them from the ranges file's `[process.*]` tables and writes them into the
  netlist; a netlist without overlaps is printed without the fields). The front end refuses
  `[spec.ugf]` when `C` (below) is zero: no capacitance, the loop gain does not depend on
  frequency. Structure check (failure
  `structure`): every `c ≥ 0`, every `cgso, cgdo ≥ 0`. The front end is stricter for capacitor
  cards (`c > 0`: a zero-valued card is almost surely a typo); the checker allows `0`
  because the overlap entries are `0` whenever `cgso`/`cgdo` are absent, and a zero
  capacitance changes no stamp (soundness needs only `≥ 0`, and not even that: the definition
  accepts any value; the sign check keeps the statement about physical capacitors).
- `C` (n × n, exact rationals in **µF**): for each two-terminal capacitor `(a, b, c)` in element
  order (a MOS contributes `(g, s, Cgs)` then `(g, d, Cgd)`), with `c' = 10⁶·c`: if `a` is
  unknown `C[a][a] += c'`; if `b` is unknown `C[b][b] += c'`; if both are unknown
  `C[a][b] −= c'`, `C[b][a] −= c'`. (`ω` in rad/s times µF is µS, the unit of `J`.) A capacitor
  with `a = b` (e.g. `Cgd` of a diode-connected device) contributes 0: `+2c'` and `−2c'` on the
  same diagonal entry, as in the anchor's stamping `10⁶·c·(w_a(i) − w_b(i))·(w_a(k) − w_b(k))`.
- The spec: `dev` as in §9.2 form 1 (the same structure checks, §9.6); `f = (fn, fd)` Hz,
  `fn > 0`, `fd > 0`. Ranges file: `[spec.ugf] break = "<dev>.g", min_hz = <f>`, which requires
  `[spec.gain]` with the same `break` (a loop gain, `inverting = false`; the UGF theorem extends
  that gain theorem) and is not allowed with `[solve]`; overlap capacitances `cgso`, `cgdo`
  (F/µm, optional, default 0, `≥ 0`) under `[process.n]` and `[process.p]`.
- Per leaf of the gain cover (§9.8): the DC data, the gain data, and the slice list
  `0 = ω_0 < ω_1 < … < ω_m`, integers in rad/s (`m ≥ 1`).

### 13.3 Slice list checks (per leaf, before any slice; failure `freq-slices`)

`m ≥ 1`; `ω_0 = 0` (implicit in the text, §13.8); `ω_{k+1} > ω_k` for every `k`; and
`ω_m·10000·fd ≥ 2·31416·fn` (`ω_m ≥ 2·3.1416·f ≥ 2πf`, so `π` never enters the checker).
Adjacent slices share their endpoint by construction (one list per leaf).

### 13.4 The 2n system of one slice `[ω_k, ω_{k+1}]`

`(M, r, σ, o)` is the form-1 gain system of §9.3 of the leaf (unchanged; `σ = −1`, `o = g`),
forms of length `Lt`. Every form below has length `Lt + 1`: symbol `Lt` is `ε_ω`, and
`lift1(A)` appends one zero coefficient. With `ωc = (ω_k + ω_{k+1})/2`,
`ωr = (ω_{k+1} − ω_k)/2` (exact rationals) and, for an exact rational `v`,
`qc(v) = (rnd(v.num·D, v.den).q, [0]*(Lt+1), e ≠ 0 ? 1 : 0)` (§2 `rnd`) and
`qw(v)` the same with the rounded value as coefficient of `ε_ω` and centre `0`:

- `A` is a map (row, column) → form over `0..2n−1`: `A[i][k] = A[n+i][n+k] = lift1(M[i][k])`
  for every entry present in `M`; for every `C[i][k] ≠ 0`, `W = add(qc(ωc·C[i][k]),
  qw(ωr·C[i][k]))` (§3.1 `add`), `A[n+i][k] = W`, `A[i][n+k] = neg(W)`.
- `b` (2n forms): `b_i = lift1(r_i)` for `i < n`, `b_{n+i}` the zero form (loop gain: no `c_u`
  term, §13.1).

Signs: §9.3's `r` is `−∂F'/∂v_β` (the negated test-voltage column of the broken netlist), so
`b = [r; 0] = −blkR(∂F'/∂v_β)`, and with `σ = −1` the loop gain is `T = −x_g` (real part row
`o = g`, imaginary part row `n + o`).

The ω symbol: §13.3 gives `ω_{k+1} > ω_k`, so `ωr > 0`; for every `ω` of the slice,
`ε_ω = (ω − ωc)/ωr ∈ [−1, 1]`, the SAME symbol (index `Lt`) in every entry of `A`. `qc(v)` and
`qw(v)` enclose `v` and `v·ε_ω` with the `rnd` error in the remainder (`|v − q/D| < 1/D`,
remainder `1` when inexact), so each `W` encloses `ω·C[i][k]` for every `ω` of the slice.

### 13.5 The preconditioner (computed by the checker; normative operation order)

`Ac[i][k] = A[i][k].c` (0 for a missing entry), a 2n × 2n integer matrix at scale D. Gauss–
Jordan on the augmented rows `a_i = Ac[i] ++ (D·e_i)` (length 4n): for `j = 0..2n−1`:
1. pivot `p` = the first `i ≥ j` with the largest `|a_i[j]|`; if `a_p[j] = 0`, failure
   `freq-singular`;
2. swap rows `j` and `p`;
3. with `π = a_j[j]` and `s = sign(π)`: `a_j[k] := rnd(s·a_j[k]·D, |π|).q` for every `k`
   (in increasing `k`; all from the row before the update);
4. for every `i ≠ j` in increasing order with `f = a_i[j] ≠ 0`:
   `a_i[k] := a_i[k] − rnd(f·a_j[k], D).q` for every `k` (with the updated row `j`).
`K = ` the right halves (2n × 2n, scale D). Its accuracy does not affect soundness (§6.4's
bound holds for any `K`); only its integers must match.
`x̃_i = rnd(Σ_k K[i][k]·b_k.c, D).q` (scale D).
The soundness proof treats `K` and `x̃` as arbitrary integers (the checker computes both, so
their shapes hold by construction). Gauss–Jordan itself needs no proof.

### 13.6 Bounds, the tube and the comparisons

- `B2` (scale D²) = §6.4 with `C := K`, `J := A`, size 2n; `R3` (scale D³) = §9.4's `Rg3` with
  `Cg := K`, `M := A`, `r := b`, `xg := x̃`, size 2n.
- The tube `u` (2n integers, scale D) by the monotone iteration, with `(qn, qd) = (9, 10)` and
  the inflation `(65, 64)`: `u_i := ceil_div(R3_i·qd·65, qn·64·D²) + 1`; then repeat at most
  400 times: `bw_i = Σ_k B2[i][k]·u_k`, `ν_i = ceil_div((bw_i + R3_i)·qd·65, qn·64·D²) + 1`;
  if `ν_i ≤ u_i` for every `i`, stop; else `u_i := max(u_i, ν_i)`. No stop: failure `freq-w`.
  Then, explicitly, `u` has `2n` entries and `u_i ≥ 1` for every `i`, else `freq-w` (the iteration always gives it; the
  check spares a lemma). The 400-round cap, the `(65, 64)` inflation and the `+1` are
  heuristics with no role in soundness: the proof uses only the final `u` and the comparisons
  below, with `bw_i = Σ_k B2[i][k]·u_k` recomputed from that final `u`.
- For each row `i` in order (as §9.5): `bw_i·qd ≤ qn·u_i·D²`, else `freq-contraction`;
  `bw_i + R3_i ≤ u_i·D²`, else `freq-enclosure`.
- UGF: with `Tr = σ·x̃_o`, `Ti = σ·x̃_{n+o}` and, for `w ≥ 0` (here `w = u ≥ 1 > 0`),
  `δ(c, w) = magLo(c − w, c + w)`, i.e. `0` if `c − w ≤ 0 ≤ c + w`, else
  `min(|c − w|, |c + w|)`: `δ(Tr, u_o)² + δ(Ti, u_{n+o})² ≥ D²`, else `freq-ugf` (`|T|² ≥ 1`
  over the slice's box; no square root).

A leaf passes iff every stage of §6 and §9.5 passes (the gain `min` of the same spec, if any)
and every slice passes; the cover passes iff every leaf does.

### 13.7 What the comparisons give

`|I − K·A| ≤ B2/D²` and `|K·(A·x̃ − b)| ≤ R3/D³` over all symbol values (§6.4, §9.4 on the
2n system); with `B·u ≤ q·u` and `B·u + R ≤ u` the real system `[[M, −ωC], [ωC, M]]·[xr; xi] =
[r; 0]` has, for every `ω` of the slice and every point of the leaf, a unique solution with
`|x − x̃| ≤ u/D` (method A), i.e. `T(jω) = σ·(x_o + j·x_{n+o})` lies in the box of §13.6.

### 13.8 Certificate text (`NC4`)

```
ucert := "NC4" n m nmos utree
utree := "S" dim cut utree utree
       | "L" c0[n] S[n·(m+1)] C[n·n] w[n] tag[nmos] Cg[n·n] xg[n] wg[n] "W" k ω[k]
```

`ω[k]` are `ω_1 … ω_k` (decimal non-negative integers, rad/s); `ω_0 = 0` is implicit. Nothing
else per slice: the preconditioner, `x̃` and `u` are computed (§13.5, §13.6). Tokens, numbers
and parser failures as in §8.1/§8.4.

### 13.9 Cost (prototype, Python ints, 1 thread; measurements)

Per slice: one 2n × 2n Gauss–Jordan, `B2` (`O((2n)³·Lt)`), `R3`, about 35–45 iterations of
`u`. Measured with slices from a float producer (an early Python prototype):
`ota5_unity` + CL 1.0 ms per slice, `miller2_unity` 1.8 ms, `fc_unity` 16.1 ms (2n = 24,
`Lt + 1 = 81`).

### 13.10 Stage S2: intrinsic gate capacitance per region

Normative. S2 adds each MOS device's intrinsic (Meyer) gate capacitance,
chosen by the device's region tag in the leaf. With `cox = 0` for both polarities it is exactly
S1 (every integer of §13.4–§13.6 unchanged). Implementations: Python `gen/net/freq.py`
(`two_terminal_caps`, `cap_pair`, `leaf_caps`, `slice_system` with `Cr`); Lean
`NetCheck/Freq.lean`, a chain parallel to S1 with 2-suffixed names (S1's functions keep their
signatures): `elemCapsR`, `capsR`, `capCR N regs = (Cc, Cr)`, `ugfStructureOk2` (S1's check and
`coxN ≥ 0`, `coxP ≥ 0`), `capEntries2`, `sliceA2`, `sliceOk2`, `slicesPass2`, `checkUgfLeaf2`,
`checkULeaf2`, `checkUTree2`, `checkCoverUgf2`, `checkUCert2` (the same `NC4` text). Trusted
definitions `AnalogLean/Net/FreqS2.lean` (`mosRegion`, `MeyerAdm`, `CapAdm`, `LoopGainAtC`,
`MeetsUGF2`); checker-independent lemmas `AnalogLean/Net/FreqS2Lemmas.lean` (`capAdm_box`: every
admissible `C` lies in the checker's box under the guards; `meetsUGF2_of_slices`); soundness
`AnalogLean/Net/Sound/FreqS2.lean` (`capCR_ok`, `capW2_encl`, `sliceOk2_sound`,
`checkULeaf2_sound`, `checkCoverUgf2_sound`, `checkUCert2_sound`, conclusion `MeetsGain ∧
MeetsUGF2`). Vectors `NetCheckTests/FreqCox.lean` (`vectors.py freqcox`). Modules:
`Ota5UnityUgfCox` (≥ 20 MHz) and `Miller2UnityUgfCox` (≥ 13 MHz); axiom-audit kind `ugf2`
(statement template with `checkUCert2` and `MeetsUGF2`).

Inputs. Per polarity the gate-oxide capacitance `cox` (F/µm², exact rational `≥ 0`; ranges
file `cox = <value>` under `[process.n]` / `[process.p]`, optional, default 0; a constant: unlike
`lambda0` it cannot be ranged). Netlist fields `coxN`, `coxP : Rat` (default 0, printed only
when nonzero, so S1 modules are unchanged). Structure check (failure `structure`): `cox ≥ 0`.

Per MOS `(d, g, s, b)` with `W·L = wl·l·l` (µm², multiplicity included) and
`X = cox·W·L` (F), the leaf's region tag `ρ` of the device (§6.3; every tube point of the leaf
satisfies the strict guards of `ρ`, so `ρ` is the true region at the DC solution; the tags are
taken from `L.regions` in netlist MOS order, as `Net.expandTags` does; `capsR` reads a missing
tag as `cutoff`, which never happens on a passing leaf because the structure stage requires
`L.regions.length = N.mosList.length`, `NetCheck/Leaf.lean` `shapeOk`) gives three
two-terminal capacitors as centre ± radius (F), appended after the device's two overlap
capacitors of §13.2, in this order:

| `ρ` | `(g, s)` | `(g, d)` | `(g, b)` |
|---|---|---|---|
| sat | `2/3·X ± 0` | `0 ± 0` | `0 ± 0` |
| triode | `7/12·X ± 1/12·X` (= [1/2, 2/3]·X) | `1/4·X ± 1/4·X` (= [0, 1/2]·X) | `0 ± 0` |
| cutoff | `1/3·X ± 1/3·X` (= [0, 2/3]·X) | `0 ± 0` | `1/2·X ± 1/2·X` (= [0, 1]·X) |

Every other capacitor (C cards, overlaps) has radius 0.

The two matrices (exact rationals, µF; `c' = 10⁶·c`, `r' = 10⁶·r`), per two-terminal capacitor
`(a, b, c ± r)` in order, skipped when `a = b` (it contributes 0 at every value):
- centre `Cc`: the stamping of §13.2 with `c'`;
- radius `Cr` (entrywise `≥ 0`): if `a` is free `Cr[a][a] += r'`; if `b` is free
  `Cr[b][b] += r'`; if both are free `Cr[a][b] += r'` and `Cr[b][a] += r'`.
Every capacitance matrix `C` of the admissible set below satisfies `|C − Cc| ≤ Cr` entrywise
(triangle inequality over the stamps), so a check that holds for the entrywise box
`{C : |C − Cc| ≤ Cr}` holds for the admissible set (the box is larger: the correlation between
a device's stamps is not used).

Slice system (§13.4 changed in one place). For every `(i, k)` with `Cc[i][k] ≠ 0` or
`Cr[i][k] ≠ 0`: `W = add(qc(ωc·Cc[i][k]), qw(ωr·Cc[i][k]))` as before, then
`W.r += ceil_div(ω_{k+1}·Cr[i][k].num·D, Cr[i][k].den)` (`ω_{k+1} = ωc + ωr`, the slice's upper
end, an integer), and `A[n+i][k] = W`, `A[i][n+k] = neg(W)` (`neg` keeps `r`). Soundness: for
`ω` in the slice and `|δ| ≤ Cr[i][k]`, `ω·(Cc + δ) = ωc·Cc + ωr·Cc·ε_ω + ω·δ` and
`|ω·δ| ≤ ω_{k+1}·Cr[i][k]`, so `W` encloses `ω·C[i][k]` with the extra error in its remainder.
Nothing else changes: `Ac` uses centres only (§13.5); `B2` (§6.4) and `R3` (§9.4) already
carry every entry's remainder (`|K|·Ar` in `B2`, `|K|·(Ar·|x̃| + br)` in `R3`), so the
enclosure of §13.7 holds for every `ω` of the slice, every point of the leaf and every `C` of
the box.

Trusted definition (`AnalogLean/Net/FreqS2.lean`). The capacitance is not one matrix of `N`;
it depends on the true region of each device at `(p, v)`. Region at `(p, v)` (`mosRegion`,
from the semantics' own bias, `vov = vgs − vt(p, vsb)`): sat if `vov > 0 ∧ vds ≥ vov`; triode if
`vov > 0 ∧ vds < vov`; cutoff if `vov ≤ 0`. Admissible values per device (`MeyerAdm`):
`(cgs, cgd, cgb)/(cox·W·L)` in the box of its region: sat `{2/3} × {0} × {0}`; triode
`[1/2, 2/3] × [0, 1/2] × {0}`; cutoff `[0, 2/3] × {0} × [0, 1]`. Admissible matrices
`CapAdm N p v C`: `C = capM N` (S1: cards and overlaps) plus, per MOS, the stamps of
`(g, s, cgs)`, `(g, d, cgd)`, `(g, b, cgb)` for an admissible choice. Spec:
`MeetsUGF2 N p v dev f := 0 < f ∧ (∃ C, CapAdm N p v C) ∧ ∀ C, CapAdm N p v C →
∀ ω ∈ [0, 2πf], ∃ T, LoopGainAtC N p v dev C ω T ∧ 1 ≤ ‖T‖` (`LoopGainAtC` = `LoopGainAt` with
`C` given; the middle conjunct keeps the statement from holding vacuously). A set, not one
formula, because `Level1T` has no surface potential (`φ`), which the Meyer formulas need in
cutoff, and because the triode formula is bias-dependent; the boxes contain ngspice MOS1's Meyer
values for every `φ > 0` (below), and taking the whole interval is conservative. In saturation
the set is one point, so for an all-saturated circuit (every device saturated by `MeetsSpec`
when `triode_by_design` is empty, as in both modules) the statement is about one matrix.
- Direction of what is omitted: junction capacitances (Cdb, Csb), gate-bulk overlap (CGBO) and
  other bias-dependent capacitances are not modelled; relative to a full device model the
  effect of the omitted capacitances is unknown in sign. Cgb outside
  cutoff is zero in MOS1's Meyer model, not in BSIM-class models.
- Orientation (as `chanCur`): the bias after the polarity normalisation (`vgs`, `vds`, `vsb`
  times the device's sign, as `mosDrainCur`; the stamps themselves are polarity-free). When the
  normalised `vds < 0` the labelled source and drain trade roles: `vov` uses `vsb` taken from the
  labelled drain, and the boxes apply to `(cgs', cgd')`, the capacitances from the gate to the
  labelled drain and to the labelled source. The set is then right for every `v`; at a checked
  leaf the strict guards give `vds > 0` at every tube point, so the swap never applies there and
  the checker uses the labelled orientation.
- The break (`LoopGainAtC` for `dev`): every stamp, the broken device's intrinsic `(g, s)`,
  `(g, d)`, `(g, b)` included, uses the ORIGINAL netlist `N` (the device's original gate node),
  with its region from `N` at `v`, exactly as S1's overlaps in `capM N`: the broken device's gate
  capacitance loads its original gate node, not the test source.

Correspondence with ngspice MOS1 (LEVEL=1, `DEVqmeyer`, AC at the operating point; full
capacitances, `vgst = vgs − von`, `X = Cox·W·L`):
- `vgst > 0`, `vds ≥ vgst` (saturation): `Cgs = 2/3·X`, `Cgd = 0`, `Cgb = 0` exactly;
- `vgst > 0`, `vds < vgst` (triode): `Cgs = 2/3·X·(1 − (vgst − vds)²/(2·vgst − vds)²)`,
  `Cgd = 2/3·X·(1 − vgst²/(2·vgst − vds)²)`, `Cgb = 0`: `Cgs ∈ [1/2, 2/3]·X`,
  `Cgd ∈ [0, 1/2]·X` over `0 ≤ vds < vgst`;
- `−φ/2 < vgst ≤ 0`: `Cgs = 2/3·X·(1 + 2·vgst/φ)`, `Cgd = 0`, `Cgb = −vgst/φ·X`;
  `−φ < vgst ≤ −φ/2`: `Cgs = 0`, `Cgb = −vgst/φ·X`; `vgst ≤ −φ`: `Cgb = X`; so in cutoff
  `Cgs ∈ [0, 2/3]·X`, `Cgd = 0`, `Cgb ∈ [0, 1]·X` for every `φ > 0`.
ngspice's `Cox = ε_ox/TOX` with `ε_ox = 3.9·8.854214871e-12` F/m (the constant 3.453133e-11
differs by 2e-6 relative); the deck's W, L are read as metres, so the cross-check sets
`TOX = 3.9·8.854214871e-12 / cox` with `cox` the F/µm² number. ngspice's region boundary uses
its own threshold (square-root body effect with PHI = 1e6 V in the cross-check cards, within
2e-8 V of the project's linear one); the DC margin keeps every pinned saturated device 20 mV
inside the saturation piece.

### 13.11 Stage S3: phase margin

Normative (the sharded emission of §13.12 is not implemented). Implementations: Python
`gen/net/freq.py` (`mu_slice_system`, `pm_verdict`, the rotated verdict `rot_ab`/`rot_rhs`/
`pm_encl`/`rot_ok`, `pm_omega_slice` (one enclosure for the UGF test and the PM verdict),
`pm_slice_check`, `pm_slices_ok`, `pm_structure`, `check_pm_leaf`, `check_pm_cover`, `NC5` text
`to_lean_pm_text`/`parse_pm_text`); producer `freq_search.produce_pm`; front end
`ranges.parse_pm`/`pm_t`; module emission `prove.py` (`lean_pm_body`, audit kinds `pmugf2`/`pm2`).
Lean checker `NetCheck/FreqPM.lean` (names at the end of this section); trusted definition
`Net.MeetsPM2` (`AnalogLean/Net/FreqS2.lean`); contract `AnalogLean/Net/FreqPM2.lean`
(`PMSliceSem2`, `meetsPM2_of_slices`); soundness `AnalogLean/Net/Sound/FreqPM.lean`. Module:
`Miller2UnityPmCox` (gain ≥ 4000, UGF ≥ 13 MHz, PM ≥ arctan(2887/5000) = 30.0021°).

What a passing check means. With `[spec.pm]` (break device `dev`; a rational `t > 0` chosen by the
front end): for every parameter point of the ranges, everything of §9.1, and
`Net.MeetsPM2 N p v dev t`: `0 < t`, an admissible capacitance matrix exists (§13.10, `CapAdm`) and for
every admissible `C` and every finite `ω ≥ 0` the loop gain `T(jω)` (§13.1, `LoopGainAtC`)
exists and, wherever `|T| ≥ 1`, `|arg(−T)| ≥ arctan t`; with `[spec.ugf]` also
`Net.MeetsUGF2 N p v dev f`. With `cox = 0` for both polarities the admissible set is `{capM N}`
and `MeetsPM2` is S1's `MeetsPM` (`meetsPM2_iff`). Not a stability statement (see `MeetsPM`'s
docstring and the module docstring).

Ranges file: `[spec.pm] break = "<dev>.g", min_deg = <φ>` with a
decimal `φ`, `0 < φ < 90`; no ranged `t`. Front-end rules (failure before any search):
- `[spec.pm]` requires `[spec.gain]` (form 1) with the same break, and `[spec.gain]`'s `min ≥ 1`.
  Reason: if `|T(0)| < 1` at some parameter point the PM statement could hold with no crossover
  at all; the gain theorem with `min ≥ 1` rules that out. The front end refuses both
  (`ranges.parse_pm`), and the structure check repeats them: `pmStructureOk2` is §13.10's
  `ugfStructureOk2` (with `f`, or `1` without `[spec.ugf]`), then `t > 0`, then the gain bound
  `min ≥ 1` (`min.den ≤ min.num`); failure `structure`. The break device itself is not in
  `PMSpec`: the module's proof term ties it to `gainSpec` by `rfl`.
- `t = ⌈tan(φ°)·10⁴⌉/10⁴` (rounded up, four decimals; computed in 50-digit decimal arithmetic
  with `10⁻³⁰` added before the ceiling, so `arctan t ≥ φ°`). The theorem states
  `arctan t ≤ |arg(−T)|` with that `t`. The docstring (`prove.pm_doc`) prints `t` as a fraction
  and a decimal, says "The theorem states arctan(t); that this is <arctan t in degrees, rounded
  down> ≥ <min_deg>° is arithmetic outside the theorem", then "phase margin ≥ <min_deg>° at every
  crossing of |T| = 1"; it says that `|arg(−T)|` is unsigned (a lag beyond 180° counts as a
  positive angle), that the phase condition is vacuous wherever `|T| < 1` and where the gain and
  UGF conjuncts make it bind, and what the statement does not say (closed-loop stability, ω = ∞,
  gain margin, other loops).
- Module conclusion: with `[spec.ugf]` also present, `MeetsGain ∧ MeetsUGF2 ∧ MeetsPM2` from one
  certificate (`checkPMUgfCert2_sound`, audit kind `pmugf2`); without it, `MeetsGain ∧ MeetsPM2`
  (`checkPMCert2_sound`, kind `pm2`).

Combined UGF + PM (one certificate, the `ω` list shared): the list checks are those below plus
§13.3's `ω_m ≥ 2·3.1416·f`. Every `ω` slice gets the PM verdict. The UGF test (§13.6; failure
`freq-ugf`) applies to a PREFIX of the `ω` list: the slices `[ω_{j−1}, ω_j]` for `j = 1 … p`,
where `ω_p` is the first breakpoint with `ω_p·10000·fd ≥ 2·31416·fn` (equivalently, the slices
with `ω_{j−1}·10000·fd < 2·31416·fn`). The prefix covers `[0, 2·3.1416·f]` and is the
`SliceChain` given to `meetsUGF2_of_slices` (`FreqS2Lemmas.lean`). Edge case: when a breakpoint equals `2·3.1416·f`
exactly, it is `ω_p` and the next slice gets no UGF test (correct: the band ends there). The
producer puts a breakpoint at or just above `2·3.1416·f`.

Two slice lists per leaf:
- `ω` slices `0 = ω_0 < ω_1 < … < ω_m` (integers, rad/s, `m ≥ 1`), the system of §13.4;
- `μ` slices `0 = μ_0 < μ_1 < … < μ_k` (integers, units of 10⁻¹⁵ s, i.e. `μ = μ_j·10⁻¹⁵` s/rad,
  `k ≥ 1`) for `μ = 1/ω` above `ω_m`.
List checks (failure `pm-slices`): both rising from 0, `m ≥ 1`, `k ≥ 1`, and
`μ_k·ω_m ≥ 10¹⁵` (`μ_e·ω_e ≥ 1`: every `ω > ω_m` has `1/ω ∈ (0, μ_e]`, `inv_mem_tail`).

The `μ` system of a slice `[μ_a, μ_b]` (exact rationals `μc = (μ_a + μ_b)/(2·10¹⁵)`,
`μr = (μ_b − μ_a)/(2·10¹⁵)`, `μ = μc + μr·ε_μ`, symbol `ε_μ` at index `Lt`). Dividing
`(M + jωC)x = r` by `jω` gives, for the same `x`, `(C − jμM)x = −jμ·r`, i.e. the real system
`[[C, μM], [−μM, C]]·[xr; xi] = [0; −μ·r]` (`pmK .mu M C μ = blkF C (−M) μ`, `pmR .mu`). Forms
(length `Lt + 1`):
- the sums first: the μ entries are `μ·(Σ of the entries of M at (i,k))`, one per position that
  has any entry (`mergeM`), and the μ right-hand side is `neg(μ·(Σ of the entries of r at row
  i))`, one per row that has any (`mergeR`); the sums are exact (`add` of §3). Rounding each
  entry's product separately gives different integers and is not this check;
- `μ·F` for such a sum `F` (`muMulF`): `P = scale(lift1(F), μc.num, μc.den)` (§3:
  centre and coefficients `rnd(·μc.num, μc.den)`, remainder `ceil_div(|μc.num|·F.r + Σ rounding
  errors, μc.den)`); `P.a[Lt] :=
  rnd(μr.num·F.c, μr.den).q` (+1 to the remainder if inexact); `P.r += ceil_div(μr.num·(Σ_k
  |F.a_k| + F.r), μr.den)` (the products `ε_μ·ε_k` and `ε_μ·remainder` bounded by 1);
- `A[i][k] = A[n+i][n+k] = qc(C[i][k])` for `C[i][k] ≠ 0` (S2: remainder `+ ceil_div(
  Cr.num·D, Cr.den)`, no `ω` factor); `A[i][n+k] = μ·M[i][k]`, `A[n+i][k] = neg(μ·M[i][k])`
  for every position of `M` (summed as above); `b_i = 0`, `b_{n+i} = neg(μ·r_i)` (`r_i` the
  row sum).
At `μ = 0` the matrix is `[[C, 0], [0, C]]`: the first `μ` slice needs `C` invertible (every
free node capacitive); with a cap-free node the Gauss–Jordan fails (`freq-singular`).

Per slice (`ω` or `μ`): §13.5 (preconditioner, `x̃`), §13.6 (`B2`, `R3`, tube `u`, `u_i ≥ 1`,
the row comparisons; failures `freq-*` as there), then the PM verdict instead of the UGF test
(failure `pm-verdict`), on `Tr = σ·x̃_o`, `Ti = σ·x̃_{n+o}` (scale `D`; `σ = −1` for the form-1 loop break, so `Tr = −x̃_o`, `Ti = −x̃_{n+o}`: `T = −x_g` at the gate node) with `lr = Tr − u_o`,
`hr = Tr + u_o`, `li = Ti − u_{n+o}`, `hi = Ti + u_{n+o}` and `t = (tn, td)`:
`max(lr², hr²) + max(li², hi²) < D²` (no `|T| = 1` in the slice), or `lr·tn + li·td > 0`, or
`lr·tn − hi·td > 0` (sector: `|arg(−T)| > arctan t`, `sector_of_encl`). This is `PMVerdict t`
on the box of `T` (`pm_of_verdict`). A leaf passes iff the DC and gain stages pass and every
slice of both lists passes.

Rotated verdict (Python reference `freq.rot_ab`, `rot_rhs`,
`pm_encl`, `rot_ok`; Lean `rotPair`, `rotB`, `pmEncl`, `pmRotOk` in `NetCheck/FreqPM.lean`). When the axis verdict above fails on a slice whose enclosure passed
(§13.5–§13.6), the checker tries once more in a frame turned to `T`'s centre. Nothing travels in
the certificate: `a`, `b` are recomputed from `x̃`.
- `a`, `b`: with `T̃r = σ·x̃_o`, `T̃i = σ·x̃_{n+o}`, `g = max(|T̃r|, |T̃i|)`; if `g = 0` the slice
  fails; else `a = rnd(R·T̃r, g).q`, `b = rnd(R·T̃i, g).q` with `R = 10⁴` (so `max(|a|, |b|) = R`
  and `a² + b² ≥ R²`; `rnd` as §2).
- Rotated right-hand side, exact: with `imul(F, k) = (k·F.c, k·F.a, |k|·F.r)` for an integer `k`
  (`Form.smul`) and `add` of §3 (Lean `rotB` emits the two products as separate entries of the
  same row; `xTilde` and `gainRg` sum them, the same integers), `b'_i = add(imul(b_i, a), imul(b_{n+i}, b))`, `b'_{n+i} = add(imul(b_{n+i},
  a), imul(b_i, −b))` for `i < n` (`(a − jb)·(b_re + j·b_im)`; the same rule for the `ω` system's
  `[r; 0]` and the `μ` system's `[0; −μ·r]`).
- Same `A`, `K` and `B2` as the axis pass (they do not depend on `b`); `x̃'_i = rnd(Σ_k K[i][k]·
  b'_k.c, D).q` (as §13.5), `R3'` by §13.6 from `(A, b', K, x̃')`, the tube `u'` by the §13.6
  iteration on `(B2, R3')`, `u'_i ≥ 1`, and both row comparisons of §13.6 for every row; any
  failure fails the slice (`pm-verdict`).
- With `lr = σ·x̃'_o − u'_o`, `hr = σ·x̃'_o + u'_o`, `li = σ·x̃'_{n+o} − u'_{n+o}`,
  `hi = σ·x̃'_{n+o} + u'_{n+o}` (the box of `T' = (a − jb)·T`, scale `D`): pass if
  `max(lr², hr²) + max(li², hi²) < (a² + b²)·D²` (`|T| < 1` on the slice), or if for all four
  corners `(X, Y) ∈ {lr, hr} × {li, hi}` the point `(a·X − b·Y, a·Y + b·X)` (`= (a² + b²)·T`)
  has `x·tn + y·td > 0`, or for all four `x·tn − y·td > 0` (the half-planes of the axis verdict;
  a box is convex, so its corners decide; a positive factor keeps every sign).
Soundness (`rotB_rok`, `pmRotOk_sound`, `pm_of_verdict_rot`): `y = (a − jb)·x` solves `(M + jωC)·y = (a − jb)·r_c` (and the
`μ` form) by linearity, so §13.6's enclosure lemmas apply unchanged to `b'` with the axis `K`,
`B2`; new: `imul` is exact (`imul_encl`), `T' = (a − jb)·T` and `|T'|² = (a² + b²)·|T|²`, the
corner lemma for a half-plane over a box, and the sector/magnitude conclusion transported back
by the positive factor. No new trusted definition.
Measured (Python reference with the integer rule above and `muMulF` by `scale`, S2 caps,
`miller2_unity_ugf_cox.toml` gain cover, combined UGF ≥ 13 MHz and PM ≥ 45° (`t` = 10001/10000),
`tube` split rule, 4 jobs, 2026-12-10): 45° closes with 2,226 leaves (2,120 splits), 85,565 `ω` +
24,486 `μ` slices, produce 266 s wall; re-check of every leaf 265 s CPU (2.41 ms per slice with
DC and gain); `NC5` 3.66 MB; Lean not measured (estimate 265 s × 5.6 ≈ 25 min, a single module
of that length is the reason for sharding, §13.12). 45° is closed in the Python reference only:
no 45° module exists. The float-`a`, `b` prototype gave the same
leaf and slice counts. On the hardest gain leaf, 45° took 112 leaves with the rotated
verdict and 196 without it; 50° closed there only with it (640 leaves).

Certificate text `NC5`: the `NC4` leaf (§13.8) followed by `"U" k μ[k]`
(`μ_1 … μ_k`, decimal non-negative integers; `μ_0 = 0` implicit); tokens and numbers as §8.1.

Earlier measurements (Python ints, not Lean; 2026-12-10, BEFORE the rotated verdict and the
`tube` split rule existed: axis verdict only, `sens` split rule; superseded for the ceiling by
the 45° figure above; `ω_m` = 6.3e10 rad/s, `μ_k` =
15,874). Capacitance model stated per row: S1 = C cards + overlaps; S2 = S1 + Meyer (cox 8.4
fF/µm², `miller2_unity_ugf_cox.toml`).
- Greedy integer-only slices per gain-cover leaf, no splitting: `ota5_unity_cl` (S1), `t` = 1.54
  (57.0°): 60 leaves, 2,294 `ω` + 660 `μ` slices, 0 failures, 3.8 s. `miller2_unity` (S2), `t` =
  0.78 (37.95°; sampled PM minimum 53.8°, float, S2): 104 of 106 leaves fail near 1.6e8 rad/s.
- Producer with parameter splitting (`freq_search.produce_pm`, untrusted; every slice confirmed
  by `pm_slice_check`; a failing leaf is bisected in the parameter whose range moves the float
  `T` most at the failing slice; bisecting the widest relative coordinate instead gave 69 leaves
  per gain leaf on the first 4 leaves, against 6), `miller2_unity` (S2), `t = ⌈tan φ·10⁴⌉/10⁴`,
  4 jobs; re-check = every leaf's DC, gain and slice checks again, CPU summed over processes:

  | φ | leaves (splits) | `ω` + `μ` slices | produce (wall) | re-check (CPU) | `NC5` text |
  |---|---|---|---|---|---|
  | 37.95° | 1,581 (1,475) | 65,806 + 17,391 | 164 s | 164 s (1.97 ms/slice) | 2.65 MB |
  | 30° | 245 (139) | 10,897 + 2,695 | 28 s | 25 s | 0.41 MB |
  | 25° | 146 (40) | 7,042 + 1,606 | 15 s | 16 s | 0.25 MB |

  Ceiling of THAT producer (axis verdict only, `sens` split rule, depth cap 12 bisections below
  a gain leaf, wall-clock cap per run): 40°
  NOT closed: 4,370 leaves passed and 11 failed at the depth cap (all `pm-verdict` near 1.8e8 rad/s),
  233k slices, 586 s; 42° NOT closed within 430 s (2,300 passed, 1,063 failed); 45° NOT closed
  within 309 s (1,274 passed, 1,258 failed). Against the sampled 53.8°, the integer method reaches
  about 38° to 40° with that producer; the gap is overestimation of the leaf's enclosure near
  crossover (`T`'s box is too wide for the sector), not the circuit. The rotated verdict and the
  `tube` split rule (above) moved the ceiling to 45° (Python reference); 50° did not close in
  486 s on 4 jobs. The module `Miller2UnityPmCox` (30°, with the final rule) has 128 leaves,
  5,646 `ω` + 1,408 `μ` slices and builds in 82 s in Lean (one module).

  Lean time is not measured; with a Lean/Python ratio of about 5.6 (measured once, on
  `FcUnityGain`), the estimate is 15 min, 2.3 min and 1.5 min.

Lean (`NetCheck/FreqPM.lean`, not imported by `NetCheck.lean`):
`PMSpec ⟨t, f : Option Rat⟩` (`f = some f` for the combined check), `PTree` (`.leaf d g ws mus`),
`pmStructureOk2`, `pmSlicesOk`, `inUgfPrefix`, `muMulF`, `muCapEntries`, `muA2`, `muB` (sparse:
rows `n + i` only; the reference's dense zero rows add nothing), `pmAxisOk`, `pmSliceOk`,
`omegaPass2`, `muPass2`, `pmLeafOk2`, the per-position sums `mergeAt`/`mergeM`, `mergeRAt`/`mergeR`, `checkPMLeaf2`, `checkPTree2`, `checkCoverPM2`, `NC5`
parser `parsePMCert`, `checkPMCert2`. Soundness `AnalogLean/Net/Sound/FreqPM.lean`:
`checkPMCert2_sound` (`MeetsGain ∧ MeetsPM2`) and, with `P.f = some f`, `checkPMUgfCert2_sound`
(`MeetsGain ∧ MeetsUGF2 ∧ MeetsPM2`). Vectors: `vectors.py freqpm` (`gen/net/pyref_gen/pm_vectors.py`).

### 13.12 Sharded PM modules (not implemented)

Not implemented: `prove` emits no shards and the audit has no shard kinds. The join lemmas
exist (`NetCheck/JoinPM.lean`: `ptree2_split`, `coverPM2`, and the S2 twins). The design: a PM certificate whose Lean
check would take tens of minutes (45° above: about 25 min estimated) is emitted as several
modules instead of one; the theorem is the single module's, unchanged.
- Skeleton: the top `d` levels of the cover tree (`d` chosen so each shard is a few minutes);
  each subtree `t_k` below it is a shard, with its literal box `B_k` (the box the cover reaches
  at that node: `lowerBox`/`upperBox` of the root box along the skeleton path) and depth budget
  `d_k = maxSplits − depth_k`.
- Shard module `<Name>Shard<k>`: `netlist`, `spec`, `gainSpec`, `pmSpec` imported from a base
  module `<Name>Base` (definitions only), the text of `t_k`, the tree `tk : NetCheck.PTree`
  parsed from it (`Parse.ptree n m nmos d_k` on its tokens; a text that does not parse gives a
  default tree that fails the check, so nothing rests on the parser) and one Bool theorem
  `kchecked : NetCheck.checkPTree2 netlist spec gainSpec pmSpec d_k t_k B_k = true :=
  by native_decide`. No `Net` statement, no `∃ p` clause.
- Join module `<Name>`: imports every shard; with the skeleton tree `t` written as a literal of
  `.split` nodes over the shards' `tk`, rebuilds `checkPTree2 … maxSplits t (rootBox ranges)
  = true` from the shard facts by the split equation (`checkPTree2 (k+1) (.split dim cut lo hi) B
  = (splitOk B dim cut && checkPTree2 k lo (lowerBox B dim cut) && checkPTree2 k hi (upperBox B
  dim cut))`, by `rfl`; `splitOk` and each `B_k` by `decide`), with `pmStructureOk2` and
  `rangesOk` by `decide`, then applies `checkCoverPMUgf2_sound` (or `checkCoverPM2_sound`). The
  final theorem `pm` is exactly the single-module statement (same audit template); its axioms
  are the standard three plus one `native_decide` axiom per shard.
- Lean: the split-node join lemmas for the S3 and S2 tree families are in `NetCheck/JoinPM.lean`
  (S1's are in `NetCheck/Join.lean`); entry at a box and soundness at a box are not needed.
- Audit: new kinds `pm-shard` (exactly one Bool theorem `kchecked` with the template above, no
  binders) and `pm-join` (the `pm` template; the axiom list is the standard three plus exactly
  one `<Name>Shard<k>.kchecked._native…` per shard, the shards equal to the join's imports).
  `prove --check` regenerates every shard and the join from the same inputs and certificate.
- Python: `prove` splits the `PTree` at depth `d`; the shard texts are the `NC5` leaf/split
  tokens of `t_k` under a header `NC5 n m nmos` (parsed by `Parse.ptree` at budget `d_k`).

### 13.13 Crossover bracket and phase margin in degrees

Normative. The crossover is not claimed unique (see "Not claimed" below).
Implementations: Python `gen/net/freq.py` (`below_ok`, `in_tail`, `tail_stop`; the tail rule in
`check_pm_leaf`, `check_pm_cover`), `gen/net/degrees.py` (`deg_ok`, `deg_witness`, `xover_t`), front
end `ranges.parse_xover` (`XoverSpec`).
Lean: `NetCheck/Degrees.lean` (`atanLo`, `halvings`, `piHi6`, `degOk`; core only, not imported
by `NetCheck.lean`), vectors `NetCheckTests/Degrees.lean` (`vectors.py degrees`,
`gen/net/degrees_vectors.py`); `NetCheck/FreqPMX.lean` (`XSpec ⟨fhi, deg, us⟩`, `inTail`,
`belowAxis`, `belowRot`, `pmxSliceOk` (one set of enclosures per slice for the UGF test, the tail
test and the PM verdict), `omegaPassX`, `muPassX`, `pmxStructureOk`, `pmxLeafOk`, `checkPMXLeaf`,
`checkPXTree`, `checkCoverPMX`, `checkPMXCert`; not imported by `NetCheck.lean`), vectors
`NetCheckTests/FreqPMX.lean` (`vectors.py freqpmx`, `gen/net/pyref_gen/xover_vectors.py`). Soundness:
`NetSound.checkPMXCert_sound` (`AnalogLean/Net/Sound/FreqPMX.lean`, with `degOk_sound` in
`AnalogLean/Net/Sound/Degrees.lean` and `Net.exists_crossover`), compiled, no hypotheses beyond
`P.f = some f` and the loop-gain kind; trusted statements `Net.MeetsXover2`, `Net.MeetsPMDeg2`
(`AnalogLean/Net/FreqXover.lean`). Kind `pmx2`; the `pmugf2`/`pm2` path of §13.11
is unchanged.

What a passing check means. With `[spec.gain]`, `[spec.ugf]` (`f`), `[spec.pm]` (`min_deg`) and
`[spec.xover]` (`fhi`), for every parameter point of the ranges: everything of §13.11's
combined check (`MeetsGain`, `MeetsUGF2 f`), and
- `Net.MeetsXover2 N p v dev f fhi`: `0 < f ≤ fhi`, an admissible `C` exists, and for every
  admissible `C`: for every `ω ≥ 2π·fhi` the loop gain exists and `‖T‖ < 1`; and some
  `ω_c ∈ [2π·f, 2π·fhi]` has `‖T(jω_c)‖ = 1`. With `MeetsUGF2 f` (`‖T‖ ≥ 1` on `[0, 2π·f]`):
  for `ω ≥ 0`, every frequency with `‖T‖ < 1` is above `f` and every frequency with `‖T‖ ≥ 1` is
  below `fhi`; so the first drop of `‖T‖` below 1 lies in `[f, fhi)`, and at least one crossing
  `‖T‖ = 1` lies in `[f, fhi]`. The crossing is not claimed unique (that needs `‖T‖` monotone on the bracket: a
  derivative system per bracket slice; not implemented);
- `Net.MeetsPMDeg2 N p v dev θ` (`θ = min_deg`, a rational in degrees): `0 < θ`, an admissible
  `C` exists, and for every admissible `C` and every `ω ≥ 0` the loop gain exists and, wherever
  `‖T‖ ≥ 1`, `θ·π/180 ≤ |arg(−T)|` (so at every crossing). It follows from `MeetsPM2 t` and the
  checked rational fact `degOk t θ us` below (`θ·π/180 ≤ arctan t`), proven in Lean, not
  arithmetic outside the theorem.

The existence half is the intermediate value theorem on `ω ↦ ‖T(jω)‖` over
`[2π·f, ω_t]` (`ω_t ≥ 2π·f`: a point of the tail where `‖T‖ < 1`, and `‖T(2π·f)‖ ≥ 1`), with
`T` continuous in `ω` where `J' + jωC` is invertible (every `ω ≥ 0`, from §13.11): a lemma about
the trusted definitions, independent of the checker.

Ranges file: `[spec.xover] break = "<dev>.g", max_hz = <fhi>` (decimal, exact rational); front
end rules (failure before any search): `[spec.xover]` requires `[spec.ugf]` and `[spec.pm]` with
the same break, and `max_hz ≥ [spec.ugf] min_hz`. The structure check repeats `f ≤ fhi`
(`fhi > 0` follows) and `degOk`; failure `structure`.

`t` and the witnesses. With `[spec.xover]` the sector slope `t` of §13.11 is `xover_t(θ)`: the
first `t = pm_t(θ) + (2^j − 1)·10⁻⁴` (`j = 0, 1, …`; doubling, since near 90° one step of 10⁻⁴
moves `arctan t` by about `10⁻⁴/t²`) for which `deg_witness` finds witnesses that pass `degOk` (§13.11's
`t` alone is rounded up to 10⁻⁴ only and may sit 10⁻³⁰ above `tan θ°`). The witnesses `us =
[u_1, u_2, u_3]` are rationals with denominator `10¹²`: `u_i = ⌊tan(arctan(x_{i−1})/2)·10¹² − 1⌋
/ 10¹²` (50 digits), `x_0 = t`, `x_i = u_i`. Untrusted: the check below decides.

`degOk t θ us` (exact rationals; `us` any length `k`, front end `k = 3`): `θ > 0`; with `x_0 = t`:
for each `i = 1 … k`, `0 ≤ u_i < 1` and `2·u_i ≤ x_{i−1}·(1 − u_i²)`, then `x_i = u_i`; finally
`x_k ≥ 0` (for `x < 0`, `P(x) ≥ arctan x`; `P(−3) > 0`) and `θ·3141593 ≤ 180·10⁶·2^k·P(x_k)` with `P(x) = x − x³/3 + x⁵/5 − x⁷/7`. Meaning:
`arctan x ≥ P(x)` for `x ≥ 0` (derivative `x⁸/(1 + x²) ≥ 0`); `2u/(1 − u²) ≤ x` with
`0 ≤ u < 1` gives `2·arctan u = arctan(2u/(1 − u²)) ≤ arctan x` (Mathlib `two_mul_arctan`,
`arctan_le_arctan_iff`); `π < 3.141593` (`Real.pi_lt_d6`). So `θ·π/180 < 2^k·arctan x_k ≤
arctan t`. With `k = 3`, `u_3 ≤ tan(11.25°)`, the series error is below
`2³·u₃⁹/9 < 5·10⁻⁷` rad (about 4.3·10⁻⁷ at `u₃ = tan 11.25°`).

Tail rule (per leaf, after §13.11's slice checks). A slice passes "below 1" when §13.11's
magnitude branch holds on its axis box (`max(lr², hr²) + max(li², hi²) < D²`) or, when the
rotated enclosure exists (§13.11, same `a`, `b`, `x̃'`, `u'`), on the rotated box
(`max(lr², hr²) + max(li², hi²) < (a² + b²)·D²`). Every `ω` slice `[ω_{j−1}, ω_j]` with
`ω_j·10000·fhi_d > 2·31415·fhi_n` (its upper end above `2·3.1415·fhi < 2π·fhi`; `Real.pi_gt_d4`)
and every `μ` slice must pass below 1, else failure `xover-tail`. Every `ω ≥ 2π·fhi` lies in such
a slice or in the `μ` range, so `‖T‖ < 1` there. A below-1 slice passes the PM verdict by its
first branch. The producer puts a breakpoint at `⌊2·3.1415·fhi⌋` so the slice ending there is
not a tail slice.

Certificate text: `NC5` unchanged (the tail rule and `degOk` read no certificate data). The spec
data `fhi`, `θ`, `us` are module definitions (`xSpec`), next to `pmSpec` (with `t = xover_t(θ)`).

Measured (Python reference, 2026-12-10, the shipped `Miller2UnityPmCox` certificate, 128 leaves,
7,054 slices, unchanged): every leaf's below-1 tail starts in its `ω` list; the largest tail start
2.143e8 rad/s gives `fhi = 34.2 MHz` (rounded up from 34.10 MHz) with no extra slice or split.
Float crossover (S2, 2,000 samples, corners included): 15.90 to 27.90 MHz. The producer with the
tail rule (`freq_search.pm_leaf_slices`, breakpoint at `⌊2·3.1415·fhi⌋`, 30°, 4 jobs): `fhi` =
34.2 MHz 128 leaves (22 splits, as the shipped module), 5,856 `ω` + 1,408 `μ` slices (+210 `ω`),
26 s; 30 MHz 224 leaves (118 splits), 9,174 + 2,464 slices, 83 s; 28.5 MHz 1,106 leaves (1,000
splits), 37,802 + 12,166 slices, 191 s.

Module (kind `pmx2`, `prove.lean_pmx_body`; audit `scripts/check_cert_axioms.py`): definitions
`netlist`, `ranges`, `spec`, `gainSpec`, `ugfSpec`, `pmSpec` (`t` raised by `xover_t`), `xSpec`
(`⟨fhi, θ, us⟩`), `pcert` (`NC5`); `xchecked : checkPMXCert netlist ranges spec gainSpec pmSpec
xSpec pcert = true` (`native_decide`); `pmx : (∃ p, p.In ranges) ∧ ∀ p, p.In ranges → ∃ v, …
MeetsGain ∧ MeetsUGF2 (ugfSpec.f) ∧ MeetsXover2 (ugfSpec.f) (xSpec.fhi) ∧ MeetsPMDeg2 xSpec.deg`
by `NetSound.checkPMXCert_sound`. Cross-checks: sampling (`ugfcheck.sample_xover_against_lean`:
|T| < 1 on a grid from fhi to 100·fhi, the first float crossing in [f, fhi], |arg(−T)| ≥ θ° where
|T| ≥ 1) and ngspice (`spice_xover_against_lean`: `.ac` of the gate-break deck to 100·fhi, |T| < 1
at every row at or above fhi, |T| ≥ 1 below f, within 1e-5 of the float T). Module:
`Miller2UnityXoverCox` from `miller2_unity_xover_cox.toml` (fhi 34.2 MHz, θ = 30°); both
cross-checks run on it in `scripts/acceptance.sh` (kind `pmx2` is in its cross-check list). Lean
soundness: `NetSound.checkPMXCert_sound`; the module's axioms are audited
(`scripts/check_cert_axioms.py`).

Not claimed (also in every `pmx2` module docstring): closed-loop stability (no encirclement count;
the poles of the broken loop, zeros of `det(J' + sC)` in the right half-plane, are not checked);
gain margin; uniqueness of the crossing; `ω = ∞` itself; other loops and break points (`T` is the
gate-break return ratio, not Bode's); `|arg(−T)|` is unsigned (a lag past 180° counts as positive);
the bracket's width depends on the chosen `fhi`; capacitances are the Meyer box and overlaps only
(no junction capacitance: relative to a full device model the effect of the omitted
capacitances is unknown in sign); the DC model's limits (§5) carry over.

## 14. All DC states

Status: normative (v1 §14.1–§14.13, v2 §14.14, v3 §14.15, confinement §14.16). v1 Lean contract: `AnalogLean/Net/StatesLeaf.lean` (`StatesLeafSem`,
`allStates_of_check`), with `States.lean` (`Net.AllStates`), `Excl.lean`, `Mono.lean`,
`Slope.lean`, `SlopeNet.lean`, `SlopeHull.lean` (`unique_of_netlist2`, per-terminal hull slopes
`termSlope2_mos_n`/`_p`). Checker soundness: `AnalogLean/Net/Sound/States.lean`
(`NetSound.States.checkStates_sound`, `checkSCert_sound`). v2 (§14.14) Lean contract:
`AnalogLean/Net/StatesLeaf2.lean` (`Net.StatesLeaf.StatesLeafSem2`, `allStates_of_leaves2`),
`AnalogLean/Net/SlopeFix.lean` (`Net.SlopeFix.existsUnique_of_netlist2`, unique fixed point in a
box); v2 checker soundness: `AnalogLean/Net/Sound/States2.lean`
(`NetSound.States.checkStates2_sound`, `checkSCert2_sound`). Python reference `gen/net/states.py`
(integers), producer `gen/net/states_search.py` (floats, untrusted). Only the `AllStates` statement
without "off" leaves is specified here.

### 14.1 What a passing check means

`Net.AllStates N R B W` (`States.lean`): the windows `W` are pairwise apart and inside the search
box `B`, the ranges are non-empty, `B` is non-empty, and for every parameter point `p` in the
ranges every DC solution with node voltages in `B` lies in one of the windows and every window
holds exactly one DC solution. Nothing is claimed outside `B`.

### 14.2 Inputs

- Netlist and ranges as in §4.1–§4.2, without `[solve]`, `[spec.gain]`, `[spec.ugf]`.
- `[states]` in the ranges file (`gen/net/ranges.py`):
  ```
  [states]
  box = [lo, hi]                       # every free node; or a table { X = [lo, hi], ... }
  windows = [ { X = [lo, hi], Y = [lo, hi] }, ... ]   # one table per state, every free node
  ```
  Numbers are exact rationals (§4.2). Each end must be exact at `D` (`v·D` an integer; §14.3
  item 7); the fixed values `B_i = [BL_i, BH_i]`, `W_k,i = [WL_k,i, WH_k,i]` are `v·D`. A table
  must name exactly the free nodes of the netlist (§14.3 item 7).
- No spec and no claim: the states theorem states existence and uniqueness per window and the
  cover, not `MeetsSpec`. `[spec]` (margin, d_min, triode_by_design) is ignored. Every DC leaf
  below is checked by §6 with the fixed minimal spec `S_min`: `margin = 0`, `d_min = 0`, every
  MOS triode by design (no §6.7 entry is checked), window of node `i` = `[BL_i, BH_i]` (the
  search box, as rationals), isolation radius 0 (§6.8 then checks only that the tube bounds lie
  in `B`). One value for all states (Lean `States.minSpec N B`; Python: no headroom specs,
  `Claim(windows = B, isolation = 0)`).
  Caveat: window `= B` can reject a leaf whose tube forms round past the box edge
  (a DC record near the edge of `B`). This costs completeness only, never soundness.

### 14.3 Structure checks (before any leaf; failure `structure`)

Every item is normative and performed by the check itself (`states.statement` in the reference,
`structOk` in `NetCheck/States.lean`), not by a loader; in this order:

1. Ranges well formed (`rangesOk`): every parameter range has `lo ≤ hi` (exact rationals); the
   number of external parameters is the number of sources plus ranged `λ0` (the reference builds
   the parameter list from them, so this half holds by construction there).
2. Every MOS (`mosOk`): `l > 0`, `W/L > 0`, bulk not a free node (ground or a rail;
   `SlopeNet.BulkFixed`).
3. `T0 > 0` and exact at `D` (`t0Ok`).
4. Rails: every V source runs from a node that is not ground to ground, and no two drive the same
   node (Lean: `rails.length = r`, one rail per rail index).
5. Every resistor has conductance `g > 0`.
6. For both polarities: `mucox_lo ≥ 0`, `eta_lo ≥ 0`; `λ0 ≥ 0` (constant) or its range's
   `lo ≥ 0` (ranged).
7. The box has `n` entries, every window has `n` entries, and every end of the box and of every
   window is exact at `D`. (A `[states]` table names nodes; the reference maps it to node order,
   and a table that does not name exactly the free nodes fails here.)
8. `BL_i ≤ BH_i` for every free node `i`.
9. Every window inside `B`: `BL_i ≤ WL_k,i ≤ WH_k,i ≤ BH_i`.
10. Windows pairwise apart: for every `a < b` some node `i` with `WH_a,i < WL_b,i` or
    `WH_b,i < WL_a,i` (strict).

Per parameter leaf (§14.10, failure `structure`, before the records), in this order:

11. `0 < T_lo` and the θ certificate holds (`thetaCertOk`, §5.2) for the leaf's θ bounds.
12. The leaf has `K` state records.
13. `kL ≥ 0`, `lL ≥ 0`, `eL ≥ 0` for every MOS (§14.5; `devsOk`, the hypotheses of the
    `HullOK`, `AnalogLean/Net/SlopeHull.lean`; implied by item 6, checked anyway).

No error escapes the reference: an input it cannot evaluate (for instance θ bounds that cannot
be formed) is a `structure` rejection, as it is a `false` in Lean.

### 14.4 Certificate

A parameter tree exactly as §7 (splits of parameter `j` at an integer strictly inside the
box, closed halves). Each leaf carries, for every window `k` in order (`K = len(W)` records):

- a §4.3 DC leaf `(c0, S, C, w, regions)` (`L_k`), checked by §6 on the leaf's parameter box;
- `wide_k`: `n` integers (the half-widths `w_k` of `StatesLeafSem`);

and one node tree over `B`: a node is `split(i, c)` (free node `i`, integer `c`) with children
`lo` (`y_i ≤ c`) and `hi` (`c ≤ y_i`), or a leaf tag `excl(i)` (free node `i`) or `inside(k)`.
A split requires `lo_i ≤ c ≤ hi_i` of the current box (non-strict, as `Excl.XTree.Holds`); the
children are `[lo_i, c]` and `[c, hi_i]`.

### 14.5 Per parameter leaf: numbers shared by all checks

All values are integers at scale `D` (§2) unless stated. Parameter box `[pL_j, pH_j]` from the
tree; `p0_j = (pL_j + pH_j) // 2` (§5.2).

- θ: `(thL, thH) = theta_bounds(T_lo, T_hi, T0)` (§5.2); `θm = (thL + thH) // 2`.
- `KΔ_pol = [KL, KH]`: with `κ = (kn, kd)`, `a = kn·(T_lo − T0)`, `b = kn·(T_hi − T0)`:
  `KL = floor_div(min(a, b), kd)`, `KH = ceil_div(max(a, b), kd)` (bounds `κ·(T − T0)`).
- Per MOS (polarity `pol`, `W/L = (wn, wd)`, `L = (ln, ld)`):
  `kL = floor_div(mucox_lo·wn·thL, wd·D)`, `kH = ceil_div(mucox_hi·wn·thH, wd·D)` (bounds `kT`);
  `λ`: constant `λ0 = (an, ad)`: `lL = floor_div(an·ld·D, ad·ln)`, `lH = ceil_div(an·ld·D,
  ad·ln)`; ranged (parameter `Λ`): `lL = floor_div(ΛL·ld, ln)`, `lH = ceil_div(ΛH·ld, ln)`;
  `eta = [eL, eH]`, `vt0 = [tL, tH]` from the parameter box.
- Terminal value intervals of a node on a box `Y` (free-node intervals `[YL_i, YH_i]`): free
  node `i`: `[YL_i, YH_i]`; ground: `[0, 0]`; rail of a ranged V source: its parameter interval;
  rail of a constant V source `(vn, vd)`: `[floor_div(vn·D, vd), ceil_div(vn·D, vd)]`.
- NMOS-normalised terminal intervals `d, g, s, b` of a MOS: the terminal value intervals for an
  NMOS; for a PMOS each interval negated (`[−hi, −lo]`).
- Centre hull of `L_k` (`LeafCert.centre`): with `ΔL_j = pL_j − p0_j`, `ΔH_j = pH_j − p0_j`,
  `tL = thL − θm`, `tH = thH − θm`, per node `i`:
  `num_lo = c0_i·D + Σ_j min(S_ij·ΔL_j, S_ij·ΔH_j) + min(Sθ_i·tL, Sθ_i·tH)`, `num_hi` with
  `max` (scale `D²`, `Sθ` = column `m` of `S`); `cmin_i = floor_div(num_lo, D)`,
  `cmax_i = ceil_div(num_hi, D)`.

### 14.6 Overdrive bounds and the corner current (normative order)

For an NMOS-normalised device with `g = [gL, gH]`, `b = [bL, bH]`, `vt0 = [tL, tH]`,
`eta = [eL, eH]`, `KΔ = [KL, KH]` and a source value `v` (an integer):

- `ηu(v)`: `u = [v − bH, v − bL]`; the four products `eL·uL, eL·uH, eH·uL, eH·uH` (scale `D²`);
  `ηlo = floor_div(min, D)`, `ηhi = ceil_div(max, D)`.
- `ovUp(v) = gH − v − tL + KH − ηlo(v)` (an upper bound of `vg − v − vt(v − vb)` over the box),
  `ovDn(v) = gL − v − tH + KL − ηhi(v)` (a lower bound).
- `core_up(k, d, x, λ)`, `core_dn` (`x ≥ 0`; all integers): `0` if `d ≤ 0`; if `x < d`:
  `num = k·(2·d·x − x²)·(D² + λ·x)`; else `num = k·d²·(D² + λ·x)`; result
  `ceil_div(num, 2·D⁴)` (up) or `floor_div(num, 2·D⁴)` (dn).
- Upper bound (`Mono.cornerHi`), at the node corner `(dH, sL)`:
  `sL ≤ dH`: `hi = core_up(kH, ovUp(sL), dH − sL, lH)`;
  else `hi = −core_dn(kL, ovDn(dH), sL − dH, lL)`.
- Lower bound (`Mono.cornerLo`), at `(dL, sH)`:
  `sH ≤ dL`: `lo = core_dn(kL, ovDn(sH), dL − sH, lL)`;
  else `lo = −core_up(kH, ovUp(dL), sH − dL, lH)`.
- Drain current interval: NMOS `[lo, hi]`; PMOS `[−hi, −lo]` (computed on the negated box).

The orientation is fixed by the node corner first; the gate end follows from it (forward: the
upper bound takes `gH`, reverse: `gL`), as `Mono.chanCur_le_corner`/`_ge_corner` require.

### 14.7 Tag `excl(i)` on a node box `Y`

Row `i` interval, sum over elements in netlist order (exact integer sums):
- MOS with drain current interval `[lo, hi]`: drain on `i` and source not on `i`: `+[lo, hi]`;
  source on `i` and drain not on `i`: `−[hi, lo]` i.e. `[−hi, −lo]`; both on `i`: `[0, 0]`.
- Resistor `a, b`, `G = (gn, gd)`: `cur = [floor_div(gn·(aL − bH), gd), ceil_div(gn·(aH − bL),
  gd)]` from the terminal value intervals; `+cur` if `a = i`, `−cur` if `b = i` (both: 0).
- Current source `a → b`: its parameter interval (ranged) or `[floor_div(vn·D, vd),
  ceil_div(vn·D, vd)]`; `+` at `a`, `−` at `b`.
Pass iff `row_lo > 0` or `row_hi < 0`.

### 14.8 The region of state `k` (per parameter leaf)

With `w = wide_k`, `H = [cmin − w, cmax + w]` per node:

1. `w_i > 0` and `L_k.w_i ≤ w_i` for every `i` (existence: the DC solution of `L_k` lies in the
   region).
2. Window: `WL_k,i ≤ cmin_i − w_i` and `cmax_i + w_i ≤ WH_k,i` for every `i`.
3. Per MOS, per-terminal slope intervals `(pd, pg, ps)` on the NMOS-normalised intervals
   `d, g, s, b` of `H` (reference `states.mvt_slopes`), from
   `core(k, a, x, λ) = k/2·(1 + λx)·(pos(a)² − pos(a − x)²)`, `pos(u) = max(u, 0)`. Using
   `ovUp`, `ovDn`, `ηlo`, `ηhi` of §14.6, `vt0 = [tL, tH]`, `KΔ = [KL, KH]`, `η = [eL, eH]`:
   - `G(xL, xH, aL, aH, cL, cH)`: `mL = pos(min(aL, xL))`, `mH = pos(min(aH, xH))`,
     `qL = pos(cL)`, `qH = pos(cH)`;
     `GmL = floor_div(kL·(D² + lL·xL)·mL, D³)`, `GmH = ceil_div(kH·(D² + lH·xH)·mH, D³)`;
     `GdL = floor_div(kL·(2·(D² + lL·xL)·qL + lL·mL·(mL + 2·qL)), 2·D³)`,
     `GdH = ceil_div(kH·(2·(D² + lH·xH)·qH + lH·mH·(mH + 2·qH)), 2·D³)`.
   - Forward, possible iff `sL ≤ dH`: `G` with `xL = max(0, dL − sH)`, `xH = dH − sL`,
     `aH = ovUp(sL)`, `aL = ovDn(sH)`, `cH = gH − dL − tL + KH − ηlo(sL)`,
     `cL = gL − dH − tH + KL − ηhi(sH)`. Slopes: drain `[GdL, GdH]`; gate `[GmL, GmH]`;
     source `[−GdH − ceil_div((D + eH)·GmH, D), −GdL − floor_div((D + eL)·GmL, D)]`.
   - Reverse, possible iff `dL ≤ sH`: `G` with `xL = max(0, sL − dH)`, `xH = sH − dL`,
     `aH = ovUp(dL)`, `aL = ovDn(dH)`, `cH = gH − sL − tL + KH − ηlo(dL)`,
     `cL = gL − sH − tH + KL − ηhi(dH)`. Slopes: drain
     `[GdL + floor_div((D + eL)·GmL, D), GdH + ceil_div((D + eH)·GmH, D)]`; gate `[−GmH, −GmL]`;
     source `[−GdH, −GdL]`.
   - Each terminal interval is the hull (min of the lower ends, max of the upper ends) over the
     possible orientations, forward first. PMOS: the same on the negated box, no sign flip.
   - If neither orientation is possible (`sL > dH` and `dL > sH`; only on a malformed `H`, which
     items 1 and 2 with `cmin ≤ cmax` exclude), the region fails: `region-orient` (Lean: `mvt`
     and `slopeElems` return `none`, `regionOk` is `false`). Fail closed, identically on both
     sides.
4. Slope bounds `Slo, Shi` (`n × n`, scale `D`), sums over elements in netlist order:
   MOS with `σ_i = [d = i] − [s = i]`: for each terminal `t ∈ (d, g, s)` (in this order) on free
   node `j`, add `σ_i·[lo_t, hi_t]` to `(Slo_ij, Shi_ij)` (for `σ_i = −1`: `[−hi_t, −lo_t]`).
   Resistor `a, b`, `G = (gn, gd)`: `c = [a = i]·([a = j] − [b = j]) + [b = i]·([b = j] − [a = j])`;
   add `floor_div(c·gn·D, gd)` to `Slo_ij`, `ceil_div(c·gn·D, gd)` to `Shi_ij`. Sources add 0.
   (`[x = j]` is 1 if terminal `x` is free node `j`, else 0.)
5. With `C = L_k.C` (scale `D`): `M_ik = |2·D²·δ_ik − Σ_j C_ij·(Slo_jk + Shi_jk)| +
   Σ_j |C_ij|·(Shi_jk − Slo_jk)` (exact; `M = 2·D²·B`). Pass iff for every `i`:
   `Σ_k M_ik·w_k < 2·D²·w_i`.

### 14.9 Tag `inside(k)` on a node box `Y`

`k < K` and for every node `i`: `cmax_i − w_i ≤ YL_i` and `YH_i ≤ cmin_i + w_i` (`w = wide_k`):
`Y` lies in the region `c_k(p) ± w` for every `p` in the leaf.

### 14.10 The leaf and the check

A parameter leaf passes iff §14.3 items 11–13 hold, its `K` records are present, each `L_k`
passes §6 with `S_min` (§14.2) on the leaf's box,
each region passes §14.8, and every node-tree leaf passes its tag (§14.7, §14.9) on its box, the
root box being `B`. The check passes iff §14.3 holds, every parameter split is valid (§7) and
every parameter leaf passes. Failure reasons: `structure`, `split`, `dc` (with the §6 reason),
`region-exist`, `region-window`, `region-orient`, `region-contract`, `xsplit`, `excl`, `inside`.

### 14.11 Certificate text (`NS1`)

```
cert  := "NS1" n m nmos K ptree
ptree := "S" dim cut ptree ptree | "P" rec[K] xtree
rec   := c0[n] S[n·(m+1)] C[n·n] w[n] tag[nmos] wide[n]
xtree := "S" node cut xtree xtree | "E" node | "I" k
```
Tokens and numbers as §8.1 (tags `0` cutoff, `1` triode, `2` sat; `node`, `k`, `dim` without a
sign). The 200-split limit applies per path of the parameter tree, and separately per path of each
node tree; it restarts at every parameter leaf. The windows and the box are not in the text: they
are part of the statement (Lean values from the ranges).

`n`, `m`, `nmos` and `K` are not compared with the netlist by the parser. A mismatch fails later:
`n`, `m` or `nmos` through the §6 structure check of every DC record (shapes of `c0`, `S`, `C`,
`w` and the tag count) and the length of `wide` (`= n`); `K` through the record count
(`= len(W)`) of every parameter leaf. With `K = len(W) = 0` (no windows) a leaf has no records
and none of the §6 checks runs; then a wrong `n`, `m` or `nmos` is not detected, and need not be:
the leaf's claim is only its node tree, read against the statement's `n`.

### 14.12 Mapping to `StatesLeafSem` (for the Lean side)

- `(∀ k, LeafSem N S_min …)`: §6 on each `L_k` with `S_min` (`checkLeaf_sound` unchanged;
  `Sp = States.minSpec N B`). `(L k).w ≤ w k`: §14.8 item 1.
- Uniqueness: `SlopeHull.unique_of_netlist2` with `c = centre(p)`, `Hlo = cmin − w`,
  `Hhi = cmax + w` (so `hH` holds), the per-terminal intervals of §14.8 item 3 (`DevOK2` from
  `SlopeHull.termSlope2_mos_n`/`_p` for each MOS), `Slo/Shi` of §14.8 item 4 scaled by `1/D`
  (the resistor entries are rounded outward, so they enclose `SlopeHull.sLo2/sHi2`; the lemma takes
  any wider intervals), `Bm = M/(2·D²)`, `q = max_i (Bm·w)_i / w_i < 1`.
- Window clause: §14.8 item 2 with `cmin ≤ centre(p) ≤ cmax`.
- Tree: `XTree.Holds` with `TagOK`: `excl` by §14.7 (`Excl.residual_le`, `le_residual`,
  `Mono.mosDrainCur_*_corner`, and fixed-point rounding lemmas for `core_up/dn` and `ηu`);
  `inside` by §14.9.
- Structure (§14.3 numbering): items 8, 9 and 10 are `AllStates` clauses 4, 2 and 1; clause 3
  (non-empty ranges) comes from item 1 by `checkCover_nonempty`'s argument on the parameter
  tree; items 2, 6, 11 and 13 are hypotheses of the corner, slope (`HullOK`) and θ lemmas;
  items 3–5, 7 and 12 are well-formedness facts the proof extracts. A node-tree split must name
  a free node (`node < n`, else the leaf fails; `xsplit` in the reference).
- Not needed (an early prototype required it): no condition `r ≥ 2·motion + w`. Containment
  of the DC solution in the region is `L_k.w ≤ wide_k` around the same centre.

### 14.13 Why per-terminal slopes; measurements (2026-12-10)

**The global-L rule is not used.** An earlier rule gave each MOS one global bound
`Lm = Slope.Lsl kH lH eH Dv X` with intervals drain `[0, Lm]`, source `[−Lm, 0]`, gate `[−Lm, Lm]`
(`SlopeNet.unique_of_netlist`; it stays in Lean as an unused fallback). The latch never contracts
with it: on parameter boxes of 1/64 and 1/4096 of the ranges, `max_i (B·w)_i / w_i` is 3.8–4.5 for
the stable states and 6–8 for the saddle, at `w` = 1 mV as at 100 mV. `Lm` is a global bound (about
`k·D` ≈ 4,800 µA/V here) and does not shrink with `w`. The true gate slope of the triode device is
about 64 µA/V, and the diagonal needs a lower bound above 0. Test:
`test_latch_route_b_does_not_contract`.

**Comparison rule.** `states.dhull` (an early prototype's derivative hull: per orientation and
region candidate, the hull of `(gds, gm, −(1 + η)·gm − gds)` by interval arithmetic) closes the
latch as well. It is kept for tests only; it is not in the certificate format.

**Measurement (Python ints, 1 thread).** Latch over the full PVT ranges
(`specs/net/latch.toml`, 3 windows), PASS:

| rule | produce | check | parameter leaves | node-tree nodes | JSON | `NS1` | smallest `wide` (states 0/1/2) |
|---|---|---|---|---|---|---|---|
| §14.8 (`mvt`) | 13.8 s | 2.5 s | 1,024 | 58,624 | 3.1 MB | 1.32 MB | 70 / 70 / 100 mV |
| `dhull` (comparison) | 10.7 s | 2.2 s | 1,024 | 59,296 | 3.1 MB | 1.33 MB | 70 / 70 / 100 mV |

The `wide` values are limited by the windows, not by the contraction.

**Slack** (for the Lean bounds): every terminal interval of §14.8 item 3 widened by
`α·max(|lo|, |hi|)` on each side, producer re-run:

| α | result | leaves | produce |
|---|---|---|---|
| 1% | closes | 1,184 | 16 s |
| 3% | closes | 1,456 | 21 s |
| 10% | closes | 2,880 | 41 s |
| 20–30% | not finished in 50 s | | |
| 100% | fails | | |

### 14.14 States v2: slope existence

Status: normative, alongside v1 (§14.1–§14.13); a module states which version it
was checked with (`NS1`/`checkSCert` or `NS2`/`checkSCert2`). `LatchStates` is proven against v1,
`CmosLatchStates` against v2. Soundness: `NetSound.States.checkSCert2_sound`
(`AnalogLean/Net/Sound/States2.lean`): `checkSCert2 N R B W s = true → Net.AllStates N R
(boxF n B) (winF n W)`, no other hypotheses. Lean contract: `Net.StatesLeaf.StatesLeafSem2` and
`allStates_of_leaves2` (`StatesLeaf2.lean`), `Net.SlopeFix.existsUnique_of_netlist2`
(`SlopeFix.lean`). Python reference `gen/net/states_v2.py` (integers); producer in the same file
(floats, untrusted); tests `gen/tests/net/test_states_v2.py`.

v2 replaces the per-state §6 DC record (and with it the minimal spec of §14.2) by an existence
and uniqueness test built only from §14.6–§14.8 pieces. Everything else is v1's: inputs and the
statement (§14.2), structure (§14.3, items 1–13), per-leaf numbers (§14.5), the corner rule
(§14.6), `excl` (§14.7), the mvt slopes (§14.8 items 3–4), `inside` (§14.9) and both trees.

#### 14.14.1 Record

Per parameter leaf, for every window `k` in order (`K = len(W)` records): `c0` (`n` integers,
scale `D`; the centre, CONSTANT over the leaf), `C` (`n × n` integers, scale `D`) and `wide`
(`n` integers, scale `D`). There is no `S`, tube `w` or region tags. With the notation of §14.5
the centre hull is `cmin = cmax = c0`, and the region box is `H = [c0 − wide, c0 + wide]`.

A state that moves with the parameters (for example `(vdd, 0)`) is not followed by the centre.
Its motion over the leaf enters the residual bound of item 4, and the producer splits the
leaf. An affine centre would need a correlated residual enclosure (affine forms); with the
interval enclosure below it measured worse (§14.14.7).

#### 14.14.2 Residual at the centre

`[Flo_j, Fhi_j]` is the §14.7 row interval of row `j` on the thin node box `Y = [c0, c0]`. It
encloses `F_j(c0, p)` for every `p` in the leaf, for both orientations of every MOS, with no
region guard (§14.6). Then, exactly (scale `D²`):
`u_i = Σ_j max(C_ij·Flo_j, C_ij·Fhi_j)`, `l_i = Σ_j min(C_ij·Flo_j, C_ij·Fhi_j)`,
`R_i = max(|u_i|, |l_i|)`.

#### 14.14.3 The state test (in this order; failure names)

1. `wide_i > 0` for every `i` (`region-exist`).
2. Window: `WL_k,i ≤ c0_i − wide_i` and `c0_i + wide_i ≤ WH_k,i` (`region-window`).
3. Slopes `[Slo, Shi]` on `H` by §14.8 items 3–4 (`region-orient` if a MOS has no orientation;
   unreachable when item 1 holds, kept for fail-closed parity).
4. `M` of §14.8 item 5 with `C`. Contraction: `Σ_k M_ik·wide_k < 2·D²·wide_i` for every `i`
   (`region-contract`). Self-map: `2·D·R_i + Σ_k M_ik·wide_k ≤ 2·D²·wide_i` for every `i`
   (`region-selfmap`).

The only rounding is that of the row intervals (outward, §14.6–§14.7) and of the slope
intervals (outward, §14.8). Everything else is exact.

#### 14.14.4 Meaning (what the soundness proof shows)

For `p` in the leaf, let `c = c0/D`, `w = wide/D`, `C' = C/D`, `Bm = M/(2·D²)` and
`T_p(x) = x − C'·F(x, p)`, with `F` the residual of `IsDCSolution` (µA).

- For `x, y ∈ H`, `F(x) − F(y) = S·(x − y)` with `S ∈ [Slo, Shi]/D` (mvt enclosure), so
  `|T_p x − T_p y| ≤ Bm·|x − y|` entrywise (mid/radius split).
- Item 4 (contraction) gives `q = max_i (Bm·w)_i/w_i < 1`. In the norm `max_i |v_i|/w_i`,
  `T_p` is a `q`-contraction on the box `H`.
- Item 4 (self-map) with `F(c, p) ∈ [Flo, Fhi]/D` gives `|T_p c − c| + Bm·w ≤ w`, so `T_p` maps
  `H` into itself.
- Banach then gives a unique fixed point in `H`. `C'` is non-singular (`‖I − C'·S‖ < 1`), so
  fixed points of `T_p` are exactly the zeros of `F(·, p)`.
- Result: for every `p` in the leaf, `H` holds exactly one DC solution. Together with item 2
  this gives the parts of `StatesLeafSem2` (existence and uniqueness in `c0 ± wide`, window
  containment); it has no `LeafSem` part. The node tree is unchanged, with `inside(k)` read
  against `cmin = cmax = c0`.

In Lean: the abstract lemma (Banach on a closed box with an entrywise Lipschitz matrix, the
contraction and self-map conditions above) and its netlist instance are
`Net.SlopeFix.existsUnique_of_netlist2`; the leaf meaning is `StatesLeafSem2` with
`allStates_of_leaves2`; the stage lemmas are in `Sound/States2.lean` (`stage2` from
`contractOk`, `residualBound` and `selfmapOk`). Reused from v1: the mvt enclosure (`SlopeHull`),
the row-interval enclosure (`Excl`), the `M` bound, the node tree and the parameter tree. Not
used by v2: `LeafSem`, `checkLeaf`, the minimal spec.

#### 14.14.5 The leaf and the check

A parameter leaf passes iff §14.3 items 11–13 hold, its `K` records have the shape of
§14.14.1 (else `structure`), every state passes §14.14.3, and the node tree passes as in v1. The
check passes iff §14.3 items 1–10 hold, every parameter split is valid (§7) and every leaf
passes. Failure names: `structure`, `split`, `region-exist`, `region-window`, `region-orient`,
`region-contract`, `region-selfmap`, `xsplit`, `excl`, `inside`. No error escapes the
reference.

#### 14.14.6 Certificate text (`NS2`)

```
cert  := "NS2" n m K ptree
ptree := "S" dim cut ptree ptree | "P" rec[K] xtree
rec   := c0[n] C[n·n] wide[n]
xtree := "S" node cut xtree xtree | "E" node | "I" k
```

Tokens, numbers, the split limits and the header rules are as §14.11 (there is no `nmos`). A
mismatch of `n` fails through the record shapes and the length checks of every state, and `K`
through the record count. The header's `m` is parsed (a natural number) and not checked: no v2
record depends on the parameter count, so a wrong `m` changes nothing.

#### 14.14.7 Measurements (Python reference, 2026-12-10; floats are not proofs)

Full PVT ranges, constant centre:

| circuit | v1 (§6 record + minimal spec) | v2 |
|---|---|---|
| resistor latch (`latch`) | 1,024 leaves, 58,624 node-tree nodes, 1,323,790 B (NS1); times of another run in §14.13 | 129 leaves, 3,973 nodes, 78,802 B (NS2), produce 3.1 s, check 0.03 s |
| CMOS latch (`cmos_latch`) | does not close: the conducting device of a stable state sits at vds = 0, and no §6 record can hold it (strict guard) | 607 leaves, 18,817 nodes, 348,954 B, produce 23.3 s, check 0.18 s |
| CMOS latch, ranged λ0 (n [0.06, 0.10], p [0.08, 0.12]) | — | 2,007 leaves, 62,217 nodes, 1,152,929 B, produce 96 s, check 0.6 s |
| one-state diode | closes | 2 leaves, 197 B |

An affine centre (`S` from the float sensitivities) with the interval residual of §14.14.2
did not close the CMOS latch in 220 s.

#### 14.14.8 Conformance vectors (`vectors.py states2`)

Lean names follow v1 where a stage is shared. New stages:
- `residualBound`: per state, `R` on a parameter leaf.
- `selfmapOk`: the integer test.
- `stateOk2`: the four items, as true and false.
- `checkSLeaf2`: true, plus each failure.
- `checkStates2` / `checkSCert2`: whole certificates.

Circuits: the resistor latch and the CMOS latch (narrowed ranges, as `test_states_v2.py`, so
that `native_decide` stays small), and the one-state diode. Tampers, one per failure name:
- the record count and shape;
- `wide = 0`;
- `wide` past the window;
- `C = 0`;
- `wide` below the residual;
- a moved `c0`;
- a node-tree leaf;
- `inside` of no state;
- a cut outside the box;
- a parameter cut at the box end.

Parser (each rejected by `parseSCert2`): a text with the `NS1` magic, a trailing token, a
truncated text, 201 node-tree splits, node index `n`. Shared
v1 stages (row intervals, mvt slopes, `M`, `contractOk`, the node tree) keep their v1 vectors.

#### 14.14.9 States v2 over `level1bd`

The record `NetCheck.Dev.level1bdS : DevCheckS` (`nq = 2`, `NetCheck/Dev/Level1BDStates.lean`)
for the model `Net.Dev.Level1BD.model` (§5.4). Everything outside the device functions is §14.14
unchanged (`checkSCert2G`). Notation as §14.5–§14.8; all integers at scale `D`. Python reference
`gen/net/states_bd.py` (the model module's `STATES_V2`); vectors `NetCheckTests/States2BD.lean`
(`vectors.py states2bd`). Soundness: `NetSound.BDStates.level1bdContractS : ContractS
Net.Dev.Level1BD.model level1bdS` (`AnalogLean/Net/Dev/Level1BDStates.lean`), so
`checkSCert2G_soundM` gives `Net.AllStatesM Net.Dev.Level1BD.model …` with no other hypotheses.

Leaf numbers per MOS: `k`, `λ`, `vt0 = [tL, tH]`, `η = [eL, eH]`, `KΔ = [KL, KH]` as §14.5, and
`m = [mL, mH]`, `σ = [σL, σH]` from the netlist's model parameters (constant `(n, d)`:
`[floor_div(n·D, d), ceil_div(n·D, d)]`; ranged: the parameter's box interval). `ok` (§14.3
item 6): `kL ≥ 0`, `lL ≥ 0`, `eL ≥ 0`, `σL ≥ 0`, `mL ≥ D`. A missing model parameter reads `m = 0`,
`σ = 0` (as the model's `bind`), so `ok` fails.

With `x = vds ≥ 0` (labelled orientation), `a = vgs − vt0 + κ(T − T0) − η·vsb + σ·x` (the
overdrive with DIBL) and `pos(u) = max(u, 0)`, the current is
`I = k/(2m)·(1 + λx)·(pos(a)² − pos(a − m·x)²)` (equal to the model's three branches for `m > 0`).
It is increasing in `vd`, `vg`, `vb` and decreasing in `vs`, `m` under `ok`.

- `σx_up(x) = ceil_div(σH·x, D)`, `σx_dn(x) = floor_div(σL·x, D)` (`x ≥ 0`).
- `ovUp(v, x) = gH − v − tL + KH − ηlo(v) + σx_up(x)`, `ovDn(v, x) = gL − v − tH + KL − ηhi(v) +
  σx_dn(x)`.
- `core_up(k, a, x, λ, m)`, `core_dn` (`x ≥ 0`): `0` if `a ≤ 0`; if `m·x < a·D`:
  `num = k·(2·a·x·D − m·x²)·(D² + λ·x)`, result `ceil_div(num, 2·D⁵)` (up) / `floor_div` (dn);
  else `num = k·a²·(D² + λ·x)`, result `ceil_div(num, 2·m·D³)` / `floor_div`.
- Corner: `sL ≤ dH`: `hi = core_up(kH, ovUp(sL, dH − sL), dH − sL, lH, mL)`; else
  `hi = −core_dn(kL, ovDn(dH, sL − dH), sL − dH, lL, mH)`. `sH ≤ dL`:
  `lo = core_dn(kL, ovDn(sH, dL − sH), dL − sH, lL, mH)`; else
  `lo = −core_up(kH, ovUp(dL, sH − dL), sH − dL, lH, mL)`.
- Slopes, forward (possible iff `sL ≤ dH`): `xL = max(0, dL − sH)`, `xH = dH − sL`,
  `aH = ovUp(sL, xH)`, `aL = ovDn(sH, xL)`; the drain-side overdrive `c = a − m·x`:
  `c = vg − vd − vt0 + κ(T − T0) − η·vsb + (1 + σ − m)·x`; with the four products `P` of
  `[D + σL − mH, D + σH − mL]` and `[xL, xH]`:
  `cH = gH − dL − tL + KH − ηlo(sL) + ceil_div(max P, D)`,
  `cL = gL − dH − tH + KL − ηhi(sH) + floor_div(min P, D)` (at `m = D`, `σ = 0` this is §14.8's
  `c`); `ML = pos(min(aL, floor_div(mL·xL, D)))`,
  `MH = pos(min(aH, ceil_div(mH·xH, D)))`, `qL = pos(cL)`, `qH = pos(cH)`;
  `GmL = floor_div(kL·(D² + lL·xL)·pos(min(floor_div(aL·D, mH), xL)), D³)`,
  `GmH = ceil_div(kH·(D² + lH·xH)·pos(min(ceil_div(aH·D, mL), xH)), D³)`;
  `GxL = floor_div(kL·(2·(D² + lL·xL)·qL·mH + lL·ML·(ML + 2·qL)·D), 2·mH·D³)`,
  `GxH = ceil_div(kH·(2·(D² + lH·xH)·qH·mL + lH·MH·(MH + 2·qH)·D), 2·mL·D³)`;
  drain `[GxL + floor_div(σL·GmL, D), GxH + ceil_div(σH·GmH, D)]` (= `[GdL, GdH]`); gate
  `[GmL, GmH]`; source `[−GdH − ceil_div((D + eH)·GmH, D), −GdL − floor_div((D + eL)·GmL, D)]`.
- Reverse (possible iff `dL ≤ sH`): the same with the roles of `d` and `s` exchanged
  (`xL = max(0, sL − dH)`, `xH = sH − dL`, overdrive from `dL`/`dH`), and the slopes mapped as in
  §14.8 item 3 (drain `[GdL + floor_div((D + eL)·GmL, D), GdH + ceil_div((D + eH)·GmH, D)]`,
  gate `[−GmH, −GmL]`, source `[−GdH, −GdL]`).
- Hull over the possible orientations, forward first; `none` if neither.

At `m = [D, D]`, `σ = [0, 0]` these are §14.6 and §14.8 item 3 bit for bit (vectors). The proof:
the law is `Mono.core` at `k/m`, `a`, `m·x`, `λ/m` (`Net.Dev.Level1BD.id_eq_law`,
`AnalogLean/Net/Dev/Level1BDLaw.lean`), monotone in `k`, `λ`, `a`, `x` and anti-monotone in `m`
(`law_le`, `le_law`), which gives the corner (`bd_in_corner`); its derivative along a terminal is
`a′·gm + x′·gx` (`hasDerivAt_lawP`), bounded per orientation by `bdG_sound`/`orient_sound` and
assembled by the mean value theorem (`bd_termSlope`, with `SlopeHull.slope_split`).

#### 14.14.10 States v2 over `level1lin`

Same generic chain and module form as §14.14.9 (`checkSCert2G <record>`, `checkSCert2G_soundM
<ContractS>`, `Net.AllStatesM <model>`, audit kind `states2_<model>`); Python functions
`gen/net/states_lin.py` (the model's `STATES_V2`: `KEYS = ("s",)`, `leaf`, `ok`, `corner`,
`mvt_slopes`; `leaf` is an optional hook of `STATES_V2`, called by `LeafNums` after the model
parameters' intervals are set, for leaf numbers that differ from Level1T's).

Record `NetCheck.Dev.level1linS` (`NetCheck/Dev/Level1LinS.lean`; contract
`NetSound.States.level1linContractS`). All values at scale `D`, `pos u = max u 0`, `floor_div`/
`ceil_div` as in §2:
1. Leaf numbers. `s` is the first model parameter (exact: `floor`/`ceil` of `s·D`; ranged: its
   leaf interval). With the four products `p = s_{L,H}·(T_{L,H} − T0)` (scale `D²`):
   `f = (floor_div(D² − max p, D), ceil_div(D² − min p, D))`;
   `k = (floor_div(mucox_lo·wn·fL, wd·D), ceil_div(mucox_hi·wn·fH, wd·D))` (`W/L = (wn, wd)`);
   `λ`, `vt`, `η`, `K` as Level1T's (§14.5). `ok`: `fL, kL, λL, ηL ≥ 0`.
2. Current (`linCorner`). With Level1T's `ovUp`, `ovDn` (§14.6) and `core{Up,Dn}(k, a, x, 0)`
   (λ = 0), and `lam{Up,Dn}(k, l, a, y) = {ceil,floor}_div(k·l·pos a²·pos y, 2·D⁴)`: if `sL ≤ dH`,
   `hi = coreUp(kH, ovUp(g, sL), dH − sL) + lamUp(kH, λH, ovUp(g, sL), dH − sL − ovDn(g, sH))`,
   else `hi = −(coreDn(kL, ovDn(g, dH), sL − dH) + lamDn(kL, λL, ovDn(g, dH), sL − dH −
   ovUp(g, dL)))`; `lo` symmetric (`sH ≤ dL`: `coreDn`/`lamDn` at the forward lower corner, else
   the negated reverse upper corner).
3. Slopes (`linMvt`). Per orientation (forward: source `s`, `x ∈ [pos(dL − sH), dH − sL]`,
   `a ∈ [ovDn(g, sH), ovUp(g, sL)]`, `c = a − x ∈ [gL − dH − vtH + KL − ηu(sH)H, gH − dL − vtL
   + KH − ηu(sL)L]`; reverse with `d` and `s` exchanged): `mL = pos min(aL, xL)`, `mH = pos
   min(aH, xH)`, `sat = (cL ≤ 0)`;
   `gm = (floor_div(2·kL·mL·D² − [sat]·kH·λH·mH², 2·D³), ceil_div(kH·(mH·D² + [sat]·λH·mH·
   pos(−cL)), D³))`; `gds = (floor_div(kL·pos cL, D), ceil_div(kH·(2·D²·pos cH + [sat]·λH·mH²),
   2·D³))`; `(1 + η)·gm` by the four corner products. Forward `(gds, gm, −gds − (1 + η)·gm)`,
   reverse `(gds + (1 + η)·gm, −gm, −gds)` (interval arithmetic); the hull of the possible
   orientations (`sL ≤ dH`, `dL ≤ sH`), none if neither.

The per-terminal slope soundness is proven once for an oriented two-piece law (a triode and a
saturation piece, equal on `x = a`, Level1T's channel): `Net.SlopeSchema.termSlope2_schema`
(`AnalogLean/Net/Dev/SlopeSchema.lean`) gives the hull slopes from bounds on the pieces'
partials over the box; `Level1LinStates.lean` supplies Level1Lin's pieces, partials and bounds.
Vectors: `vectors.py stateslin` (`NetCheckTests/StatesLin.lean`).

### 14.15 States v3: tube uniqueness, form exclusion, tracked node trees

Status: normative. Integer reference check, producer and `NS3` text: `gen/net/states_v3.py` (tests
`gen/tests/net/test_states_v3.py`). Lean checker `NetCheck/Dev/States3.lean`, sharded check
`NetCheck/Dev/States3Shard.lean` (§14.15.8), soundness `NetSound.States.checkSShards3_sound`
(§14.15.9). Module: `BetaMultStartupPdStates` (sharded). v3 runs alongside v1
(§14.1–§14.13) and v2 (§14.14). A module names its version (`NS3` / `checkSCert3`).

**Why.** On the start-up decks, v1 and v2 lose to the interval (uncorrelated) enclosures of §14.7
and §14.8, not to the circuit:
- The residual `C·F(c, p)` over a leaf: §14.7 rows give 22–34× the sampled value (100× on one
  node). §6.5 forms with the affine centre give 0.9 mV against 315 mV at 10 % of every range.
- The contraction ratio: mvt (§14.8) gives `q` = 2.3–8.8, against 0.36–0.48 for the §6 tube
  forms at `w` = 10 mV.
- Single-row exclusion fails near the state, where the rows' zero surfaces are nearly parallel
  (the Schur cancellation ratio at `G` is 8–9 %).
- A box-level "inside" rule that does not follow `c(p)` forces the parameter leaves to be
  smaller than the drift of the state (`P` follows `vdd` by 94 mV).

v3 therefore uses, per state, the §6 DC leaf itself as the uniqueness region. Exclusion uses
the §6 residual forms on node boxes, and the node tree near a state is taken relative to the
state's affine centre. The statement is v1's/v2's (`Net.AllStates N R (boxF n B) (winF n W)`,
unchanged).

#### 14.15.1 Record and certificate

A parameter tree exactly as §7. Each parameter leaf carries:
- for every window `k` (`K = len(W)`): a §4.3 DC leaf `L_k = (c0, S, C, w, regions)` and
  margins `extLo_k`, `extHi_k` (n integers each, scale D; soundness needs no sign), checked
  by §6 with `S_min` (§14.2), exactly as v1's `L_k`; there is no `wide`;
- for every window `k`: a **tracked tree** `T_k` (§14.15.4);
- one **absolute tree** `A` over `B` (§14.15.5).

#### 14.15.2 The state test (per state `k`, in this order; failure names)

1. `L_k` passes §6.2–§6.6 on the leaf's box: region guards, `B`, `ρ`, contraction and
   self-map (`dc`, with the §6 reason). There are no spec or claim stages.
2. Window: with the centre hull `cmin, cmax` of `L_k` (§14.5), `WL_k,i ≤ cmin_i − w_i` and
   `cmax_i + w_i ≤ WH_k,i` for every `i` (`region-window`).

Meaning: `leaf_unique_in_tube` gives, for every `p` in the leaf, exactly one DC solution in
`c_k(p) ± w` (the whole tube, not only `η·w`). Item 2 puts that tube inside window `k` for
every `p`.

#### 14.15.3 Form exclusion of a node box (tags `F` and `K`)

Input: a node box given by a centre `cB` (n integers), a parameter sensitivity matrix `SB`
(n × (m+1) integers; `0` for an absolute box, `L_k.S` for a tracked one), radii `rB` (n
integers > 0), and region tags `tg` (one per MOS, §8.1 numbering). Evaluation:

1. Input forms by §5.3 with `c0 := cB`, `S := SB`, tube terms `(m + 1 + i, rB_i, D)`. The
   arithmetic is the tube pass's (§6.2): affine forms with `rule`, `L0` symbols (δ included),
   plus `nM` aux symbols with `aux` (the residual pass's aux layout, one per MOS). It is not the
   `quad` residual arithmetic of §6.5, which has no δ symbols.
2. §5.4 and §5.5 with tags `tg`, assembling `F` (not `J`).
0. Structure: the box leaf data `(cB, SB, rB, tg)` must pass the §4.3 structure checks used by
   §6 (shapes, `rB_i > 0`, θ certificate, netlist). Otherwise the tag fails
   (`fexcl-structure`). The centre is §4.3's `centre` (θ column of `SB` included). The tags
   below always give `rB_i ≥ 1`, and `[yL, yH] ⊆ [mid − rB, mid + rB]` because the floor gives
   `yH − mid ≥ mid − yL`.
3. Region guards of §6.3 on the `d`, `vds` forms of step 2.

   Union tags (exclusion only), for a device on a region boundary inside the box:
   - `3` = triode|sat (region list [triode, sat]), guards `lo(d) > 0`, `lo(vds) > 0`;
   - `4` = cutoff|sat ([cutoff, sat]), guards `lo(vds) > 0`, `lo(vds − d) > 0`;
   - `5` = any ([cutoff, triode, sat]), guard `lo(vds) > 0`;
   Tag `7` = row-local ([cutoff], no guards, not a union; §14.15.8): the device's current is
   taken as 0, which is allowed only where the row `u` of step 4 is `0` at its drain and source
   nodes. Check (`fexcl-row-local`), after the tag count and before the structure items: for every
   MOS tagged `7`, `u_q = 0` for each of its drain and source that is a free node `q` (rails and
   ground are not checked).
   Guard order: per MOS in netlist order, a single tag's §6.3 guards or a union tag's guards
   (then the diodes' §17.5 guards), all on the device forms of the first combination's pass
   (these do not depend on the tags), all before any row test. Steps 2 and 4 then run once for
   every combination of the union devices' region lists (the first MOS is the outermost loop,
   regions in list order), and the row must pass in every combination. A checker instance
   without the model fact `UnionOK` (below) runs with union tags disallowed: any tag `3`–`5` fails
   the tag (`fexcl-structure`) before the length check. Meaning: with `vds > 0` the true region is cutoff iff `d ≤ 0`, triode iff
   `d > 0 ∧ vds < d`, and sat iff `d > 0 ∧ vds ≥ d`. The guards
   put every point's true region in the listed set. At each point the true residual is then
   one of the combinations' tagged residuals, all enclosed by their forms. At a boundary point the
   current is continuous, so either formula is the true one. The first failure fails the tag
   (`fexcl-region`).
4. Row combination: for a coefficient row `u` (n integers, scale D), accumulate exactly
   `c = Σ_l u_l·F_l.c`, `a[s] = Σ_l u_l·F_l.a[s]`, `g[(s,t)] = Σ_l u_l·F_l.b[(s,t)]` (quadratic
   entries; all zero in the affine arithmetic of step 1), `R = Σ_l |u_l|·F_l.r` (scale D²).
   Let `P+` and `P−` be the sums of the positive and of the negative diagonal entries `g[(s,s)]`,
   and `E = Σ_s |a[s]| + Σ_{s<t} |g[(s,t)]| + R`. Then `lo = c + P− − E`, `hi = c + P+ + E`
   (as `rhoOf`). The row passes iff `lo > 0` or `hi < 0`.
   Tag `F j`: the row `u = D·e_j` (row `j` of `F` alone).
   Tag `K k i`: the row `u = L_k.C[i]`.
   Tag `U u`: the row `u` given in the certificate (n integers). The producer writes a row of the
   float inverse Jacobian at the box. No condition on `u` is needed.
   Otherwise the tag fails (`fexcl`). In the affine arithmetic this is `|c| > Σ_s |a[s]| + R`.
5. Quadratic row test, tags `FQ j`, `KQ …`, `UQ u` (`fexclQOk`): as
   `F`/`K`/`U` (union check, length, structure, guards on the tube pass's device forms, in that
   order), but the `F` pass of each combination runs in the residual pass's quadratic arithmetic
   with all `L0` symbols, the `δ` included, as product symbols (`resAr L0 (L0 + nM)`; inputs with
   the same tube terms; MOS current `j` on aux symbol `L0 + j`). The row is accumulated exactly
   (`rowSumQ`: `c`, `a`, `b` summed with weights `u_l`, `R = Σ|u_l|·r_l`, scale D²) and passes
   iff `lo > 0` or `hi < 0` with item 4's `lo`, `hi`. The `ε·ε`, `ε·δ` and `δ·δ` coefficients
   stay signed and cancel in the row; next to the tube this is what closes the ring the affine
   rows cannot (measured on the `BetaMultStartupPd` cover leaves: 30/30 tracked trees pass with
   the quadratic rows, 0/30 with the affine ones).

Meaning: for every `p` in the leaf and every `x` the box covers (for a tracked box, every
`x = c_k(p) + y` with `y` in the y-box), the guards make the tagged residual equal to the
residual. Then `F_j(x, p) ≠ 0`, or `(C·F(x, p))_i ≠ 0` and hence `F(x, p) ≠ 0`, so no DC
solution lies there.

#### 14.15.4 Tracked tree `T_k` (coordinates `y = x − c_k(p)`)

Root: `RL_i = −w_i − extLo_i − (cmax_i − cmin_i)`, `RH_i = w_i + extHi_i + (cmax_i − cmin_i)`. A node is
`split(i, c)` (as §14.4, on the y-box) or a leaf tag on the y-box `[yL, yH]`:
- `I`: `−w_i ≤ yL_i` and `yH_i ≤ w_i` for every `i` (inside the tube of `L_k`);
- `E j`: §14.7's `excl(j)` on the absolute box `[max(BL_i, cmin_i + yL_i), min(BH_i, cmax_i + yH_i)]`.
  It also passes when that box is empty for some `i` (outside `B` for every `p`);
- `F j tg`, `K i tg`: §14.15.3 with `cB = c0 + (yL + yH) // 2`, `SB = L_k.S`,
  `rB = yH − (yL + yH) // 2` (at least 1). `K` uses `C = L_k.C`.

Meaning: for every `p` in the leaf, every solution `x ∈ B` with `x − c_k(p)` in the root is
either the tube's solution or lies in no tree leaf other than `I`.

#### 14.15.5 Absolute tree `A` (over `B`)

As §14.4's node tree, with tags:
- `D k`: `cmin_i − w_i − extLo_i ≤ YL_i` and `YH_i ≤ cmax_i + w_i + extHi_i` for every `i`
  (`L_k`'s hull widened by `w + extLo` below and `w + extHi` above). Delegated: every `x` there has `x − c_k(p)` in `T_k`'s root, for
  every `p`. Without `ext`, the boxes just outside hull ± w lie within a fraction of a mV of the
  state at other parameter values. Neither absolute rows nor absolute forms can exclude them
  (measured on `beta_mult_startup_pd`).
- `E j`: §14.7.
- `F j tg`, `K k i tg`: §14.15.3 with `cB = (YL + YH) // 2`, `SB = 0`, `rB = YH − cB` (at
  least 1).
- `X c0 S stree`: the leaf box `Z = [YL, YH]` in the coordinates of a **shift record**
  `(c0, S)` (a centre `c_s(p)` as §4.3's `centre`, with no tube and no DC leaf), and its shift
  tree. The record as leaf data is `(c0, S, C = 0, w = 1, regions cutoff)`. It must pass §4.3's
  shape, `w > 0`, θ and netlist items (`fexcl-structure`). `cmin, cmax` is its centre hull
  (§14.5). The shift tree is a node tree on y-boxes with root `[ZL_i − cmax_i, ZH_i − cmin_i]`.
  Its leaves, with `Zy = [max(ZL_i, cmin_i + yL_i), min(ZH_i, cmax_i + yH_i)]`:
  - `O`: `Zy` is empty for some `i`;
  - `E j`: `Zy` empty, or §14.7's `excl(j)` on `Zy`;
  - `F j tg`, `FQ j tg`, `U u tg`, `UQ u tg`: §14.15.3 as in a tracked tree with the shift
    record (`cB = c0 + (yL + yH) // 2`, `SB = S`, `rB` as §14.15.4);
  - `K k i tg`, `KQ k i tg`: `U`/`UQ` with `u = L_k.C[i]`;
  - `D k`: let `d = (c0 − L_k.c0, S − L_k.S)` (entrywise, as a shift record: shape and `w > 0`
    items) with centre hull `dmin, dmax`, and `R` the root of `T_k` (§14.15.4). The leaf passes
    iff `R_i.lo ≤ yL_i + dmin_i` and `yH_i + dmax_i ≤ R_i.hi` for every `i`. Then every
    `x = c_s(p) + y` there has `x − c_k(p) = y + d(p)` in `T_k`'s root, which `T_k` covers.
  Meaning: every solution `x ∈ Z ∩ B` has `x − c_s(p)` in the root, and the shift tree's leaves
  exclude it or hand it to a state's tracked tree. Why: far from a state, the row residuals
  depend mostly on a few thresholds (`n.vt0`, `p.vt0`, `vdd`, `T`). In coordinates that follow
  those, a box excludes what no absolute box does: on `BetaMultStartupPd` cover leaf 1 at
  `(0.50225, 1.04672, 0, 0.03727)`, row `G` encloses `[−269.7, +2.78]` µA absolute and
  `[−14.14, −11.93]` µA shifted.

#### 14.15.6 The leaf and the check

A parameter leaf passes iff §14.3 items 11–13 hold, its `K` records and trees are present, every
state passes §14.15.2, every `T_k` passes, and `A` passes. Evaluation order (it fixes which
failure is named): for `k = 0 … K−1` the tube leaf, its window, then `T_k`; after the last state
`A`; each tree depth-first, lo before hi. The check passes iff §14.3 holds,
every parameter split is valid (§7) and every leaf passes. Failure names: `structure`,
`split`, `dc`, `region-window`, `xsplit`, `excl`, `inside`, `fexcl-structure`, `fexcl-region`, `fexcl`,
`deleg`.

The 200-split limit applies per path of each node tree.

#### 14.15.7 Certificate text (`NS3`)

```
cert  := "NS3" n m nmos K ptree
ptree := "S" dim cut ptree ptree | "P" rec[K] ttree[K] atree
rec   := c0[n] S[n·(m+1)] C[n·n] w[n] tag[nmos] extLo[n] extHi[n]
ttree := "S" node cut ttree ttree | "I" | "E" node | "F" node xtag[nmos] | "K" node xtag[nmos]
       | "U" u[n] xtag[nmos] | "FQ" node xtag[nmos] | "KQ" node xtag[nmos] | "UQ" u[n] xtag[nmos]
atree := "S" node cut atree atree | "D" k | "E" node | "F" node xtag[nmos] | "K" k node xtag[nmos]
       | "U" u[n] xtag[nmos] | "FQ" node xtag[nmos] | "KQ" k node xtag[nmos] | "UQ" u[n] xtag[nmos]
       | "X" c0[n] S[n·(m+1)] stree
stree := "S" node cut stree stree | "O" | "D" k | "E" node | "F" node xtag[nmos]
       | "K" k node xtag[nmos] | "U" u[n] xtag[nmos] | "FQ" node xtag[nmos]
       | "KQ" k node xtag[nmos] | "UQ" u[n] xtag[nmos]
(xtag: 0–2 as §8.1, 3–5 the union tags, 7 row-local; 6 is not a tag; a record's tags stay 0–2.)
```

Tokens as §8.1. The parser rejects a record tag above 2, an `xtag` of 6 and an `xtag` above 7. A `ttree`'s `K` refers to its own state.

#### 14.15.8 Row-local cutoff (tag `7`) and the sharded check

**Tag `7`.** Needed near `P = vdd` on `beta_mult_startup_pd`'s far region: M4's `vds` changes
sign inside a single y-cell (with `p.vt0` and `T`), so no union tag's `vds > 0` guard holds and
splitting `y` cannot help. Tag `7` evaluates the device as cutoff (current 0) with no guards and
no model fact, and is allowed only for a row `u` with `u_q = 0` at every free node `q` that is the
drain or source of a tag-`7` device (§14.15.3 step 3). Soundness: a MOS's current enters only the
rows of its drain and source nodes, so at every row with `u_l ≠ 0` the tagged residual equals the
true one whatever the device's region, and the row test (§14.15.3 step 4) weighs only those rows:
if `Σ_l u_l·F_l` excludes 0, some row with `u_l ≠ 0` has a non-zero true residual. It does not
need `allowU` (not a union) and adds nothing to `UnionOK`. Other devices' guards and union
combinations are unchanged. Measured (prototype, 2026-12-11; producer tries tag 7 only
after tags 0, 4, 5 fail): `BetaMultStartupPd` cover leaf 1 closes with shifted valley 429 nodes
(absolute valley 7) and shifted far tree 9,651 nodes.

**Sharded check.** For certificates too large for one evaluation, the parameter tree's top part
(the skeleton, splits only) is checked once with the §14.3 items, and every skeleton leaf (a
shard: an `NS3` text whose parameter tree is checked on the shard's box) is checked as its own
fact:
```
skel := "NSS" sk ;  sk := "S" dim cut sk sk | "Z"
```
`checkSShards3 N R B W skel pbs ss` holds iff the skeleton passes §14.3 and its splits (§7) from
the root box, its `Z` leaves' boxes in prefix order equal `pbs`, `len(ss) = len(pbs)`, and shard
`k`'s parameter tree passes §14.15.6 on `pbs[k]`. Shards are produced on their own box: the
tracked roots and the hulls depend on it. Lean: `NetCheck/Dev/States3Shard.lean`
(`checkSShards3G`, join lemmas `JoinStates3.nil`/`cons`/`shards`); soundness
`NetSound.States.checkSShards3G_soundM` / `checkSShards3_sound` (same statement as
`checkSCert3`). A generated module (`cli states3`) proves the length condition as its own lemma,
`lenchecked : (ss_0.length == pboxes.length) = true` by `decide +kernel`, passed to
`JoinStates3.shards` (by `rfl` it exceeds the elaborator's recursion limit at about 500 shards).

#### 14.15.9 Lean proof

Trusted statement: unchanged (`Net.AllStates`, and `AllStatesM` for the generic chain; `boxF`,
`winF`). Proof side only: `AnalogLean/Net/Dev/StatesV3Sound.lean` (form exclusion,
`fexclOk_sound`), `StatesV3Quad.lean` (the quadratic row tests and `UnionOK`),
`StatesV3Leaf.lean` (tracked and absolute trees and the leaf: `tleaf_sound`, `ttree_cover`,
`sleaf_sound`, `aleaf_sound`), `States3ShardSound.lean` (`checkSShards3G_soundM`,
`checkSShards3_sound`).

History: the plan the proof was written from, kept for its reuse notes. Its lemma names are not
the names in the Lean files.

1. `stateOK3_sound`: §14.15.2 ⇒ for `p` in the leaf, `∃! y ∈ tube w, IsDCSolution N p (centre p + y)`,
   and `centre p ± w ⊆ window k`. Reuses `checkLeaf_sound` (`LeafSem`, `Sound/Leaf.lean`),
   `leaf_unique_in_tube` (`Theorems.lean`; uniqueness on the whole tube), and the centre-hull
   bound from v1 (`cmin ≤ centre p ≤ cmax`, used by v1's region and inside lemmas in
   `Sound/States.lean`).
2. `fexcl_sound`: a passing §14.15.3 tag ⇒ `∀ p ∈ leaf, ∀ x ∈ box(p), ¬ IsDCSolution N p x`.
   Reuses:
   - the input enclosure of the tube pass (`InputsOK`, `Sound/Theta.lean`, for `c0 + S·ε + r·δ`), with `c0 := cB`, `w := rB`;
   - `resPass_encl_gen` (`Sound/Assembly.lean`: residual forms enclose `residualTag` for any
     inputs);
   - the guard lemmas of `Sound/Device.lean` / `Region.lean` (guards ⇒ `residualTag = residual`);
   - `Form` bound lemmas (`Sound/Form.lean`), and for `K` the row-combination bound of §6.5 (`rowSumQ_encl`, `rhoOf_sound`,
     `Sound/Matrix.lean`).

   Generic version over `Contract Md Cd`: `resPass_encl_genM` and `guards_ok` (`Dev/Leaf.lean`).
3. `ttree_sound`: the `T_k` cover in y-coordinates. It reuses the node-tree cover of v1
   (`Excl.XTree.Holds`, `Sound/States.lean`) with the box map `y ↦ centre p + y`. `E` uses
   `Excl.residual_le` / `le_residual` on the absolute superset (`centre p ∈ [cmin, cmax]`).
   `I` uses lemma 1's uniqueness.
4. `atree_sound`: v1's node-tree cover over `B`. `D` maps a box inside `[cmin − w, cmax + w]`
   into `T_k`'s root (`|x − centre p| ≤ w + (cmax − cmin)`); `E` as v1; `F`/`K` by lemma 2.
5. `leaf3_sound` ⇒ `StatesLeafSem`-style leaf meaning: every solution in `B` is one of the `K`
   tube solutions, each window holds exactly its own. Reuses `allStates_of_leaves2` (or v1's
   `allStates_of_leaves`) and the parameter-tree cover `Tree.cover`.
6. `checkSCert3_sound`: parser plus cover, as `checkSCert2_sound` (`Sound/States2.lean`).

Planned code in NetCheck (core only):
- a residual pass on boxes (inputs with `rB`: v1's `leafInputs` with `w := rB`);
- the tags `F`/`K`/`D`;
- the tracked root and its superset box;
- the `NS3` parser.

No new arithmetic: everything is §5–§6 forms and §14.7 rows.

Union tags need a fact about the device model, not the checker: `UnionOK Kt` (a structure next to
`Contract`): for each union set and every bias whose real region values satisfy the set's guard
condition, the model current equals the tagged branch current of some tag in the set at that
point (proof per model: cases `d ≤ 0`, `vds < d`, `vds ≥ d`, and agreement of the branches at
`d = 0` and `vds = d`). Instances without it run with union tags disallowed.

#### 14.15.10 Measurements (prototype, floats for producers, reference integers for the tests; 2026-12-10)

A variant of `beta_mult_startup.sp` with M1 W 0.75 and M2 W 3 (not shipped), one state, leaves of fraction f of every
range around the centre:
- the §6 tube passes with `w = 20 mV` up to f = 0.1;
- the node trees (tracked plus absolute) close at f = 0.01 (3,029 nodes).

Per parameter (others at 1e-3), the widest fraction one leaf closes:
| fraction | parameters |
| 1.0 | n.mucox, n.eta, p.mucox, p.eta |
| 0.3 | n.vt0, p.vt0, vdd |
| < 0.1 | T |

What stops wider leaves is the start-up hand-over region (G ≈ 0.5, P ≈ 1.17, X ≈ 0.1 or
1.1). There min `|F|∞` over 120 PVT points is 0.77 µA (float).

Deck `beta_mult_startup_pd.sp` (reference check, floats in the producer):
- nominal ranges (`beta_mult_startup_pd_nom.toml`): one leaf, 2,358 nodes, 28 KB of text;
- the 497 leaves of the full-range DC cover (`BetaMultStartupPd`) used as parameter tree and
  records: no leaf closes. Every failure is in `T_k` just outside the tube (1.0–1.7 w, node G on
  468 leaves); the float solution stays within 0.37 w of the centre, so the region is empty, but
  `(B·w)_i/w_i` reaches 0.9 at 3w on these leaves, and the row bound grows only by about
  `(1 − B)` times the distance. The same records on a box /4 to /8 in every parameter close
  (2,000–10,000 nodes); no subset of parameters suffices.

### 14.16 Confinement of one node

Status: normative. Modules: `BetaMultStartupPdConfine`, `BetaMultStartupPdConfineT8`. Lean checker `NetCheck.checkCCert` / `Dev.checkCCertG` (`NetCheck/Dev/Confine.lean`),
trust anchor `Net.Confined` / `ConfinedM`, soundness `checkCCert_sound` (`AnalogLean/Net/Dev/ConfineSound.lean`); Python
reference, producer and `NCF` text `gen/net/states_confine.py`, statement values
`gen/net/confine.py` (`confine.statement`), generator `cli confine`, vectors
`vectors.py confine` (`gen/net/pyref_gen/confine_vectors.py`).

**Statement.** For every parameter point of the ranges, every DC solution in the search box `B`
lies in the region `Rg ⊆ B`. No existence or uniqueness inside `Rg` is claimed (the operating point
is the DC module's theorem). Ranges file: `[confine] box = [lo, hi]` (every node) or a per-node
table, and `region = { <node> = [lo, hi], ... }` listing the confined nodes; every other node takes
its box interval. `Rg` must be exact at scale D, of length n, inside `B`, `lo ≤ hi` at every node and
different from `B` at some node (`confRgOk`).

**Certificate.** A parameter tree (§7 splits, as §14.15) whose leaves each carry one node tree over
`B`. Leaves: `R` (the box lies in `Rg`: `RgL_i ≤ YL_i` and `YH_i ≤ RgH_i` at every node) and the
§14.15 absolute-tree exclusion leaves `E j`, `F j tg`, `U u tg`, `FQ j tg`, `UQ u tg` (box data
`absLb`: centre `mid`, `S = 0`, radii `rB`; union tags 3–5 under `allowU`). There are no state
records, so `D`, `K` and `KQ` do not exist. Order: layout, structure with `W = [Rg]`, `confRgOk`,
then per parameter leaf the §14.7 leaf numbers and device rows, then the node tree depth-first.

```
cert  := "NCF" n nmos ptree
ptree := "S" dim cut ptree ptree | "P" ntree
ntree := "S" node cut ntree ntree | "R" | "E" node | "F" node xtag[nmos] | "U" u[n] xtag[nmos]
       | "FQ" node xtag[nmos] | "UQ" u[n] xtag[nmos]
```

**Producer** (untrusted floats): node splits at the region's faces first, then the widest node
weighted toward the output node's neighbours; rows E, F, U (local float `J⁻¹`), FQ/UQ on narrow
boxes; a parameter leaf whose node tree fails (or passes the node budget) is split, temperature
first.

**Measured** (`beta_mult_startup_pd`, full ranges, `G ∈ [0.30, 0.75]`): 8 parameter leaves
(temperature slices of 20.6 °C, every other parameter at full range), 101,658 nodes, `NCF` text
1.88 MB, reference check 12.9 s, producer 498 s. The section `G < 0.30` closes on one full-range
leaf (575 nodes): 0.30 is just below the minimum NMOS threshold (0.302 V), so M1 and M5 are
plain cutoff there and every row is sign-definite; the section `G < a` with `a` from 0.31 to 0.40
fails at the face (the M5 /
RS valley, about 0.6 µA). The section `G > 0.75` needs the temperature slices: over the full
temperature range the row intervals lose their sign (θ(T) and vt(T) move every current about 2×).

## 15. Dead state

A self-biased circuit without a start-up device has DC states in which nothing conducts. This
check proves one such state exists at every parameter point. It has no search and no fixed point,
uses exact rationals, and its result is small enough for `decide +kernel` (no `native_decide`).

### 15.1 Data

`cand`: one source value per free node, in node order: `.const c` (a rational, V) or `.ext k`
(ranged source `k`, e.g. a supply rail). The candidate point at parameters `p` is
`Net.candPt cand p`: node `i` at `srcVal p cand[i]`.

Terminal values (`termVal`): ground `.const 0`; rail `j` its value (`Netlist.railVal`); free node
`i` `cand[i]` (`.const 0` past the end; rejected by item 1 below).

Intervals (`ivOf`): `.const c` is `[c, c]`; `.ext k` is `R.ext[k]` (`[0, 0]` past the end, as
`Net.extRange`). Interval of `σ·(a − b)` (`diffIv`, `σ = +1` NMOS, `−1` PMOS): `[0, 0]` if `a` and
`b` are the same source value (syntactic equality of `SrcVal`), else `[A.lo − B.hi, A.hi − B.lo]`
for `σ = +1` and the same with `a`, `b` swapped for `σ = −1`.

### 15.2 The check (`checkDead N R cand`), in order, all rational

1. Table lengths: `N.nodeNames.length = n`, `N.rails.length = r` (as `netOk`/`structOk`), and
   `cand.length = n`.
2. Every interval of `R` is non-empty (`lo ≤ hi`): `mucox`, `vt0`, `eta` of both polarities, `T`,
   every `ext` entry.
3. Every element passes:
   * MOS (`pol`, terminals `d g s b`), for `X = s` then `X = d`:
     `diffIv(pol, g, X).hi ≤ vtLo(pol, diffIv(pol, X, b))`, where
     `vtLo(pol, S) = vt0.lo − kt + mulLo(eta, S)`,
     `kt = κ·(T.hi − T0)` if `κ ≥ 0`, else `κ·(T.lo − T0)` (`κ`, `T0` from the netlist),
     `mulLo(E, S) = min(E.lo·S.lo, E.lo·S.hi, E.hi·S.lo, E.hi·S.hi)` (`vt0`, `eta` of the
     polarity from `R`). This is the off rule of `Level1T`: cutoff, with exactly zero current, when
     `vgs ≤ vt` in both orientations. The trusted side names `Level1T` too (`Net.DeadElem` uses
     `Level1T.vt`; `Net.chanCur_off`). The kind applies only to a device model with an exact-zero
     cutoff. For a model with subthreshold conduction or leakage the candidate is not an exact
     solution (leakage through a resistor moves its node), so the statement changes shape:
     existence of a solution in a small box around the candidate with every MOS current at most
     `ε` (`OffAt ε`), a states-style existence check, not this one.
   * Resistor: `termVal a = termVal b` (same source value).
   * Current source: value `.const 0`.
   * Capacitor: passes.

### 15.3 Statement

`NetSound.checkDead_sound`: `checkDead N R cand = true →`
`(∃ p, p.In R) ∧ ∀ p, p.In R → IsDCSolution N p (candPt cand p) ∧ OffAt N p 0 (candPt cand p)`:
the candidate point is a DC solution at every parameter point, and every MOS carries exactly
0 µA there (no `ε`). Under the DC model only (no subthreshold conduction or leakage); nothing about
which state the circuit reaches.

### 15.4 Two solutions (`apartDC`)

`apartDC Sp R cand`: for some free node `i` (in order `0 … n−1`), with `I = ivOf(cand[i])`,
`I.hi < Sp.lo i` or `Sp.hi i < I.lo` (strict, rationals). `NetSound.two_states_of`: if every
parameter point of `R` has a DC solution meeting `Sp` (a generated `dc` theorem, its isolation
clause dropped), `checkDead N R cand = true` and `apartDC Sp R cand = true`, then
`∀ p, p.In R → ∃ v v', v ≠ v' ∧ IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧ IsDCSolution N p v' ∧
OffAt N p 0 v'` (the first solution is the on-state: it meets `Sp`).

### 15.5 Candidate (untrusted, the generator)

Every gate at its off rail: an NMOS gate node at ground, a PMOS gate node at its source rail;
then every node a resistor ties to a fixed node at that node's value; nodes left over at ground.
The Python mirror (`checkDead`, same items and order) must agree bit for bit (rationals). If the
check fails the generator prints the first failing element and item.

### 15.6 Modules

Dead module (`cli dead <deck> <ranges> --lean <file>`, namespace = file name, e.g.
`BetaMultDead`; imports `NetCheck.Dead` and `AnalogLean.Net.Sound.Dead`): `netlist`, `ranges`,
`cand : List (NetCheck.SrcVal nx)`, `theorem dchecked : NetCheck.Dead.checkDead netlist ranges cand
= true := by decide +kernel`, `theorem dead : (∃ p : Net.Params nx, p.In ranges) ∧ ∀ p :
Net.Params nx, p.In ranges → Net.IsDCSolution netlist p (Net.candPt cand p) ∧ Net.OffAt netlist p
0 (Net.candPt cand p) := NetSound.checkDead_sound netlist ranges cand dchecked`. Audit: `dead` has
exactly the three standard axioms (no native axiom).

With a DC module `<Dc>` for the same deck and ranges (`--with-dc <Dc>`; the generator checks that
`<Dc>.netlist` and `<Dc>.ranges` equal its own, and the module uses `<Dc>.netlist`/`<Dc>.ranges`
instead of its own copies): additionally `theorem achecked : NetCheck.Dead.apartDC <Dc>.spec
<Dc>.ranges cand = true := by decide +kernel` and `theorem two_states : ∀ p : Net.Params nx, p.In
<Dc>.ranges → ∃ v v' : Fin n → ℝ, v ≠ v' ∧ Net.IsDCSolution <Dc>.netlist p v ∧
Net.MeetsSpec <Dc>.netlist <Dc>.spec p v ∧ Net.IsDCSolution <Dc>.netlist p v' ∧
Net.OffAt <Dc>.netlist p 0 v' := NetSound.two_states_of
(fun p hp => (<Dc>.dc.2 p hp).imp fun _ h => ⟨h.1, h.2.1⟩) dchecked achecked`. Audit: `two_states`
has the three standard axioms plus exactly one `<Dc>.checked._native…` axiom (through `<Dc>.dc`).
Currency: `cli dead --check <file>` regenerates byte for byte.

## 16. Ranged element values and per-device vt0 offsets

Element values and per-device parameters become expressions over the global parameter vector: a
resistor's conductance as an expression (§16.4), and one vt0 offset and one gain-factor offset
per MOS (§16.3). The DC check (§4–§7) takes them, with the difference windows of §16.8; the gain
with offsets (§16.9) takes the MOS offsets. Every other check refuses a netlist that uses them
(§16.6). Without them nothing in §4–§15 changes: the integers, `ops` and every module text are
those of a netlist without offsets.

### 16.1 Expressions

`PExpr nx` (Lean `NetCheck.PExpr`, core only; a type of its own, `SrcVal` is unchanged):
`const (c : Rat)`, `ext (k : Fin nx)` (external parameter `k`, parameter `7 + k`),
`add a b`, `sub a b`, `mul a b`. No division: a reciprocal of a ranged quantity needs a
primitive the checker does not have; a resistor is ranged by its conductance instead (§16.5).
Meaning at parameters `p` (Lean `Net.PExpr.eval`, trusted): `const c ↦ c`, `ext k ↦ p.ext k`,
and `+`, `−`, `·` of the operands' values.

Python: `gen/net/pexpr.py` (AST `("const", Fraction)`, `("var", name)`, `("add" | "sub" |
"mul", a, b)`; a name is a parameter name of the ranges file, mapped to `ext k` by the
emitter).

### 16.2 Form of an expression (`pform`)

On a pass arithmetic (`ar`, the tube pass or the residual pass, §3, §3.8) with parameter forms
`P` (§5.3): `pform(const c) = const_q(c)` (of the pass's base length), `pform(ext k) =
P_{7+k}`, `pform(add a b) = add(pform a, pform b)`, likewise `sub`, and `pform(mul a b) =
mul(pform a, pform b)` (the certificate's `rule`; in the residual pass with `quad`, the
quadratic product of §3.8). The left operand is evaluated first. Every operation counts in `ops`
as usual.

### 16.3 vt0 offsets

Netlist data: `vtOff : List (PExpr nx)` (Lean `Netlist.vtOff`, default `[]`), positional over
the elements: entry `i` belongs to element `i` of `N.elems` (all kinds counted; ranged resistors
are not elements, §16.4). Meaning: MOS
`i` has threshold `vt0_pol + vtOff[i]` in place of `vt0_pol` (Lean: `devParams`' `vt0`); an
entry past the end is `const 0`.

Check: in §5.4 step 2, for MOS `j` (element `i`) with an entry other than the literal
`const 0`: `O_j = pform(vtOff[i])` (once per device, before step 1's forms are used), and `vt0`
becomes `add(vt0, O_j)`. An entry `const 0`, or no entry, evaluates nothing (the integers are
those without the offset).

Gain-factor offsets. Netlist data: `betaOff : List (PExpr nx)` (Lean
`Netlist.betaOff`, default `[]`), positional over the elements like `vtOff`. Meaning: MOS `i` is
evaluated with its polarity's `µCox` multiplied by `1 + betaOff[i]` (Lean `Params.muScale`, in
`pAt` after the vt0 shift; dimensionless, 1.07 % is `0.0107`). Under `Net.level1tModel` this is
`k0 = µCox·(W/L)·(1 + β)`, Pelgrom's `δβ/β`; for any model it is a gain factor only with the
slot-0 scaling lemma `Net.DevModel.Slot0Gain` (`AnalogLean/Net/Dev/BetaScale.lean`: proven for
`level1tModel`, `Level1Lin.model`, `Level1BD.model`; the generator and the audit refuse `betaOff`
for any other model). Used as a width variable it scales the gain factor only: capacitances stay
at the nominal `W`, and only the DC/X semantics read it.

Check: in §5.4 step 2, after the vt0 shift, for MOS `j` (element `i`) with an entry other than
the literal `const 0`: `B_j = pform(betaOff[i])` on the (vt0-shifted) parameter forms, and
`µCox` becomes `mul(µCox, addConst(B_j, D))` (Lean `Inputs.muShift`; `addConst(·, D)` adds 1).
An entry `const 0`, or no entry, evaluates nothing.

### 16.4 Ranged conductance

Netlist data: a list `resx : List (ResX n r nx)` (Lean `Netlist.resx`, default `[]`), each
`{name, a, b : Node, g : PExpr nx}`: a resistor between `a` and `b` whose conductance (µS) is `g`
at the parameter point. It is not an element (`Elem` is unchanged, and no existing match on it
gains a case); a ranged deck resistor is moved from `elems` to `resx`, in deck order. A deck
without ranged resistors gives the same netlist value as before this section.

Extra two-terminal branches. A ranged resistor is the first kind of extra two-terminal branch
`(a, b, i, gd)`: current form `i` (µA, through the element from `a` to `b`; for a diode, anode
to cathode) and conductance form `gd` (its partial in `v_a − v_b`). Every family keeps its own
typed, defaulted netlist list and maps it to branches (Lean `branchesF` for `(a, b, i)` in the
residual pass, `branchesJ` for `(a, b, gd)` in the tube pass): ranged resistors first, then
diodes (§17 adds only its map). The forms a family supplies are already
lifted; aux symbols are per family (a ranged resistor has none; a diode its own, given by the
diode section). The `F` stamps of a branch are `pairF(a, b, i)` (`F_a ← add(F_a, i)`,
`F_b ← sub(F_b, i)`), its `J` stamps `gd` at `[a][a]`, `neg(gd)` at `[a][b]`, `gd` at `[b][b]`,
`neg(gd)` at `[b][a]` (unknown nodes only, in that order; Lean `brJ`; all stamps:
`branchStampsF`, `branchStampsJ`). Branches are stamped after every MOS and every element, in
list order.

For a ranged resistor, with `G = pform(g)`:
- residual pass (§5.5): `i = lift(mul(sub(X_a, X_b), G))` (the node difference first);
- tube pass (§5.5): `gd = lift(G)` to the full length (no aux symbol; the remainder stays in
  `r`).
No sign condition on `G` is needed for the DC check (the semantics holds for any conductance).

### 16.5 Ranges file and emitter

`[params] <name> = [lo, hi]`: a variable. `[elements] <R card> = [lo, hi]` (ohms, `lo > 0`): a
variable `g.<R>` with range `[10⁶/hi, 10⁶/lo]` µS (exact), and the card becomes the `resx`
entry `{name, a, b, g := ext k}` (and leaves `elems`). `[devices.<MOS>] dvt0 = [lo, hi]`: a variable `<MOS>.dvt0`, and
`vtOff[i] = ext k`; `dvt0 = "<expression>"`: an expression over `[params]` names with `+ - *`
(`gen/net/pexpr.py`), emitted as `PExpr` with each name its `ext` index. Parameter order: §4.2.
The deck's own value of a ranged resistor is not used (the range replaces it); the emitter
prints it in the module's comment only.

### 16.6 Structure and refusals

Structure checks of the DC check (failure `structure`; item 13 is checked once per cover, as a
conjunct of the generic cover check after its layout check, Lean `vtOffOk`):
13. `vtOff` has length 0 or the number of elements, and every entry at a position that is not a
    MOS is the literal `const 0`;
13b. `betaOff` has length 0 or the number of elements, every entry at a position that is not a
    MOS is the literal `const 0`, and every entry's interval over the ranges (`pexprIv`: exact
    rationals; a constant, the range of `ext k` (`⟨0, 0⟩` past the end of the ranges' list),
    interval sum, difference, and product as the min and max of the four corner products) lies
    in `[−1/2, 1/2]` (Lean `betaOffOk N R`, after `vtOffOk`; `Net.betaOffVal_bound`: then
    `|β| ≤ 1/2` at every point of the ranges);
14. every `ext k` in `vtOff`, `betaOff` or a `resx` entry has `k < nx` (Lean: by the type
    `Fin nx`).
Every other check (gain §9, forced §12, frequency §13, states §14, dead §15) requires, as its
first structure conjunct (`plainVals N`), that `resx`, `vtOff` and `betaOff` are empty (the dead
check with branches, `checkDeadX`, requires `vtOff` and `betaOff` empty); otherwise it fails
with `structure`. (The emitter writes `vtOff` only when some entry is not the literal `const 0`,
so a ranges file whose offsets are all the literal 0 gives a plain netlist.) The front end refuses
such inputs before the search (`netlist.checker_support`) on every path but the DC one.
Lean: the DC check that takes them is `NetCheck.Dev.checkCertX C Dc` (`NetCheck/Dev/DCX.lean`;
`Dc` the diode law's checker record, `NetCheck/Dev/DioCheck.lean`): each MOS is
evaluated on its own inputs `offIn` (its polarity's `vt0` slot raised by `pform` of its offset,
`Inputs.vtShift`, then its `µCox` slot scaled by one plus its gain-factor offset,
`Inputs.muShift`; each unchanged for the literal `const 0`), the extra branches are stamped after the
elements (ranged resistors by `branchStampsF`/`branchStampsJ`, then the diodes of §17), the
diode guards follow the MOS guards, and its cover check requires `vtOffOk N` (item 13),
`betaOffOk N R` (item 13b) and
`Dc.valsOk` of every diode where the other checks require `plainVals`. Every other check — the
generic `NetCheck.Dev.checkCover` and the original `NetCheck.checkCover` included — requires
`plainVals N`; the bridges are equations. On a plain netlist `checkCertX` computes
what `Dev.checkCert` computes. Soundness for the Shockley diode shape (`Dc = shockleyDio`), with
or without vt0 offsets: `NetSound.checkCertX_soundM` (§16.7). `prove` emits it for decks with diodes (kind `dcx`, §17.6a). Vectors: `NetCheckTests/Ranged.lean` (`vectors.py ranged`: `ota5_unity_off`, `beta_mult_rx`)
and `NetCheckTests/Diode.lean` (§17.6a). The kernel sign-off's join file proves `plainVals
netlist` by `decide +kernel` and passes it to the cover lemmas.

### 16.7 Soundness (Lean)

Proven for vt0 and gain-factor offsets, ranged resistors and diodes: `NetSound.checkCertX_soundM`
(`AnalogLean/Net/Dev/LeafX.lean`; enclosures `BranchX.lean`, derivative `ResidualX.lean`,
offsets `OffsetX.lean`) states, for any MOS model with a contract and every diode accepted by
`shockleyDio.valsOk`, the DC theorem over `IsDCSolutionX Md Net.Dev.Shockley.model` and
`MeetsSpecX`. The offsets need no new trusted text and no change to the device contract: a MOS
with offset `o` is the same device at the parameter point `p.vtAdd pol (o.eval p)`, its shifted
inputs `Inputs.vtShift` enclose that point (`inputsOK_vtShift`, from `pform_ok`), and every
per-device lemma of the plain proof is applied at the device's own point; near a tube point the X
residual equals a tagged residual whose elements carry their own points (`residualTagX`,
`residualX_eventuallyEq`, `fderiv_residualTagX_eq`).

History: the plan the proof followed (the per-device `devP` is the device's own parameter
point). The DC soundness proof extends in three places: `pform` encloses `PExpr.eval` on any `ArOK`
pass (induction over the expression, from the existing `add`/`sub`/`mul` lemmas); the device
contract sees `vt0 + eval(vtOff[i])` as its threshold parameter (a per-device `devP`, after
the model-parameter route); and the trusted generic residual gains one sum over the extra
branches (`+ i_br(p, v_a − v_b)` at `a`, `−` at `b`), with one stamp lemma for every branch kind
(forms enclosing the branch current and its derivative give sound `F` and `J` stamps), which the
ranged resistor instantiates with `G·(v_a − v_b)` and `G`. The original definitions (`Elem`,
`elemOut`, `IsDCSolution`) do not change; the other checks' `plainVals` conjunct reduces their
netlist to the case without offsets.


### 16.8 Difference windows

Statement (trusted, `AnalogLean/Net/Dev/SemanticsX.lean`): `Net.MeetsDiff N W
p v` over a list `W` of `NetCheck.DiffWin` (`a b : Node`, `lo hi : Rat`): `W ≠ []`, and every
window is proper (`a ≠ b`, at least one terminal free) and holds at the solution, `lo ≤ V a − V b
≤ hi` with `V = volt N p v`. A module states it as one more conjunct after `MeetsSpecX`, on the
same locally unique solution. For a follower (window `OUT − vcm`) it bounds the closed-loop
output error (offset through `A/(1+A)`, finite-gain and common-mode terms, systematic offset): not
an input-referred offset and not a σ figure; a worst case over the box.

Check: `NetCheck.Dev.checkCertXW C Dc N R Sp W s` (`NetCheck/Dev/DiffX.lean`) is `checkCertX`
with, at every leaf, `diffsOk`: for every window, `windowAt ⟨lo, hi⟩` of `sub(nodeForm a,
nodeForm b)` on the tube inputs of `circuitFormsX` (a rail's node form is its source form). The
cover check also requires `W` non-empty and every window `diffWinOk` (`a ≠ b`, a free terminal,
`lo ≤ hi`). Sound: `NetSound.checkCertXW_soundM`, `checkCertXW_soundM_nonvacuous`
(`AnalogLean/Net/Dev/DiffXSound.lean`; any MOS model with a contract, vt0 offsets, Shockley
diodes): each leaf's windows hold on its whole tube, so at the leaf's solution.

### 16.9 Gain with vt0 and gain-factor offsets

Statement (trusted, `AnalogLean/Net/Dev/GainSemX.lean`): `Net.MeetsGainX Md Dd N G p v`, the gain
of §9.1 over the residual with offsets `residualX` (each MOS at its own point `pAt`). A module
states `IsDCSolutionX ∧ MeetsSpecX ∧` local uniqueness `∧ MeetsGainX`, in the order of a §9 gain
module, after the non-vacuity conjunct, and carries the lemma `netlist.offUses src = false` (by
`decide`) for a transfer gain from external parameter `src`.

Scope: offsets `vtOff`, `betaOff` only; a netlist with a ranged resistor or a diode is
refused. Check: `NetCheck.Dev.checkGCertX C N R Sp G s` (`NetCheck/Dev/GainX.lean`; text `NC2`,
§9.7, unchanged), cover in this order: `specSignsOk N Sp`, `0 < G.min`, `resx` empty, `diodes`
empty, `vtOffOk N` (§16.6 item 13), `betaOffOk N R` (item 13b), `layoutOk C N`,
`gainModelOk C N G` (§5.4, `modelFree`), `gainOffOk N G` (a transfer source occurs in no `vtOff` or `betaOff`
expression, `Netlist.offUses`; a loop gain: true), `rangesOk R`, then the tree over the root box.
Each leaf: the DC leaf of §16.6 (`checkLeafX`) and the gain stage of §9.3–§9.6 with every device
on its own inputs (`offIn`, §16.3):

- Form 1 (`loop dev`): `M` is the `J` of the tube pass of `N' = breakAt(N, dev)` (§9.3) in which
  MOS number `j` sees `offIn` of `N'` (its offsets are `N`'s, lifted: §9.3's `β` reads no offset);
  `b` and `r` as §9.3 from the partials of those devices.
- Form 2 (`transfer src o`): `M` is the `J` of `checkLeafX`'s tube pass; `r` is §9.3's column
  with each MOS's lifted partials taken on its own inputs (`mosPartsX`: the record's `der` on
  `devIn` of `offIn`).

`gainBg`, `gainRg`, the comparisons and the structure checks of the gain data are §9.4–§9.6
unchanged. On a netlist without offsets each stage computes what §9 computes. Soundness:
`NetSound.checkGCertX_soundM` (`IsDCSolutionX ∧ MeetsSpecX ∧` uniqueness `∧ MeetsGainX`); the
source derivative is the frozen-offset one by `gainOffOk` and `NetSound.transferGainX_iff_frozen`.

## 17. Diodes

A junction diode between two nodes, with a Shockley law and the SPICE temperature dependence of
the saturation current. Target: self-biased PTAT and bandgap references. The DC check (§4–§7)
and the dead-state check with branches (`checkDeadX`, §15) take diodes; every other check fails
closed on a netlist with one (§17.6). Without diodes nothing in §4–§16 changes: the integers,
`ops` and every module text are those of a netlist without diodes.

The law uses the unary functions of §3.9 (`exp`, `ln`, `recip`) on forms the checker already
has, and nothing else: no declared leaf symbols. (Declared symbols for `τ`, `ln τ` or the exponent
were considered and are not needed: the measured enclosures close without them.)

### 17.1 Netlist data

`Netlist.diodes : List (Dio n r nx)` (default `[]`), a branch list beside the elements (it
shares the branch shape of the ranged-conductance list; anode→cathode is the branch direction
a→b). `Dio n r nx` (Lean `NetCheck.Dio`) is `name`, `a`, `b` and `vals : List (SrcVal nx)`, the
values the netlist's diode law reads by position (the law is a swappable `Net.DiodeModel`, as
the MOS model is). The Shockley law's values, in order:

| Position | Value | Meaning |
|---|---|---|
| 0 | `lnIs` | `ln` of the saturation current per unit area at `T0`, `Is0` in µA (`.const`, or `.ext k`: ranged) |
| 1 | `xn` | `XTI / N` (the exponent of `T/T0` in the saturation current), `.const` |
| 2 | `c` | `q / (N·k_B)` in K/V: the reciprocal of `N·V_t` times `T`, `.const` |
| 3 | `ceg` | `c·EG / T0` in 1/K (EG in eV), `.const` |
| 4 | `lnA` | `ln` of the area (the front end rounds it, the header names it), `.const` |

The checker requires exactly these five with positions 1–4 constants (the Shockley law's
checker record `NetCheck.Dev.shockleyDio`, field `valsOk`, `NetCheck/Dev/DioCheck.lean`); any
other list fails the cover check. The requirement matters: in the trusted law a missing value
reads as `0` (`Net.dioVals`), so a short list would be a different, meaningless diode. Every check
that admits diodes (the DC check `Dev.checkCertX` and the dead
check `checkDeadX`) requires `valsOk` of each diode.

`c` and `ceg` are exact: `q/k_B = 16021766340/1380649` K/V (exact in SI since 2019) divided by
the file's `N`, times `EG/T0` for `ceg`. `lnA` and a constant `lnIs` are `ln(area)` and `ln(Is0)`
rounded to the nearest multiple of `1/D` (a ranged `Is0`: its bounds' logs rounded outward). The
checker and the trusted law use the same rationals, so the rounding is part of the model, not an
error of the check.

The saturation current and the area enter the exponent, not a factor: `Is0 ≈ 10⁻¹¹` µA is about
10 units at `D = 10¹²`, so a multiplied form would carry no precision, and the on-state is close
to affine in `ln Is0` (affine-fit residual 1–10 mV) but not in `Is0` (28–36 mV; measured on the
PTAT cell `ptat_diode`), so a ranged `Is0` closes only as `lnIs`.

### 17.2 Meaning (trusted, `Net.DiodeModel`, instance `Net.Dev.Shockley.model`)

At parameters `p` with temperature `T` (K) and anode-to-cathode voltage `V = v_a − v_b`, with
`E = UFun.eval` (§3.9's total meanings, clamps included):

    ψ(T)    = xn · E(ln 0, T/T0) + ceg · (T − T0) · E(recip 0, T) + lnIs(p) + lnA
    φ(V, T) = ψ(T) + c · V · E(recip 0, T)
    I(V, T) = E(exp, φ) − E(exp, ψ)                     (µA, from a to b)

This law, clamps included, is the meaning at every point: a theorem is about it, not about
SPICE's formula. For `T/T0 ≥ 10⁻¹²`, `T ≥ 10⁻¹²`, `φ ≤ 128` and `ψ ≤ 128` (no clamp active) it
equals
`A·Is(T)·(exp(V/(N·V_t)) − 1)` with `A = e^lnA`, `Is(T) = e^lnIs·(T/T0)^(XTI/N)·exp(EG/(N·V_t)·(T/T0 − 1))` and
`V_t = k_B·T/q` (SPICE's `D` model; not modelled: series resistance, reverse breakdown,
junction and diffusion capacitance, leakage beyond the `Is` term, recombination and high
injection, self-heating; `EG(T)` (`EG` is one constant), `N(T)`, any `XTI` beyond the fitted
constant, and the base current (finite β) of a diode-connected or substrate PNP; a
temperature-curvature result is a statement about the fitted `XTI` and `EG`, not about
silicon). The clamps make the law total. Above the `exp` clamp the law is a constant current,
not Shockley's: with `N = 1`, area 1 and `Is0 = 10⁻¹⁵` A, `φ = 128` is reached at a forward
voltage of about 3.25 V at 233 K, 3.85 V at 300 K and 4.71 V at 398 K (lower for a larger
`Is0` or area). The DC guards (§17.5: `128 − φ > 0`, `T > 1 K`) keep the `exp` clamp of `φ` and
the `ln`/`recip` clamps inactive at every checked point; `ψ` is not guarded (`ψ > 128` means a
saturation current above `e¹²⁸` µA; for `V ≥ 0` it follows from `φ ≤ 128`). On the PTAT cell the forward exponent `φ` stays in [1.60, 2.25] and `ψ` in [−38, −11]
(float model, 288 on-state points); the law reproduces that model's current to 5·10⁻¹³
relative. At `V = 0` the law gives `φ = ψ`, so `I = 0` exactly, clamps included: a self-biased cell's
all-off point (every MOS in cutoff, every diode at equal end voltages) is an exact DC solution
in the model, and its dead-state theorem is §15's candidate check with a diode case (ends equal),
no `ε` (`checkDeadX`, module `PtatDiodeDead`; measured on `ptat_diode`: max |F| = 0 at 500 parameter points). That is a property of
the model, not of silicon (no leakage, no subthreshold conduction).
`Net.IsDCSolutionX Md Dd` (`AnalogLean/Net/Dev/SemanticsX.lean`) adds `Dd.cur(v_a − v_b, T)` of
each diode to the KCL of node `a` and subtracts it at `b` (unknown nodes only; `Net.brList`,
after the ranged resistors); on a plain netlist it is `Net.IsDCSolutionM Md`
(`isDCSolutionX_iff_plain`, for every `Dd`). The law above is `Net.Dev.Shockley.model`
(`AnalogLean/Net/Dev/Models/Shockley.lean`; `cur_zero`: no current at `u = 0`).

### 17.3 Residual pass

After every element (§5.5), for diode `j` in list order, on the base length (`L0`, or `K` with
`quad`), with `P_T` the parameter form of `T` and `Tm = add_const(P_T, −T0_fx)` (§5.4):

1. `tau = scale(P_T, T0d, T0n)` (`T/T0`, `T0 = T0n/T0d`);
2. `lt = una(ln 0, tau)`; `rt = una(recip 0, P_T)`;
3. `psi = add(add(add(scale(lt, xn.num, xn.den), scale(mul(Tm, rt), ceg.num, ceg.den)), S),
   const_q(lnA))` with `S = const_q(lnIs)` for a constant `lnIs`, `P_k` for `.ext k` (§5.3;
   `const_q` encloses any rational, its rounding in `r`);
4. `v = sub(X_a, X_b)`; `phi = add(psi, scale(mul(v, rt), c.num, c.den))`;
5. `I = sub(una(exp, phi), una(exp, psi))`;
6. `cur = lift(I, K + nM + j)` with `aux` (symbol `K + nM + j`, or `L0 + nM + j` without
   `quad`), `lift(I)` without; `F_a ← add(F_a, cur)`, `F_b ← sub(F_b, cur)` for unknown nodes.

With `aux` the residual pass has `nM + nD` aux symbols (`nD` = number of diodes), MOS first.

### 17.4 Tube pass

After every resistor (§5.5), for diode `j` in list order, steps 1–4 of §17.3 on the tube pass
(length `L0`), then `g = scale(mul(una(exp, phi), rt), c.num, c.den)`, the conductance `∂I/∂V`; `gl = lift(g, L0 + 3·nM + j)` with `aux`, `lift(g)` without; the four
entries `J[a][a] += gl`, `J[a][b] += neg(gl)`, `J[b][b] += gl`, `J[b][a] += neg(gl)` (unknown
nodes only, in that order). With `aux` the tube pass has `3·nM + nD` aux symbols.

The trusted law's derivative in `V` is `c·E(recip 0, T)·exp(φ)` where `φ < 128` and
`T > 10⁻¹²` (the smooth domains of §3.9); at `φ ≥ 128` the law is constant in `V`. The guard of
§17.5 keeps every point of the tube inside the smooth domains, so `g` encloses the derivative
there (§17.7). The residual pass needs no guard: `una` encloses the total meaning everywhere.

### 17.5 Structure and guards

Structure: no new item; §4.3's items are unchanged (the netlist without diodes passes the same
ones). None is needed for an enclosure: (i) the constants `xn`, `c`, `ceg`, `lnA` and a constant
`lnIs` are Lean `Rat`s, so their denominators are positive by construction, and `scale` and
`const_q` enclose any rational of either sign (§3.2, §5.3), so no sign of `c` (or of any other
constant) enters the enclosures of §17.3–§17.4; (ii) the aux symbols are not counted in the leaf
data: both passes take their lengths from the netlist (`L0 + 3·nM + nD`, `K + nM + nD`), so a
leaf cannot supply a wrong count. `c > 0` (a physical diode) is a front-end rule
(`ranges.parse_diodes`: `n > 0`), not a checker item. (An earlier version of this section listed `c > 0` and a
symbol-count item; neither implementation checked them.)
Guard (§6.3, failure `region`, after the MOS guards, per diode in order): the tube pass's
`128·D − phi` (`add_const(neg(phi), 128·D)`) has lower bound `> 0`, then `P_T − D`
(`add_const(P_T, −D)`) has lower bound `> 0` (T > 1 K, which puts `T` and `T/T0` above the
clamps `10⁻¹²` for any `T0 < 10¹²` K); tag `diode`.

### 17.5a Ranges file (front end)

`[diodes.<model>]`: the saturation current per unit area at `T0` as exactly one of `is0_a`
(amperes, SPICE's `IS`; multiplied by 10⁶ exactly before the log) and `is0_ua` (µA); a number
or `[lo, hi]`, `> 0`; a plain `is0` is rejected with a message naming both keys; `n` (`> 0`),
`xti`, `eg` (eV); deck card `D<name> a k <model> [<area>]` (area a plain positive number,
default 1). `c = (q/k_B)/n` with `q/k_B = 16021766340/1380649` K/V (exact from the SI
definitions of `q` and `k_B`), `xn = xti/n`, `ceg = c·eg/T0`; `lnA = ln(area)` and a constant
`lnIs = ln(Is0)` (`Is0` in µA) rounded to the nearest multiple of `1/D` (stated rationals); a range of `Is0`
becomes the external parameter `lnis_<model>` over `[ln lo, ln hi]` rounded outward at `1/D`,
after every other external parameter (§4.2). Optional `[start] <node> = <volts>`: the start of
the nominal float solve (untrusted; a self-biased circuit's plain solve may find its dead state).

### 17.6 Refusals

Every check but the DC check and the dead check with branches (`checkDeadX`) requires
`N.diodes = []` as its first structure conjunct (with §16.6's `plainVals`); `cli states`, `signoff`, `spicecheck` (no matching law is
promised beyond the `D` card) and the gain, forced and frequency generators refuse a deck with a
`D` card, `netlist.checker_support` names it.

### 17.6a Lean checker

The diodes are stamped by the one DC check with extra branches, `NetCheck.Dev.checkCertX C Dc`
(§16.6; `NetCheck/Dev/DCX.lean`, core only):
`dioForms` (steps 1–4), `dioStampsF` / `dioStampsJ` (`pairF`, `brJ`, aux symbols `K + nM + j`
and `L0 + 3·nM + j`) after the ranged resistors' branches, `dioGuards` after the MOS guards
(`guardsOkX`). Sound for the Shockley law, with or without vt0 offsets (`NetSound.checkCertX_soundM`,
§16.7, §17.7); `prove` emits it for a deck with diodes (module kind `dcx`: `checked` over `checkCertX level1t shockleyDio`, `dc` over `IsDCSolutionX`/`MeetsSpecX` with `Net.level1tModel` and `Net.Dev.Shockley.model`); vectors
`NetCheckTests/Diode.lean` (`vectors.py diode`: the PTAT cell at 25–30 °C, `is0_ua` constant
and ranged, one diode between two unknown nodes). Fail closed: `Netlist.plainVals` includes
`diodes.isEmpty`, and every check but `checkCertX` (and the dead check `checkDeadX`) requires
`plainVals`, so each fails on a netlist with a diode. The trusted law (§17.2) is a
`Net.DiodeModel` parameter `Dd` of the extended DC predicates (`IsDCSolutionX Md Dd`, like the
MOS model `Md`), with the Shockley law as its instance `Net.Dev.Shockley.model` reading
`Dio.vals = [lnIs, xn, c, ceg, lnA]`; each diode is a `Net.brList` branch after the ranged
resistors.

### 17.7 Soundness (Lean)

Proven as follows (`AnalogLean/Net/Dev/BranchX.lean`, `ResidualX.lean`, `LeafX.lean`): there is no
separate contract, because the checker computes the Shockley forms itself and `Dc` supplies only
the shape; `dioForms_ok` shows the forms enclose the law's `ψ`, `φ`, `E(recip 0, T)` of the record
on any `ArOK` pass for values `shockleyDio.valsOk` accepts and `T0 > 0` (`t0Ok`, §4.3); the
guard `128 − φ > 0` gives the derivative `E(exp, φ)·E(recip 0, T)·c` (the `exp` clamp inactive near
the point; `ln`/`recip` need no guard, the law uses their clamped meanings). History: the paragraph below is
the plan as written before the proof.

A `DiodeContract Dd Cd`: the checker record's forms (§17.3, §17.4) enclose `I` and `∂I/∂V` on
any `ArOK` pass, from `ArOK.una` (§3.9) and the existing `add`/`sub`/`mul`/`scale` lemmas; the
branch stamps are `NetSound.branchStamps_ok` (shared with the ranged conductance); the guard of
§17.5 puts `φ` and `T` in the smooth domains, so `exp' = exp` and `recip` is differentiable
there. `checkCert_soundM` gains the diode list as one more family of stamps.

## 18. Fitted devices: the DC check over a fit table

Semantics: `Net.IsDCSolutionF`, `Net.MeetsWindowsF`, `Net.FitsAllF` (`AnalogLean/Net/Dev/LocalFit.lean`).

**What a fitted theorem covers.** A fitted module's theorem is about every device family `D`
that lies inside the fit's bands: `∀ D, Net.FitsAllF ranges fits D → …` (`Net.FitsAllFP` for the
PVT box of 18.8), with a separate conjunct that some such `D` exists. It does not mention the
simulator model the fit was made from. That the Sky130 simulator model (BSIM, through ngspice)
lies inside the bands on every window is the hypothesis under which the theorem applies to that
model; it is supported by sampled evidence only (the fit file's sample counts, holdout and
refinement maxima, the falsifier's simulator runs and `cli spicecheck --lean`, 18.7), never
proven. Outside the windows, between the sampled points, and for silicon nothing is claimed, as
for the diode law of §17.

The check is a separate cover, `NetCheck.Dev.Fit.checkCertF fits N R Sp s`
(`NetCheck/Dev/Fit.lean`), over the certificate text of §8.1 unchanged. Everything not named below is
§4–§8 as written: structure checks (§4.3), inputs (§5.3), resistor and source entries (§5.5), `B`
(§6.4), ρ (§6.5), contraction and self-map (§6.6), claim (§6.8), cover (§7).

18.1 Fit table. `fits : List (String × List FitData)` (`FitData`: centre g0 d0 b0, half-widths hg hd hb,
ten coefficients, bands epsI epsGm epsGds epsGmb; all rationals). `fitsOk fits`, all must hold:
names pairwise distinct; every entry has at most one window; every one of the 20 values `q` is a
multiple of `1/D` (`q.num·D mod q.den = 0`); the four bands are `≥ 0`. `fx q = q.num·D / q.den`
(exact under the previous rule). The window of MOS `M` is `win fits M.name`: the single window of
`fitsOf fits M.name` if there is exactly one, else none (the cover then fails).

18.2 Cover preconditions (in this order, each a conjunct): `specSignsOk N Sp`; `N.plainVals`;
`N.tagsOk (.named "fit")`; `rangesOk R`; `fitsOk fits`; every MOS has a window; `Sp.rads.length = n`;
then `checkTree` with the fit leaf (18.4) from `rootBox R`.

18.3 Device forms, in both passes, for MOS `M` with window `w` and pass arithmetic `ar`:
1. `(vgs, vds, vsb) = biasForms ar M.pol xd xg xs xb` (§5.4 step 1).
2. `x = addConst(vgs, −fx g0)`, `y = addConst(vds, −fx d0)`, `z = addConst(neg(vsb), −fx b0)`.
3. `sc(A, q) = scale(A, q.num, q.den)`. Current (residual pass): left fold of `add` over
   `constQ(c0), sc(x,cg), sc(y,cd), sc(z,cb), sc(mul(x,x),cgg), sc(mul(x,y),cgd), sc(mul(y,y),cdd),
   sc(mul(x,z),cgb), sc(mul(y,z),cdb), sc(mul(z,z),cbb)`, then `widen(·, fx epsI)`.
4. Derivatives (tube pass): `gm = widen(add(add(add(constQ(cg), sc(x, 2cgg)), sc(y, cgd)), sc(z, cgb)), fx epsGm)`;
   `gds = widen(add(add(add(constQ(cd), sc(x, cgd)), sc(y, 2cdd)), sc(z, cdb)), fx epsGds)`;
   `gb = add(add(add(constQ(cb), sc(x, cgb)), sc(y, cdb)), sc(z, 2cbb))`; `gsb = widen(neg(gb), fx epsGmb)`.
   `widen(A, e)` adds `e` to the remainder of `A` (affine and quadratic forms alike).
5. Stamping, lifting and symbol numbering are §5.4 step 7 / §5.5 (`mosJ`, `mosF`) with these
   current and derivatives, for every MOS whatever its region tag (the tag list keeps its §4.3 shape).

18.4 The fit leaf: `structureOk` (§4.3); guards: for each MOS, on the tube-pass `x, y, z`, the six
lower bounds `lo(addConst(x, fx hg))`, `lo(addConst(neg x, fx hg))`, and likewise `y` with `hd`, `z`
with `hb`, each `> 0`; contraction, self-map (§6.6); claim (§6.8). There is no §6.7 spec stage: the
window guards are the device spec.

18.5 Python reference: `gen/net/devmodels/fit.py` (device forms 18.3, guards 18.4) behind the
generic `circuit_forms`; bit-exact with 18.3–18.4.
The reference cover check applies 18.2's fit conditions (`fit.cover_problems`: every value a
multiple of `1/D`, bands `≥ 0`, a window for every MOS, a radius for every node) before the
leaves; distinct names and one window per card hold by the fit file's structure.

18.6 Gain over a fit table (`NetCheck.Dev.Fit.checkGCert`): §9 with the device partials of 18.3
step 4. `mosParts` of MOS `j` is always `some (gmL, gdsL, gsbL, sub(gsbL, add(gmL, gdsL)))`, the
lifted forms `mosJ` adds to `J` (no region tag is read, so never `none`); `mosRs`, `nodeR`, `extR`,
`brkJac`, `brkR`, `srcR`, `gainM`, `gainR` are §9.3's with these parts and the fit tube pass; the
bounds and comparisons (§9.4–§9.5) are unchanged. Cover preconditions: 18.2's, then `0 < min.num`,
then the gain tree with `checkLeaf` (18.4) `&&` `checkGainLeaf`. There is no model-freedom condition
on a transfer source (`gainModelOk`, §5.4): a device family depends on the parameter point only
through `T`, which no external parameter moves. The loop break keeps every card's name, so the
broken netlist reads the same fit windows; at `vt = v g` every bias is `N`'s, which the DC guards
put inside its window.

18.7 Generated modules (`python -m gen.net.cli prove` with `device_model = "fit"` and the fit file
named by the ranges file's `[fit] file`, a path from the repository root; `FIT_TOML`, when set,
must name the same file): gain modules only. The generator refuses (one line per
failure, exit 1) duplicate MOS names, a MOS without a window, a window with `d0 − hd ≤ 0` or a
half-width `≤ 0`, a negative band, a ranged process value, a temperature range other than the fit
file's single temperature, a claim without a radius for some node, and a fit file not bound to
the deck: its `deck_sha256` must be the deck's sha256 and each `[device.<name>] card` (model,
pol, w, l in µm) must equal the deck's card; `band_factor` and `band_rule` must be present. The
header names the fit file and its sha256; `--check` reads the fit file the header names (after
checking its sha256; `FIT_TOML` is not needed), so another fit file makes the module stale; `cli
sample --lean` and `cli spicecheck --lean` load it the same way. The theorem's evidence paragraph
is built from the fit file (ngspice version, model library and its sha256, corner, temperature,
band rule and factor, per card the sample counts and holdout and refinement maxima); no figure
is written by hand.

Standard checks with the default flags. The falsifier, after the float samples, runs the fit
file's simulator model (`gen/net/fitspice.py`: every M card written as an X card of
`sim_prefix` + model, `.lib model_lib corner`, `.temp temp_c`; operating points at every corner
of the ranged sources, the midpoint and 16 random points; a loop gain by a central difference of
the gate-broken deck, a transfer gain by one of the source) and refuses on a bias outside its fit
window or a gain below `min`; if it cannot run (no ngspice, no library) `prove` refuses. silk (an optional second deck
reader, not published) is the deck's second reader as for any module. The fit file's second reader
(`gen/net/fit_reader2.py`, no import of the fit model, the emitter or the generator) reads the
fit file and the module text's `fits` literal and compares them value by value, and checks the
deck binding from the deck text; a disagreement refuses the module. `cli spicecheck --lean` of a
fitted module runs the same Sky130 points and requires the node voltages inside the proven
windows. The value audit (`scripts/check_cert_values.py`) recomputes `fits` from the fit file
and checks the deck binding with its own readers.

18.8 PVT box: fits with coordinate polynomials (the trusted text is the Lean definitions in `AnalogLean/Net/Dev/LocalFit.lean` (`Net.MeetsWindowsFC`, `Net.IsDCSolutionFP`,
`Net.MeetsGainFP`, `Net.FitsAllFP`) and `NetCheck/Dev/FitPVTData.lean` (`FitDataC`), described
below; the statement templates are `gen/net/prove.py` `pvt_statement`). Semantics: `Net.IsDCSolutionFP`, `Net.MeetsWindowsFC`, `Net.FitsAllFP`, `Net.MeetsGainFP` over a
`FitTableC nx` (`FitDataC`: `coords`, centre polynomials `g0 d0 b0`, half-widths `hg hd hb`, `terms`,
bands). Everything not named here is 18.2–18.6.

1. Table conditions (`fitsOkC`, in addition to 18.1's distinct names, one window per name, bands
   `≥ 0` and every rational a multiple of `1/D`, now also every `CPoly` coefficient and every
   `mid`): every `half > 0`; every exponent list of `g0, d0, b0` and of every term's `CPoly` has
   length `coords.length`; `g0, d0, b0` have total degree `≤ 1`; `hg, hd, hb > 0`; the bias
   exponents of `terms` are pairwise distinct. Every `.ext k` of a card's `coords` occurs in the
   model list of the polarity of every MOS with that name (`ownOk`; checker side, so that the
   non-vacuity lemma applies), and `k < nx`.
2. Coordinate forms, per MOS, in `coords` order: `v` is `P_T` for `.temp` and the parameter input
   form `P_k` (§5.3) for `.ext k`; `s = scale(add_const(v, −fx mid), half.den, half.num)`.
   `mid` and `half` are read from each `coords` entry of the table. `half > 0` (item 1) is what
   makes this `scale` legal: `scale` needs a positive denominator, here `half.num`.
3. `CPoly` forms over `s` (`cpoly(q)`): for each monomial `(e, c)` in list order, if every `e_i = 0`
   the form is `const_q(c)`; else `m` = the left fold of `mul` over the factor list
   `[s_0]·e_0 ++ [s_1]·e_1 ++ …` (first factor as the start, no multiplication by 1), then
   `scale(m, c.num, c.den)`. The result is the left fold of `add` over the monomial forms in list
   order (`const_q(0)` for the empty list).
4. Bias forms: `(vgs, vds, vsb)` as 18.3 step 1; `x = sub(vgs, cpoly(g0))`,
   `y = sub(vds, cpoly(d0))`, `z = sub(neg(vsb), cpoly(b0))`.
5. Current (residual pass): for each term `((i, j, k), q)` in list order, `a = cpoly(q)`; if
   `i = j = k = 0` the term is `a`, else `mul(a, mono)` with `mono` the left fold of `mul` over
   `[x]·i ++ [y]·j ++ [z]·k`. `I` = left fold of `add` over the terms, then `widen(I, fx epsI)`.
6. Derivatives (tube pass): `gm` = left fold of `add`, over the terms with `i > 0` in list order,
   of `scale(a, i, 1)` if `(i − 1, j, k) = 0` else `mul(scale(a, i, 1), mono(i − 1, j, k))`;
   `widen(gm, fx epsGm)`. `gds` likewise with `j` and `epsGds`; `gb` with `k`, then
   `gsb = widen(neg(gb), fx epsGmb)`. A derivative with no contributing term is `const_q(0)`.
   `gb` is `∂I/∂z`, and `gsb = −gb` because `z = −vsb − b0` (so `∂z/∂vsb = −1`); `z` is the
   bulk coordinate of `fitBias`, `vbs = −vsb`.
7. Guards (tube pass): 18.4's six lower bounds on these `x, y, z` (the window moves with `p`).
8. Gain: 18.6 with these partials. A transfer source must not occur in any model list
   (`gainModelOk`, §5.4): the family now depends on the external parameters of the coordinates.
   Hence a transfer source also occurs in no `coords`. This follows from `ownOk` (item 1) and
   the model-list rule, and is stated so it still holds if `ownOk` ever moves.
   The loop break keeps the model lists (`breakAt` lifts them with `liftExt`), so the broken
   netlist reads the same coordinates; the new test-voltage external occurs in no `coords`.
   The table stays a `FitTableC nx`: its `.ext k` (`k < nx`) keep their indices on the broken
   netlist, which has `nx + 1` externals, and read `P_k` of `snocExt`, unchanged.
9. Python reference: `gen/net/devmodels/fitpvt.py` (the fit file of `kind = "pvt-box"`); bit-exact
   with 2–7. Multiplicity: a fitted element with `m ≠ 1` is refused; copies are separate elements
   with distinct names and identical entries (audit rule A7).

## 19. Closed-loop stability

### 19.1 What a passing check means

Trusted statement: `Net.StableAt2 N p v σ` (`0 ≤ σ`, `IsDCSolution N p v`,
the S2 admissible capacitance set non-empty, `J = DF(v)` exists, and `PencilStable J C σ` for every
admissible `C`: `C.det ≠ 0` and every `s` with `(J + s·C)x = 0`, `x ≠ 0`, has `Re s < −σ`), and its
model-generic twin `StableAt2M`. A passing certificate gives, for every parameter point `p` of the
ranges, the DC solution `v` of the §6 leaf containing `p` (with the §6 spec and claim) and
`StableAt2 N p v σ` at that `v`. Units: `J` in µS, `C` in µF, `s` and `σ` in rad/s.

### 19.2 Inputs

Ranges file `[spec.stab] sigma_rad_s = <σ>` (exact rational, `σ ≥ 0`; `ranges.StabSpec`); not
combined with `[spec.gain]`, `[spec.ugf]`, `[spec.pm]`, `[solve]`, `[states]` or `[confine]`. The
capacitances are those of §13.10 (`cox`, overlaps, capacitor elements). Structure (failure
`structure`, after the §6 leaf check): `σ ≥ 0`, `n > 0`, `coxN ≥ 0`, `coxP ≥ 0`, the `Y` shapes of
§19.5.

### 19.3 Arithmetic

Every quantity of this section is an exact rational (Python `Fraction`, Lean core `Rat`); no
rounding, so there is no normative operation order: any evaluation order gives the same
values and verdicts.

### 19.4 The leaf check

Per leaf, in order (first failure wins):

1. The §6 DC leaf check with the claim (failures as §6).
2. Structure (§19.2).
3. The Jacobian forms: the §6.2 tube pass's `J` (the same forms as §6.4/§13.4; entry `(i, k)` an
   affine form `c + Σ_s a_s·ε_s ± r` at scale `D`, a missing entry is 0), read exactly:
   `Jc = c/D`, `J_s = a_s/D`, `Jr = r/D`, `Jabs = (|c| + Σ_s |a_s| + r)/D`. The capacitance box
   `(Cc, Cr) = capCR N L.regions` (§13.10).
4. `X` from `Y` (§19.5, symmetric integer matrix). `X ≻ 0`: `pd_ok(X, LX)` (failure `stab-x`).
5. With `CX = Ccᵀ·X`, `|·|` entrywise, `A⁺ = A + Aᵀ`:
   - `Qc = (CX·Jc)⁺ − 2σ·CX·Cc`
   - `R = Σ_s |(CX·J_s)⁺| + (|CX|·Jr)⁺ + (Crᵀ·|X|·Jabs)⁺ + 2σ·(Crᵀ·|X·Cc| + |CX|·Cr + Crᵀ·|X|·Cr)`
     (the last term only when `σ ≠ 0`; it is 0 otherwise)
   - `M = Qc − diag(d)`, `d_i = Σ_k (R_ik + R_ki)/2`.
   `pd_ok(M, LQ)` (failure `stab-q`).

`pd_ok(M, L)`: `K = L·M·Lᵀ` and, for every `i`, `K_ii > Σ_{j≠i} (|K_ij| + |K_ji|)/2`.

### 19.5 Certificate text (`NC6`)

```
cert := "NC6" n m nmos tree
tree := "S" dim cut tree tree
      | "L" <the §8.1 leaf> "Y" X[n(n+1)/2] LX[n(n−1)/2] LQ[n(n−1)/2]
```

`X`: the upper triangle of `X`, row-major (`i ≤ k`), signed integers (the value itself, no
scale). `LX`, `LQ`: the strict lower triangles of unit lower-triangular matrices, row-major
(`i > k`), signed integers at scale `D` (value `t/D`); the diagonal is 1 and not written.
Numbers and every other rule as §8.1 (at most 40 digits, no leading zeros, `-0` reads 0). Writer
`stab.to_lean_stab_text`, decoder `stab.parse_stab_text`.

### 19.6 Why it is sound (for the Lean proof)

Fix a leaf, `p` in its box, `v` its DC solution (§6), `J = DF(v)`, an admissible `C`.

- `J` lies in the forms with one symbol vector `ε ∈ [−1, 1]^Nt` and remainders `|P_ik| ≤ Jr_ik`
  (the tube pass's enclosure, as used by §13.10's `capW2_encl`); `C` lies in the box:
  `|C − Cc| ≤ Cr` entrywise (`capAdm_box`).
- `Q(J, C) := CᵀXJ + JᵀXC − 2σ·CᵀXC`. With `E = C − Cc`:
  `Q = Qc + Σ_s ε_s·(CX·J_s)⁺ + (CX·P)⁺ + (EᵀXJ)⁺ − 2σ·(EᵀXCc + CcᵀXE + EᵀXE)`, and each
  term after `Qc` is bounded entrywise by the matching term of `R`, so `|Q − Qc| ≤ R`.
- Gershgorin on the symmetric part: for real `x`, `xᵀ(Q − Qc)x ≥ −Σ_i d_i·x_i²`
  (`2|x_i x_k| ≤ x_i² + x_k²`), so `xᵀQx ≥ xᵀMx`.
- `pd_ok(M, L)` ⇒ `M ≻ 0`: `L` is unit lower triangular (det 1, invertible); for `x ≠ 0` take
  `y = L⁻ᵀx ≠ 0`, then `xᵀMx = yᵀKy ≥ Σ_i (K_ii − Σ_{j≠i}(|K_ij| + |K_ji|)/2)·y_i² > 0`.
  Likewise `X ≻ 0`.
- For complex `x = a + ib` and real symmetric `Q`, `x*Qx = aᵀQa + bᵀQb > 0` when `x ≠ 0`.
- If `C·y = 0` for a real `y ≠ 0` then `yᵀQy = 0`, contradicting `Q ≻ 0`: `C.det ≠ 0`.
- If `(J + sC)y = 0`, `y ≠ 0`, let `z = C·y` (`≠ 0`, `C` invertible); `J·y = −s·z` and
  `y*Qy = −2(Re s + σ)·z*Xz`; `y*Qy > 0` and `z*Xz > 0` give `Re s < −σ`.

### 19.7 Producer (untrusted) and figures

`stab.make_y`: at the forms' centre `Jc` and `Cc`, `A = −Cc⁻¹Jc`, solve
`(A + σI)ᵀP + P(A + σI) = −I`, `X = Cc⁻ᵀ·P·Cc⁻¹` (so `Q − 2σ·CᵀXC = I` at the centre), scaled to
`max |X_ij| ≈ 10¹⁵` and rounded; `LX`, `LQ` are the inverses of the float LDL factors of `X` and
of the exact `M`, rounded at scale `D`. `stab.refine`: a leaf without a passing `Y` is split at
the midpoint of the parameter whose two halves (fresh §6 leaves from `search.make_leaf`) have the
best worst normalised margin. Measured on `ota5_unity_cl` with `ota5_unity_stab_cox.toml` (full
ranges, Python reference, 1 thread): σ = 0: 38 leaves (the DC search's 34,
4 split once at `n.eta`), 36 kB of `NC6`, reference check 0.2 s; σ = 5·10⁷ rad/s: 56 leaves;
σ = 10⁸: 118 leaves, 112 kB, 0.7 s; σ = 1.5·10⁸: 885 leaves, 838 kB. The slowest closed-loop
pole at the leaf midpoints is about −2.08·10⁸ rad/s (float).

### 19.8 Lean checker and proof

Checker (core only, generic over the device record `C`): `NetCheck.Dev.checkStabCert C N R Sp σ s`
(`NetCheck/Dev/Stab.lean`): `parseYCert` (`NC6`, tree `YTree`), then `checkCoverStab`:
`specSignsOk`, `plainVals`, `layoutOk C N`, `rangesOk`, `0 < n`, `0 ≤ σ`, `0 ≤ coxN`,
`0 ≤ coxP` (the §19.2 structure items that do not depend on the leaf, checked once for the
cover; the verdict of the whole certificate is the same as with the reference's per-leaf order),
and every leaf by `checkStabLeaf` (`Dev.checkLeaf` with the spec and claim, `Stab.yShapeOk`,
then `Stab.yOk` on the summed tube forms `Stab.jforms` and `capCR C N L.regions`). Matrices are
`n × n` lists built by `Stab.tab`; `Stab.qc`, `Stab.qr`, `Stab.qm`, `Stab.pdOk` are §19.4's
`Qc`, `R`, `M`, `pd_ok`. Vectors: `NetCheckTests/StabV.lean` (`vectors.py stab`: exact `Qc`, `R`,
`M` of two leaves, the whole OTA certificate at σ = 0, 10⁸, 1.5·10⁸, 3·10⁸ and σ < 0, tampers,
`pdOk` and parser cases).

Proof: `NetSound.checkStabCert_soundM` (`AnalogLean/Net/Dev/StabSound.lean`, over
`Contract Md C` and `ContractC Kt Mc`): for every `p` of the ranges the DC solution `v` of the
leaf (spec, isolation) and `Net.StableAt2M Md Mc N p v σ`; at the reference model
`NetSound.checkStabCert_sound` (`Net.StableAt2`). The steps of §19.6 are
`Stab.jforms_decomp` (forms to `Jc + Σ ε_s·J_s + P`), `Stab.q_dom` (`|Q − Qc| ≤ R`),
`Stab.quad_ge_of_bound` (Gershgorin), `Stab.quad_pos_of_dominant` and
`Stab.quad_pos_of_congr` (`pd_ok`), `Stab.pencilStable_of_lyap` (invertibility of `C` and
`Re s < −σ` from the real and imaginary parts of `(J + sC)x = 0`; only `X`'s symmetry is used,
`pd_ok` needs none) and `Stab.yOk_sound`.

Bandwidth bridge: at the reference model `Net.MeetsBW2M level1tModel level1tCap`
is `Net.MeetsBW2` (`Net.meetsBW2M_level1t`, `AnalogLean/Net/Dev/BWBridge.lean`), through
`termStampU_meyerTerm`, `forall₂_transfer2` (one choice list, both sums) and
`capAdmUM_level1t`; on the three standard axioms. The bandwidth and peaking check is §20.

## 20. Closed-loop bandwidth and peaking

### 20.1 What a passing check means

Trusted statements (unchanged by this section): `Net.MeetsBW2 N p v k o f a b` and
`Net.MeetsBW2M` (`AnalogLean/Net/Dev/StabSem.lean`): `0 < f`, `0 < a`, `v` a DC solution, the
admissible pairs `(C, c_u)` non-empty, and for every admissible pair, with `z₀` the transfer
function from external parameter `k` to free node `o` at `ω = 0` (`z₀ ≠ 0`): `|H(jω)| ≥ a·|z₀|`
on `[0, 2π·f]`, `|H(jω)| ≤ b·|z₀|` for every `ω ≥ 0`, and the transfer exists at every
`ω ≥ 0`. A passing certificate gives, for every parameter point `p` of the ranges, the DC solution
`v` of the §6 leaf containing `p` (spec, claim, isolation), `StableAt2 N p v σ` (§19) and
`MeetsBW2 N p v src out f a b`, at that same `v`. The stability conjunct is part of every
bandwidth statement (`MeetsBW2` alone says nothing for an unstable loop).

Module template (reference model):

```
theorem bw :
    (∃ p : Net.Params nx, p.In ranges) ∧
    ∀ p : Net.Params nx, p.In ranges → ∃ v : Fin n → ℝ,
      Net.IsDCSolution netlist p v ∧ Net.MeetsSpec netlist spec p v ∧
      (∀ v' : Fin n → ℝ, Net.IsDCSolution netlist p v' →
        (∀ i, |v' i - v i| ≤ (spec.rad i : ℝ)) → v' = v) ∧
      Net.StableAt2 netlist p v stabSpec.sigma ∧
      Net.MeetsBW2 netlist p v bwSpec.src bwSpec.out (bwSpec.f : ℝ) bwSpec.a bwSpec.b :=
  NetSound.checkBWCert_sound netlist ranges spec stabSpec.sigma bwSpec bcert bchecked
```

### 20.2 Inputs

`NetCheck.BWSpec n nx`: `src : Fin nx` (the source, an external parameter), `out : Fin n` (a free
node), `f` (Hz), `a`, `b` (exact rationals); the §19 `σ` (`StabSpec`). dB rules (front end): a
claim "within `x` dB to `f`" takes `a = ⌈10^(−x/20)·10⁴⌉/10⁴`, "peaking at most `y` dB" takes
`b = ⌊10^(y/20)·10⁴⌋/10⁴`; the module docstring prints the dB values of the rationals rounded
conservatively. Structure (once for the cover; failure `structure`): §19's items (`specSignsOk`,
`plainVals`, `layoutOk`, `rangesOk`, `0 < n`, `0 ≤ σ`, `coxN ≥ 0`, `coxP ≥ 0`), `0 < f`,
`0 < a ≤ 1`, `1 ≤ b`, and the source as the form-2 gain source (`bwSrcOk`): used by exactly one source
(`extUses = 1`), not a ranged `λ0`, free of the record's model parameters (`Dev.modelFree`).

### 20.3 The system

At a DC solution `v`, `J = DF(v)` and `b = ∂F/∂u_src`; for an admissible pair `(C, c_u)` the
transfer `x` solves `(J + jωC)·x = −(b + jω·c_u)` and `H = x_out` (`TransferAtCM`). The checker
uses the leaf's tube forms: `J` as the unbroken tube `jac` (`circuitForms.jac`, as gain form 2),
`r = −b` as `srcR src` (as gain form 2), `C` in the §13.10 box `(Cc, Cr) = capCR N L.regions`,
and `c_u` in the box `(cuc, cur) = cuCR N src L.regions`: the capacitors of `capsR` (same tags)
with the rail weight `ρ(a) = 1` if `a` is a rail driven by `ext src`, else 0,

- `cuc_i = Σ 10⁶·c·(w_a(i) − w_b(i))·(ρ_a − ρ_b)`,
- `cur_i = Σ 10⁶·r·|w_a(i) − w_b(i)|·|ρ_a − ρ_b|` (exact µF).

Every admissible pair under the guards of the tags has `C` in `Cc ± Cr` and `c_u` in `cuc ± cur`
(the same Meyer box; the two boxes are used independently, which is sound).

Why the refusals: `MeetsBW2` itself is false for `f ≤ 0` and `a ≤ 0` (its first two conjuncts).
For `a > 1` and `b < 1` it is false as well, through `ω = 0` (the band and peak clauses at
`ω = 0` give `a·|z₀| ≤ |z₀|` and `|z₀| ≤ b·|z₀|` with `z₀ ≠ 0`, since the transfer at a given
`ω` is unique: `J`, `b` are derivatives and the system is invertible); the checker refuses them
explicitly instead of relying on that argument.

Ranges file: `[spec.bw]` with `source = "<source name>"`,
`out = "<node name>"`, `f_hz = <number>`, `droop_db = <x ≥ 0>`
(`a = ⌈10^(−x/20)·10⁴⌉/10⁴`), `peak_db = <y ≥ 0>` (`b = ⌊10^(y/20)·10⁴⌋/10⁴`); required together
with `[spec.stab] sigma_rad_s`; the loader refuses a missing or extra key. Module docstring and
audit print `f` in Hz, `a` and `b` as ratios and in dB, the source and output by name, `σ`, and
the sentence that the peaking bound is relative to the DC gain at the same operating point.

Real `2n` systems (real parts first, `K·z = −r_bw`):
- `ω` slice `[ω_a, ω_b]`: `[[J, −ωC], [ωC, J]]·z = (−b, −ω·c_u)`; entries `A = sliceA2` (§13.10)
  and `bv = sliceB(r) ++ cuOmega`, where `cuOmega` has, for every `i` with `cuc_i ≠ 0` or
  `cur_i ≠ 0`, the entry `(n + i, neg W)` with `W = add(qc(ωc·cuc_i), qw(ωr·cuc_i, Lt))` (the
  §13.10 `ωC` entry form, `ωc`, `ωr` as `sliceA2`), remainder `+ ceil_div(ω_b·cur_i.num·D,
  cur_i.den)` when `cur_i ≠ 0`;
- `μ` slice `[μ_a, μ_b]·10⁻¹⁵` s/rad (`ω = 1/μ`): dividing by `jω`,
  `[[C, μJ], [−μJ, C]]·z = (−c_u, μ·b)`; entries `A = muA2` (§13.11) and `bv = muB(r) ++ cuMu`,
  where `cuMu` has, for every `i` with `cuc_i ≠ 0` or `cur_i ≠ 0`, the entry `(i, neg W)` with
  `W = qc(cuc_i)`, remainder `+ ceil_div(cur_i.num·D, cur_i.den)` when `cur_i ≠ 0`.

### 20.4 The leaf check

Per leaf, in order (first failure wins):

1. The §19.4 leaf check (the §6 leaf with spec and claim, then `Y`).
2. Slice lists (failure `bw-slices`): `slicesOk(f, ω)` (§13.3: rising from 0, `m ≥ 1`,
   `ω_m·10000·fd ≥ 2·31416·fn`) and `pmSlicesOk(ω, μ)` (§13.11: `μ` rising from 0, `k ≥ 1`,
   `μ_k·ω_m ≥ 10¹⁵`).
3. Every slice, `ω` and `μ`: §13.5 (Gauss–Jordan on the centres; failure `freq-singular`) and the
   §13.6 tube and row comparisons (`pmEncl`; failures `freq-*`), giving `(x̃, u)` at scale `D`.
4. Verdicts on squared magnitudes at scale `D²`, `o = out`:
   `ℓ = δ(x̃_o, u_o)² + δ(x̃_{n+o}, u_{n+o})²` (`δ` of §13.6; `ℓ/D² ≤ |H|²` on the slice) and
   `h = (|x̃_o| + u_o)² + (|x̃_{n+o}| + u_{n+o})²` (`|H|² ≤ h/D²`).
   `(ℓ₀, h₀)` are those of the FIRST `ω` slice `[0, ω_1]`, which contains `ω = 0`, so they
   enclose `|z₀|²`. Checks:
   - `ℓ₀ > 0` (`z₀ ≠ 0`; failure `bw-z0`);
   - band (failure `bw-band`): `an²·h₀ ≤ ad²·ℓ` on every `ω` slice `[ω_{j−1}, ω_j]` with
     `ω_{j−1}·10000·fd < 2·31416·fn` (the §13.11 UGF prefix: every slice meeting `[0, 2π·f]`
     starts below `2·3.1416·f`);
   - peak (failure `bw-peak`): `bd²·h ≤ bn²·ℓ₀` on every `ω` slice and every `μ` slice, the first
     included.
   `a > 0` and `b ≥ 0` make the squared comparisons equivalent to `a·|z₀| ≤ |H|` and
   `|H| ≤ b·|z₀|` on the enclosures.

**Known limit.** The checker's `z₀` is enclosed per leaf (over the leaf's parameter box and
tube), and the peak test compares every slice's upper bound with the lower bound of `|z₀|`, so
`b` must exceed 1 by the per-leaf spread of the DC gain plus the enclosure widths: a peaking
claim near 0 dB does not pass. Measured on `ota5_unity_cl` (σ = 10⁸ certificate, leaf 0):
`|z₀|² ∈ [0.909, 1.069]`, so `b ≳ 1.09` (0.7 dB) before any true peaking; finer leaves shrink
the spread. The producer keeps `ω_1` small.

### 20.5 Certificate text (`NC7`)

```
cert := "NC7" n m nmos tree
tree := "S" dim cut tree tree
      | "L" <the §8.1 leaf> "Y" X LX LQ "W" m ω_1 … ω_m "U" k μ_1 … μ_k
```

`Y` exactly as §19.5, `W` exactly as §13.8, `U` exactly as §13.11. Other rules as §8.1.

### 20.6 Why it is sound (for the Lean proof)

Fix a leaf, `p` in its box, `v` its DC solution (§6), an admissible pair `(C, c_u)`.
- `C` is in `Cc ± Cr` (`capAdmM_boxM`) and `c_u` in `cuc ± cur` (`capAdmUM_cuBoxM`: Meyer's
  terminal matrix is the three two-terminal stamps, `termStampU_meyerTerm`; the contract's Meyer
  box, as for `C`).
- On a slice the entries enclose the system at every `ω` (or `μ`) of the slice: the matrix as in
  §13.10/§13.11 (`sliceA2_jok`, `muA2_jok`), `b` as in §13.4/§13.11 (`sliceB_rok`, `muB_rok`),
  `c_u` by the `ωC` entry form (`capW2_encl`) and the `μ` capacitance entry form
  (`muCapW_encl`).
- The enclosure (`encl_solve`) gives an invertible `K` and `z` within `u` of `x̃`; reading
  `x = z_re + j·z_im` solves `(J + jωC)x = −(b + jω·c_u)` (`acM_of_bw_slice`; for `μ` through
  `acM_mu`, `μ·ω = 1`), so `H = x_out` with real and imaginary parts in the rectangle and
  `ℓ/D² ≤ |H|² ≤ h/D²` (`magLH_sound`).
- Cover: the `ω` slices chain from 0 to `ω_m ≥ 2·3.1416·f > 2π·f`; every `ω > ω_m` has
  `1/ω ∈ (0, μ_k·10⁻¹⁵]` (`inv_mem_tail`), covered by the `μ` slices. A slice containing some
  `ω ≤ 2π·f` starts below `2·3.1416·f` (`π < 3.1416`), so it carries the band test.

### 20.7 Lean checker and proof

Checker (core only, generic over the record `C`): `NetCheck.Dev.checkBWCert C N R Sp σ W s`
(`NetCheck/Dev/BW.lean`): `parseWCert` (`NC7`, tree `WTree`), `checkCoverBW` (structure, then
every leaf by `checkBWLeaf` = `checkStabLeaf` and `bwLeafOk`); `Dev.cuCR`, `BW.cuOmega`,
`BW.cuMu`, `BW.sliceMag`, `BW.magLH`, `BW.bandOk`, `BW.peakOk`, `BW.slicesBW`. Hand vectors:
`NetCheckTests/BWHand.lean` (the `c_u` box of `ota5_unity_cl` for both rails and a triode tag;
the slice stage on a one-node RC system with feedthrough, passes and five rejections).

Proof: `NetSound.checkBWCert_soundM` (`AnalogLean/Net/Dev/BWSound.lean`, over `Contract Md C`
and `ContractC Kt Mc`): for every `p` of the ranges the DC solution `v` of the leaf (spec,
isolation), `Net.StableAt2M Md Mc N p v σ` and `Net.MeetsBW2M Md Mc N p v W.src W.out f a b`; at
the reference model `NetSound.checkBWCert_sound` (`StableAt2`, `MeetsBW2`, through
`stableAt2M_level1t` and `meetsBW2M_level1t`). The `c_u` box: `BWBox.lean` (`cuCR_okM`,
`capAdmUM_cuBoxM`); one slice: `BWSlice.lean` (`acM_of_bw_slice`, `transferAtCM_of_slice`,
`magLH_sound`, `bandOk_sound`, `peakOk_sound`, `cuOmega_rok`, `cuMu_rok`); the leaf:
`meetsBW2M_of_leaf`. All on the three standard axioms. Python reference `gen/net/bw.py`, vectors
`gen/net/bw_vectors.py`; module `Ota5UnityBw25Cox`.

## 21. The Lean checker as the search's gate

### 21.1 What it is, and what it is not

The search and `prove` decide which leaves and certificates to keep by asking the Lean checker
itself: the NetCheck functions compiled into an executable (`netcheck`, built by `lake`), not
a Python copy of them. The executable is an oracle for the search only. A result is still the
generated module passing `lake build`, where `native_decide` (or the kernel) evaluates the
same checker on the module's own definitions and the soundness theorems turn that into the
circuit statement. A bug in the executable's parser or loop can therefore cost a rejected or
missing module, never a wrong theorem: nothing the executable says enters a proof.

The executable calls the very functions the theorems use (`checkLeaf`, `checkGLeaf`,
`checkCert`, `checkGCert`, and a device model's variants, such as the PVT-box `checkCertC` /
`checkGCertC`), with no reimplementation. Its parser and loop live in their own Lean library
outside `NetCheck/`, whose core-only rules and word grep (`scripts/word_grep.py`) are unchanged.

### 21.2 Protocol

One resident process per search process; requests are answered in order with one line each.

    request := OP ARGS... NBYTES "\n" PAYLOAD          (PAYLOAD: NBYTES bytes of UTF-8)
    reply   := "ok" [WINDOWS] | "fail" [STAGE] | "err" MESSAGE

- `CIRCUIT name NBYTES`: Lean source with `netlist`, `ranges`, `spec` and, with a gain spec,
  `gainSpec`, exactly as the theorem module defines them (writer: `leanexe.circuit_source`,
  which reuses `vectors.lean_inputs`, `lean_spec`, `lean_gain`). The executable elaborates it
  inside `namespace name`. During a search the claim is not known yet, so `spec` has every
  window `[−10^6, 10^6]` V and every radius 0. `checkLeaf` does not run `specSignsOk`, so a
  zero radius is allowed there.
- `LEAF dc|gain NBYTES`: a line `B lo_0 hi_0 … lo_{m−1} hi_{m−1}` (the leaf's box, fixed point
  at D), then a one-leaf certificate text (§8.1 for dc, NC2 §8.4 for gain). The reply `ok` is
  followed by the 2·n node windows over the tube (lo hi per node, node order, at D); the claim
  is made of them (§7), and the isolation radii come from w. The reply `fail` names the first
  false conjunct: structure, region, contraction, self-map, spec, claim or gain.
- `CERT nc1|nc2 NBYTES`: a whole certificate text; `ok` iff `checkCert` / `checkGCert` (or the
  model's variant) accepts it over the circuit's ranges and spec.
- `QUIT 0`: no reply; the process exits.

### 21.3 Gate sites

`search.process_box` sends every float-accepted leaf (`LEAF`) and keeps it only on `ok`. After a
complete search, the claim is built from the executable's windows, and the claim file is written
only when `CERT` with that claim is `ok`. `prove` (the rows of `gen/net/routing.py`'s table whose gate is the executable: DC and gain
over the reference model and over PVT-box fits, forced coordinates, fitted-device gain) does the
same before it writes a module; the Python reference's verdicts (`cert.check_cover`, `vectors.py_verdict`,
`py_gain_verdict`) are not called on this path. The Python integer checker is DEPRECATED (user
ruling 2026-12-14): `ANALOG_GATE=python-reference` is refused with exit 7, and only the
checker's own unit tests (pytest marker `deprecated_pyref`) call it. Which gate judges which (device model, kind) pair is one table,
`gen/net/routing.py`; a pair without a row is unsupported (exit 6), never sent to another
pair's checker. The extended netlists use the executable's x kinds: `xdc`/`xnc1` for diodes,
offsets and variables, `xwdc`/`xwnc1` with a difference window, and `xgain`/`xnc2`. For UGF,
PM, crossover, stability and bandwidth, the search's DC or DC+gain leaves go to the executable.
The module's whole certificate has a CERT kind given by the checker the module states
(`FINAL_CERT`: `nc4`, `nc4-2`, `nc5`, `nc5x`, `nc6`, `nc7`), and the module's `EVAL` decides.
Under the Lean gate, a row that names the Python reference for any stage is unsupported (exit
6). These are the demonstration models' rows (`routing.unsupported_under_lean()`, which
acceptance lists by name). The Python reference never decides there:
`routing.require_reference`, called first by `cert.check_cover`, `check_cover_parallel` and
every `py_*_verdict`, raises under the Lean gate.

### 21.4 Test vectors

`python -m gen.net.exe_vectors write OUT.jsonl` builds request streams from the shipped modules
(by default Ota5Unity for DC and Ota5UnityGain for gain), each with its expected reply:
- the circuit source, which is checked to occur verbatim in the module;
- the module's certificate (ok);
- its first leaves with their boxes (ok, with windows);
- a leaf and a certificate whose tube is shrunk to w = 1 (fail);
- four malformed leaf payloads (err).
`python -m gen.net.exe_vectors run OUT.jsonl` runs them against `NETCHECK_EXE`.

### 21.5 Module verdicts (EVAL) and the acceptance path

Every command that writes a module (`prove`, `states`, `states3`, `confine`, `dead`) sends it
to `EVAL <namespace>` first, and writes nothing unless the reply is `ok`. The payload holds three
things: the module's NetCheck imports, the definitions of the module and of the cert modules it
imports, and `def gateVerdict : Bool`. That definition is the conjunction of the left-hand sides
of the module's `…checked : E = true` theorems, which are the expressions its `native_decide`
evaluates. The executable elaborates the payload inside `namespace <namespace>` and evaluates
`gateVerdict`. A shard part's definitions belong to the main module's own namespace, so they are
not wrapped again. Another module's definitions go in its own namespace there.

The currency step of `scripts/acceptance.sh` (`prove --check`, `states --lean-check`,
`states3 --lean-check`, `confine --lean-check`, `dead --check`) runs with `ANALOG_GATE=lean`
and this tree's `lake build netcheck`. For each module it does three things:
- it checks the input hashes;
- it regenerates the module byte for byte, with the module's written claim and its embedded
  certificate;
- it takes the verdict from the module's `EVAL`.

On this path the Python integer checker (`cert.check_cover`, the `py_*_verdict` functions, the
states, confine and shard reference checks) is not called. A written claim that the certificate
does not support fails the `EVAL`, and a non-positive radius is refused. Whether the written
claim is the tightest one the certificate supports is not checked, because it is not a
soundness property.
