import NetCheck.Freq

/-!
# Netlist checker: frequency stage S3, phase margin (spec §13.11)

`checkPMCert2 N R Sp G P s` (Python reference `gen/net/freq.py`, §13.11). Capacitances are S2's
(`capCR`, §13.10); an S1 netlist is the case `coxN = coxP = 0`. Verdicts only.

Per leaf: the gain leaf check (§9.5), the list checks, every `ω` slice (the system of §13.4 with
S2 capacitances, `sliceA2`/`sliceB`) and every `μ` slice (`μ = 1/ω`, the system
`[[C, μM], [−μM, C]]·[xr; xi] = [0; −μ·r]`, `muA2`/`muB`). Per slice one preconditioner `K`
and one `B2`; the enclosure `pmEncl` (§13.5–13.6) of the axis right-hand side `b`, then:
* the UGF test (`ugfOk`) on an `ω` slice of the UGF prefix (when `P.f = some f`);
* the PM verdict `pmAxisOk` on the box of `T = σ·x̃_o ± u` (`|T|²_hi < 1` or one of the two
  sector conditions), or, if it fails, the rotated verdict: `(a, b)` the direction of `σ·x̃` normalised to
  `max(|a|, |b|) = 10⁴` (`rotPair`, §13.11; any integers with `a² + b² > 0` are sound), the enclosure of the right-hand side
  `(a − jb)·b` (`rotB`, exact, `Form.smul`) with the same `K`, `B2`, giving the box of `T' = (a − jb)·T`;
  `pmRotOk`: `|T'|²_hi < (a² + b²)·D²`, or one sector condition at all four corners of
  `T'·(a + jb)` (the direction of `T`).

Not imported by `NetCheck.lean`.
-/

namespace NetCheck

/-! ## Types -/

/-- The PM spec (§13.11): the margin `arctan t` (`t > 0`, exact rational) and, for the combined
check, the UGF frequency `f` (Hz). The break device is the gain spec's (form 1). -/
structure PMSpec where
  t : Rat
  f : Option Rat
  deriving DecidableEq, Repr

/-- PM cover tree: the gain tree with every leaf carrying its `ω` slice ends `ω_1 … ω_m`
(rad/s) and `μ` slice ends `μ_1 … μ_k` (units of `10⁻¹⁵` s); `ω_0 = μ_0 = 0` implicit. -/
inductive PTree
  | split (dim : Nat) (cut : Int) (lo hi : PTree)
  | leaf (d : LeafData) (g : GainData) (ws mus : List Nat)
  deriving DecidableEq, Repr

/-! ## Structure and the slice lists -/

/-- §13.11 structure: `ugfStructureOk2` with `f` (or `1` without `[spec.ugf]`: only `f > 0` is
read from it), `t > 0`, and the gain bound `G.min ≥ 1` (as `den ≤ num`), so that the gain
conclusion gives `|T(0)| ≥ 1` and the phase part is not vacuous. -/
def pmStructureOk2 {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (P : PMSpec) : Bool :=
  ugfStructureOk2 N G ⟨P.f.getD 1⟩ && decide (0 < P.t) &&
    decide ((G.min.den : Int) ≤ G.min.num)

/-- `μ` slice ends are integers in units of `10⁻¹⁵` s. -/
def muScale : Nat := 1000000000000000

/-- §13.11 list checks: both lists non-empty and rising from `0`, `μ_k·ω_m ≥ 10¹⁵`. -/
def pmSlicesOk (ws mus : List Nat) : Bool :=
  match ws.getLast?, mus.getLast? with
  | some wm, some mk => risingFrom 0 ws && risingFrom 0 mus && decide (muScale ≤ mk * wm)
  | _, _ => false

/-- The `ω` slice starting at `wa` is in the UGF prefix: `wa·10000·fd < 2·31416·fn`. -/
def inUgfPrefix (f : Rat) (wa : Nat) : Bool :=
  decide ((wa : Int) * 10000 * (f.den : Int) < 2 * 31416 * f.num)

/-! ## The `μ` system -/

/-- `μ·F` for `μ = mc + mr·ε_μ` (`ε_μ` at symbol `Lt`; `F` of length `Lt`): `scale(lift1 F,
mc)`, then the coefficient of `ε_μ` is `rnd(mr·F.c)` (remainder `+1` if inexact) and the
remainder grows by `⌈mr·(Σ|F.a| + F.r)⌉` (the products `ε_μ·ε_k`, `ε_μ·remainder`). -/
def muMulF (Lt : Nat) (mc mr : Rat) (F : Form) : Form :=
  let P := (lift1 F (Lt + 1)).scale mc.num (mc.den : Int)
  let v := rnd (mr.num * F.c) (mr.den : Int)
  ⟨P.c, P.a.set Lt v.1,
    P.r + (if v.2 = 0 then 0 else 1) +
      ceilDiv (mr.num * (sumAbs F.a + F.r)) (mr.den : Int)⟩

/-- The `C` entries of a `μ` slice: for every `(i, k)` with `Cc ≠ 0` or `Cr ≠ 0`, `W = qc(Cc)`
(remainder `+ ⌈Cr·D⌉` when `Cr ≠ 0`; no frequency factor) at `(i, k)` and `(n + i, n + k)`. -/
def muCapEntries (n Lt : Nat) (Cc Cr : List (List Rat)) : List (Nat × Nat × Form) :=
  (List.range n).flatMap fun i => (List.range n).flatMap fun k =>
    let c := (Cc.getD i []).getD k 0
    let cr := (Cr.getD i []).getD k 0
    if c = 0 ∧ cr = 0 then []
    else
      let W0 := qc c (Lt + 1)
      let W : Form :=
        if cr = 0 then W0 else ⟨W0.c, W0.a, W0.r + ceilDiv (cr.num * D) (cr.den : Int)⟩
      [(i, k, W), (n + i, n + k, W)]

/-- The sum (exact, `Form.add`) of the entries of `M` at `(i, k)`, from `const 0 Lt`. -/
def mergeAt (Lt : Nat) (M : List (Nat × Nat × Form)) (i k : Nat) : Form :=
  M.foldr (fun e acc => if e.1 = i ∧ e.2.1 = k then Form.add e.2.2 acc else acc) (Form.const 0 Lt)

/-- `M` with its entries summed per position `(i, k)`, `i, k < n` (one entry per position that
has any). The `μ` products are formed from these sums (§13.11: `μ·(Σ entries at (i, k))`). -/
def mergeM (n Lt : Nat) (M : List (Nat × Nat × Form)) : List (Nat × Nat × Form) :=
  (List.range n).flatMap fun i => (List.range n).flatMap fun k =>
    if M.any (fun e => e.1 = i ∧ e.2.1 = k) then [(i, k, mergeAt Lt M i k)] else []

/-- The sum (exact) of the entries of `r` at row `i`, from `const 0 Lt`. -/
def mergeRAt (Lt : Nat) (r : List (Nat × Form)) (i : Nat) : Form :=
  r.foldr (fun e acc => if e.1 = i then Form.add e.2 acc else acc) (Form.const 0 Lt)

/-- `r` with its entries summed per row `i < n`. -/
def mergeR (n Lt : Nat) (r : List (Nat × Form)) : List (Nat × Form) :=
  (List.range n).flatMap fun i =>
    if r.any (fun e => e.1 = i) then [(i, mergeRAt Lt r i)] else []

/-- The `μ` slice `[ma, mb]·10⁻¹⁵` s: `A = [[C, μM], [−μM, C]]` (entries; `M` summed per
position first). -/
def muA2 (n Lt : Nat) (M : List (Nat × Nat × Form)) (Cc Cr : List (List Rat)) (ma mb : Nat) :
    List (Nat × Nat × Form) :=
  let mc : Rat := ((ma + mb : Nat) : Rat) / (2 * muScale)
  let mr : Rat := ((mb - ma : Nat) : Rat) / (2 * muScale)
  muCapEntries n Lt Cc Cr ++
    (mergeM n Lt M).map (fun e => (e.1, n + e.2.1, muMulF Lt mc mr e.2.2)) ++
    (mergeM n Lt M).map (fun e => (n + e.1, e.2.1, (muMulF Lt mc mr e.2.2).neg))

/-- The `μ` slice's right-hand side: rows `0..n−1` zero (no entries), row `n + i` is
`neg(μ·r_i)` (`r` summed per row first). -/
def muB (n Lt : Nat) (r : List (Nat × Form)) (ma mb : Nat) : List (Nat × Form) :=
  let mc : Rat := ((ma + mb : Nat) : Rat) / (2 * muScale)
  let mr : Rat := ((mb - ma : Nat) : Rat) / (2 * muScale)
  (mergeR n Lt r).map fun e => (n + e.1, (muMulF Lt mc mr e.2).neg)

/-! ## The rotated right-hand side -/

/-- `(a − jb)·z` for the right-hand side `z` (entries; real part rows `< n`, imaginary part rows
`n..2n−1`), exact: a real-part entry `F` at `k` gives `a·F` at `k` and `−b·F` at `n + k`; an
imaginary-part entry `F` at `n + i` gives `b·F` at `i` and `a·F` at `n + i`. -/
def rotB (n : Nat) (a b : Int) (z : List (Nat × Form)) : List (Nat × Form) :=
  z.flatMap fun e =>
    if e.1 < n then [(e.1, Form.smul a e.2), (n + e.1, Form.smul (-b) e.2)]
    else [(e.1 - n, Form.smul b e.2), (e.1, Form.smul a e.2)]

/-- The rotation scale `R = 10⁴` (§13.11). -/
def rotR : Int := 10000

/-- The rotation (§13.11): with `T̃ = (σ·x̃_o, σ·x̃_{n+o})` and `g = max(|T̃r|, |T̃i|)`,
`(a, b) = (rnd(R·T̃r, g).q, rnd(R·T̃i, g).q)`, so `max(|a|, |b|) = R` when `g > 0`; when `g = 0`
both are `0` and the slice fails the test `a² + b² > 0`. -/
def rotPair (n o : Nat) (σ : Int) (x : List Int) : Int × Int :=
  let Tr := σ * x.getD o 0
  let Ti := σ * x.getD (n + o) 0
  let g := max (iabs Tr) (iabs Ti)
  ((rnd (rotR * Tr) g).1, (rnd (rotR * Ti) g).1)

/-! ## The verdicts -/

/-- `max(lo², hi²)`. -/
def sqHi (lo hi : Int) : Int := max (lo * lo) (hi * hi)

/-- The axis verdict (`PMVerdict t` on the box of `T = σ·x̃ ± u`, scale `D`): `|T|²_hi < D²`,
or `lr·tn + li·td > 0`, or `lr·tn − hi·td > 0`. -/
def pmAxisOk (n o : Nat) (σ : Int) (t : Rat) (x u : List Int) : Bool :=
  let Tr := σ * x.getD o 0
  let Ti := σ * x.getD (n + o) 0
  let lr := Tr - u.getD o 0
  let hr := Tr + u.getD o 0
  let li := Ti - u.getD (n + o) 0
  let hi := Ti + u.getD (n + o) 0
  decide (sqHi lr hr + sqHi li hi < D * D) || decide (0 < lr * t.num + li * (t.den : Int)) ||
    decide (0 < lr * t.num - hi * (t.den : Int))

/-- The rotated verdict on the box of `T' = σ·ỹ ± v` (`T' = (a − jb)·T`): `|T'|²_hi < (a² +
b²)·D²`, or at all four corners `(X, Y)` the point `(aX − bY, aY + bX)` (a positive multiple of
`T`) satisfies one sector condition. -/
def pmRotOk (n o : Nat) (σ a b : Int) (t : Rat) (y v : List Int) : Bool :=
  let Tr := σ * y.getD o 0
  let Ti := σ * y.getD (n + o) 0
  let ur := v.getD o 0
  let ui := v.getD (n + o) 0
  let cs : List (Int × Int) :=
    [(Tr - ur, Ti - ui), (Tr - ur, Ti + ui), (Tr + ur, Ti - ui), (Tr + ur, Ti + ui)]
  let ps := cs.map fun c => (a * c.1 - b * c.2, a * c.2 + b * c.1)
  decide (sqHi (Tr - ur) (Tr + ur) + sqHi (Ti - ui) (Ti + ui) < (a * a + b * b) * (D * D)) ||
    ps.all (fun q => decide (0 < q.1 * t.num + q.2 * (t.den : Int))) ||
    ps.all (fun q => decide (0 < q.1 * t.num - q.2 * (t.den : Int)))

/-! ## One slice -/

/-- §13.5–13.6 for the right-hand side `b` with a given `K` and `B2`: `(x̃, u)` when the tube
exists and passes (`u > 0`, the row comparisons), else `none`. -/
def pmEncl (m Lt : Nat) (K B2 : List (List Int)) (A : List (Nat × Nat × Form))
    (b : List (Nat × Form)) : Option (List Int × List Int) :=
  let x := xTilde m K b
  let R3 := gainRg m (Lt + 1) ⟨K, x, []⟩ A b
  match tubeU m B2 R3 with
  | none => none
  | some u =>
    if u.length == m && u.all (fun z => decide (0 < z)) && gainRowsOk m B2 R3 u then some (x, u)
    else none

/-- One slice of system `(A, b)`: the preconditioner, the axis enclosure, the UGF test when
`ugf`, then the axis verdict or the rotated one. -/
def pmSliceOk (n Lt o : Nat) (σ : Int) (t : Rat) (ugf : Bool) (A : List (Nat × Nat × Form))
    (b : List (Nat × Form)) : Bool :=
  let m := n + n
  match gaussJordan m (centreMat m A) with
  | none => false
  | some K =>
    let B2 := boundBOf m (Lt + 1) K A
    match pmEncl m Lt K B2 A b with
    | none => false
    | some (x, u) =>
      (!ugf || ugfOk n o σ x u) &&
        (pmAxisOk n o σ t x u ||
          (let ab := rotPair n o σ x
           decide (0 < ab.1 * ab.1 + ab.2 * ab.2) &&
             match pmEncl m Lt K B2 A (rotB n ab.1 ab.2 b) with
             | none => false
             | some (y, v) => pmRotOk n o σ ab.1 ab.2 t y v))

/-- Every `ω` slice `[ω_{k}, ω_{k+1}]` from `ω_0 = prev` (UGF test on the prefix when
`f = some f`). -/
def omegaPass2 (n Lt o : Nat) (σ : Int) (P : PMSpec) (M : List (Nat × Nat × Form))
    (r : List (Nat × Form)) (Cc Cr : List (List Rat)) : Nat → List Nat → Bool
  | _, [] => true
  | p, w :: ws =>
    pmSliceOk n Lt o σ P.t (match P.f with | some f => inUgfPrefix f p | none => false)
        (sliceA2 n Lt M Cc Cr p w) (sliceB Lt r) &&
      omegaPass2 n Lt o σ P M r Cc Cr w ws

/-- Every `μ` slice from `μ_0 = prev`. -/
def muPass2 (n Lt o : Nat) (σ : Int) (t : Rat) (M : List (Nat × Nat × Form))
    (r : List (Nat × Form)) (Cc Cr : List (List Rat)) : Nat → List Nat → Bool
  | _, [] => true
  | p, w :: ws =>
    pmSliceOk n Lt o σ t false (muA2 n Lt M Cc Cr p w) (muB n Lt r p w) &&
      muPass2 n Lt o σ t M r Cc Cr w ws

/-! ## Leaf, cover, certificate -/

/-- The PM stage of a leaf: list checks (and §13.3's with `f`), every `ω` and `μ` slice of the
leaf's form-1 gain system with the leaf's S2 capacitances. -/
def pmLeafOk2 {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (P : PMSpec) (B : Box)
    (L : LeafData) (ws mus : List Nat) : Bool :=
  let CR := capCR N L.regions
  pmSlicesOk ws mus && (match P.f with | some f => slicesOk f ws | none => true) &&
    omegaPass2 n (tubeLt N) (gainOut N G) (gainSg G) P (gainM N G B L) (gainR N G B L)
      CR.1 CR.2 0 ws &&
    muPass2 n (tubeLt N) (gainOut N G) (gainSg G) P.t (gainM N G B L) (gainR N G B L)
      CR.1 CR.2 0 mus

/-- The leaf check with the PM: the DC leaf check, the gain stage, the PM stage. -/
def checkPMLeaf2 {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (Sp : Spec n)
    (G : GainSpec n) (P : PMSpec) (g : GainData) (ws mus : List Nat) : Bool :=
  checkGLeaf N B L Sp G g && pmLeafOk2 N G P B L ws mus

/-- A PM tree over box `B` with at most `k` more splits on the path. -/
def checkPTree2 {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n)
    (P : PMSpec) : Nat → PTree → Box → Bool
  | _, .leaf d g ws mus, B => checkPMLeaf2 N B d Sp G P g ws mus
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkPTree2 N Sp G P k lo (lowerBox B dim cut) &&
      checkPTree2 N Sp G P k hi (upperBox B dim cut)

/-- The PM cover check: structure, ranges, the tree from the root box. -/
def checkCoverPM2 {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (P : PMSpec) (t : PTree) : Bool :=
  specSignsOk N Sp && decide (0 < G.min.num) && N.plainVals && pmStructureOk2 N G P && rangesOk R && checkPTree2 N Sp G P Parse.maxSplits t (rootBox R)

namespace Parse

/-- The magic token, `NC5`. -/
def magicPM : Tok := [78, 67, 53]

/-- The `μ` slice ends of a leaf: `"U" k μ_1 … μ_k`. -/
def muSlices (ts : List Tok) : Option (List Nat × List Tok) :=
  match ts with
  | t :: tk :: rest =>
    if t == [85] then  -- "U"
      match natTok tk with
      | some k => takeNats k rest []
      | none => none
    else none
  | _ => none

/-- One PM tree in prefix order and the remaining tokens (as `utree`, each leaf followed by its
`μ` list). -/
def ptree (n m nmos : Nat) : Nat → List Tok → Option (PTree × List Tok)
  | _, [] => none
  | k, t :: ts =>
    if t == [76] then  -- "L"
      match leaf n m nmos ts with
      | none => none
      | some (d, rest) =>
        match gainData n rest with
        | none => none
        | some (g, rest) =>
          match slices rest with
          | none => none
          | some (ws, rest) =>
            match muSlices rest with
            | some (mus, rest) => some (.leaf d g ws mus, rest)
            | none => none
    else if t == [83] then  -- "S"
      match k, ts with
      | k + 1, td :: tc :: rest =>
        match natTok td, intTok tc with
        | some dim, some cut =>
          match ptree n m nmos k rest with
          | none => none
          | some (lo, rest) =>
            match ptree n m nmos k rest with
            | none => none
            | some (hi, rest) => some (.split dim cut lo hi, rest)
        | _, _ => none
      | _, _ => none
    else none

end Parse

/-- Parse the UTF-8 bytes of a PM certificate (`NC5`); `none` on any malformed input. -/
def parsePMBytes (bs : List UInt8) : Option PTree :=
  match Parse.tokenize bs [] [] with
  | magic :: tn :: tm :: tk :: rest =>
    if magic == Parse.magicPM then
      match Parse.natTok tn, Parse.natTok tm, Parse.natTok tk with
      | some n, some m, some nmos =>
        match Parse.ptree n m nmos Parse.maxSplits rest with
        | some (t, []) => some t
        | _ => none
      | _, _, _ => none
    else none
  | _ => none

/-- Parse a PM certificate text (`NC5`). -/
def parsePMCert (s : String) : Option PTree := parsePMBytes s.toByteArray.data.toList

/-- Parse and check a PM certificate; a text that does not parse fails. -/
def checkPMCert2 {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (P : PMSpec) (s : String) : Bool :=
  match parsePMCert s with
  | some t => checkCoverPM2 N R Sp G P t
  | none => false

end NetCheck
