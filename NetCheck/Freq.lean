import NetCheck.Gain

/-!
# Netlist checker: frequency stage S1, unity-gain frequency (spec §13)

`checkUCert N R Sp G U s` is the check of `docs/net-checker-spec.md` §13 (Python reference
`gen/net/freq.py`: `structure`, `slices_ok`, `slice_system`, `gauss_jordan`, `tube`,
`slice_check`, `check_ugf_leaf`, `check_ugf_cover`, `parse_ugf_text`). Verdicts only: failure
stages and messages are not computed.

* §13.2 `capC` (the capacitance matrix, exact rationals in µF, stamped per capacitor as
  `10⁶·c·(w_a(i) − w_b(i))·(w_a(k) − w_b(k))`, the anchor's `Net.capM`), `ugfStructureOk`.
* §13.3 `slicesOk`.
* §13.4 `sliceA`, `sliceB`: the 2n system as entries (like `gainM`/`gainR`), forms of length
  `Lt + 1` with `ε_ω` at symbol `Lt`.
* §13.5 `gaussJordan` (fuel-free: one step per column, `List.foldl` over `List.range m`),
  `xTilde`.
* §13.6 `boundBOf` and `gainRg` at size `2n` (the §6.4/§9.4 functions, unchanged), `tubeU`
  (the monotone iteration, at most `maxIt` rounds by structural recursion on a counter),
  `gainRowsOk` at size `2n`, `ugfOk`.

New types: `UgfSpec` (the frequency; the gate overlap capacitances are the netlist's `ovN`, `ovP`,
read by both this checker and the anchor's `Net.capM`), `UTree`.
-/

namespace NetCheck

/-! ## Types -/

/-- The UGF spec (§13.2): `f` in Hz (`f > 0`). The break device is the one of the gain spec
(form 1); the capacitances come from the netlist (capacitor elements and `ovN`, `ovP`). -/
structure UgfSpec where
  f : Rat
  deriving DecidableEq, Repr

/-- UGF cover tree: the gain tree with every leaf carrying its slice ends `ω_1 … ω_m` (rad/s;
`ω_0 = 0` implicit). -/
inductive UTree
  | split (dim : Nat) (cut : Int) (lo hi : UTree)
  | leaf (d : LeafData) (g : GainData) (ws : List Nat)
  deriving DecidableEq, Repr

/-! ## §13.2 The capacitance matrix and the structure -/

/-- The two-terminal capacitors `(a, b, c)` (F) of one element, in the order of §13.2. -/
def elemCapsU {n r nx : Nat} (N : Netlist n r nx) : Elem n r nx → List (Node n r × Node n r × Rat)
  | .cap _ a b c => [(a, b, c)]
  | .mos _ _ pol d g s _ wl l =>
      [(g, s, (N.ov pol).cgso * (wl * l)), (g, d, (N.ov pol).cgdo * (wl * l))]
  | _ => []

/-- All capacitors, in element order. -/
def capsU {n r nx : Nat} (N : Netlist n r nx) : List (Node n r × Node n r × Rat) :=
  N.elems.flatMap (elemCapsU N)

/-- `1` if `a` is free node `i`, else `0`. -/
def nodeWI {n r : Nat} (a : Node n r) (i : Nat) : Int :=
  match a.idx with
  | some j => if j = i then 1 else 0
  | none => 0

/-- Entry `(i, k)` of `C` (µF): `Σ 10⁶·c·(w_a(i) − w_b(i))·(w_a(k) − w_b(k))`. -/
def capEntry {n r : Nat} (caps : List (Node n r × Node n r × Rat)) (i k : Nat) : Rat :=
  (caps.map fun e =>
    let s : Int := (nodeWI e.1 i - nodeWI e.2.1 i) * (nodeWI e.1 k - nodeWI e.2.1 k)
    (1000000 : Rat) * e.2.2 * (s : Rat)).foldr (· + ·) 0

/-- `C` (`n × n`, exact µF), row-major. -/
def capC {n r nx : Nat} (N : Netlist n r nx) : List (List Rat) :=
  let caps := capsU N
  (List.range n).map fun i => (List.range n).map fun k => capEntry caps i k

/-- §13.2 structure: the gain spec is form 1 (`loop dev`), not inverting; `f > 0`; every
capacitance `≥ 0` (capacitor values and overlaps). -/
def ugfStructureOk {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (U : UgfSpec) : Bool :=
  (match G.kind with
   | .loop _ => true
   | .transfer _ _ => false) &&
  !G.inverting && decide (0 < U.f) &&
  decide (0 ≤ N.ovN.cgso) && decide (0 ≤ N.ovN.cgdo) && decide (0 ≤ N.ovP.cgso) &&
  decide (0 ≤ N.ovP.cgdo) && (capsU N).all (fun e => decide (0 ≤ e.2.2))

/-! ## §13.3 The slice list -/

/-- Rising from `prev`: every end is above the one before. -/
def risingFrom : Nat → List Nat → Bool
  | _, [] => true
  | p, w :: ws => decide (p < w) && risingFrom w ws

/-- §13.3: `m ≥ 1`, `0 < ω_1 < … < ω_m`, `ω_m·10000·fd ≥ 2·31416·fn`. -/
def slicesOk (f : Rat) (ws : List Nat) : Bool :=
  match ws.getLast? with
  | none => false
  | some wm => risingFrom 0 ws && decide (2 * 31416 * f.num ≤ (wm : Int) * 10000 * (f.den : Int))

/-! ## §13.4 The 2n system of one slice -/

/-- `lift1(A)`: pad to length `Nt` (one more zero coefficient). -/
def lift1 (A : Form) (Nt : Nat) : Form := A.lift Nt none

/-- `qc(v)`: `v` rounded to scale `D` as a centre; remainder `1` if inexact. -/
def qc (v : Rat) (Nt : Nat) : Form :=
  let q := rnd (v.num * D) (v.den : Int)
  ⟨q.1, List.replicate Nt 0, if q.2 = 0 then 0 else 1⟩

/-- `qw(v)`: `v` rounded to scale `D` as the coefficient of symbol `slot`; remainder `1` if
inexact. -/
def qw (v : Rat) (slot Nt : Nat) : Form :=
  let q := rnd (v.num * D) (v.den : Int)
  ⟨0, (List.replicate Nt 0).set slot q.1, if q.2 = 0 then 0 else 1⟩

/-- The `ωC` entries of a slice with centre `wc` and radius `wr`: for every `C[i][k] ≠ 0`,
`W = add(qc(wc·C), qw(wr·C))` at `(n + i, k)` and `neg W` at `(i, n + k)`. -/
def capEntries (n Lt : Nat) (C : List (List Rat)) (wc wr : Rat) : List (Nat × Nat × Form) :=
  (List.range n).flatMap fun i => (List.range n).flatMap fun k =>
    let c := (C.getD i []).getD k 0
    if c = 0 then []
    else
      let W := Form.add (qc (wc * c) (Lt + 1)) (qw (wr * c) Lt (Lt + 1))
      [(n + i, k, W), (i, n + k, W.neg)]

/-- §13.4 `A` (entries): `M` lifted on both diagonal blocks, then the `ωC` entries. -/
def sliceA (n Lt : Nat) (M : List (Nat × Nat × Form)) (C : List (List Rat)) (wa wb : Nat) :
    List (Nat × Nat × Form) :=
  let wc : Rat := ((wa + wb : Nat) : Rat) / 2
  let wr : Rat := ((wb - wa : Nat) : Rat) / 2
  M.map (fun e => (e.1, e.2.1, lift1 e.2.2 (Lt + 1))) ++
    M.map (fun e => (n + e.1, n + e.2.1, lift1 e.2.2 (Lt + 1))) ++ capEntries n Lt C wc wr

/-- §13.4 `b` (entries): `r` lifted on rows `0..n−1`; rows `n..2n−1` are zero (no entries). -/
def sliceB (Lt : Nat) (r : List (Nat × Form)) : List (Nat × Form) :=
  r.map fun e => (e.1, lift1 e.2 (Lt + 1))

/-! ## §13.5 The preconditioner -/

/-- Sum of the centres of the entries at `(i, k)` (`Ac[i][k]`). -/
def centreAt (A : List (Nat × Nat × Form)) (i k : Nat) : Int :=
  (A.map fun e => if e.1 = i ∧ e.2.1 = k then e.2.2.c else 0).foldr (· + ·) 0

/-- `Ac` (`m × m`, scale `D`). -/
def centreMat (m : Nat) (A : List (Nat × Nat × Form)) : List (List Int) :=
  (List.range m).map fun i => (List.range m).map fun k => centreAt A i k

/-- Entry `(i, j)` of a row-major integer matrix (`0` outside). -/
def at2 (a : List (List Int)) (i j : Nat) : Int := (a.getD i []).getD j 0

/-- Pivot row of column `j`: the first `i ≥ j` with the largest `|a_i[j]|`. -/
def pivotRow (a : List (List Int)) (m j : Nat) : Nat :=
  (List.range m).foldl
    (fun p i => if j < i ∧ iabs (at2 a p j) < iabs (at2 a i j) then i else p) j

/-- Swap rows `j` and `p`. -/
def swapRows (a : List (List Int)) (j p : Nat) : List (List Int) :=
  let rj := a.getD j []
  let rp := a.getD p []
  (a.set j rp).set p rj

/-- Apply `f i row` to every row, with its index from `i`. -/
def mapRowsFrom (f : Nat → List Int → List Int) : Nat → List (List Int) → List (List Int)
  | _, [] => []
  | i, row :: rows => f i row :: mapRowsFrom f (i + 1) rows

/-- One Gauss–Jordan step on column `j` (§13.5 steps 1–4); `none` on a zero pivot. -/
def gjStep (m : Nat) (a : List (List Int)) (j : Nat) : Option (List (List Int)) :=
  let p := pivotRow a m j
  if at2 a p j = 0 then none
  else
    let a := swapRows a j p
    let piv := at2 a j j
    let s : Int := if 0 < piv then 1 else -1
    let rj := (a.getD j []).map fun x => (rnd (s * x * D) (iabs piv)).1
    let a := a.set j rj
    some (mapRowsFrom (fun i ri =>
      let f := ri.getD j 0
      if i ≠ j ∧ f ≠ 0 then List.zipWith (fun x y => x - (rnd (f * y) D).1) ri rj else ri) 0 a)

/-- §13.5: the fixed-point inverse `K` (scale `D`) of `Ac` (scale `D`, `m × m`), or `none`
when a pivot is `0`. -/
def gaussJordan (m : Nat) (Ac : List (List Int)) : Option (List (List Int)) :=
  let a0 := mapRowsFrom (fun i row => row ++ (List.range m).map fun k => if i = k then D else 0)
    0 Ac
  match (List.range m).foldl (fun acc j => acc.bind fun a => gjStep m a j) (some a0) with
  | some a => some (a.map fun row => row.drop m)
  | none => none

/-- Sum of the centres of the `b` entries at row `k`. -/
def bCentre (b : List (Nat × Form)) (k : Nat) : Int :=
  (b.map fun e => if e.1 = k then e.2.c else 0).foldr (· + ·) 0

/-- `x̃_i = rnd(Σ_k K[i][k]·b_k.c, D).q` (scale `D`). -/
def xTilde (m : Nat) (K : List (List Int)) (b : List (Nat × Form)) : List Int :=
  (List.range m).map fun i =>
    (rnd (((List.range m).map fun k => at2 K i k * bCentre b k).foldr (· + ·) 0) D).1

/-! ## §13.6 The tube, the comparisons, `|T|² ≥ 1` -/

/-- Tube iteration constants: `(qd·65, qn·64·D²)`. -/
def tubeNum : Int := qDen * 65
def tubeDen : Int := qNum * 64 * (D * D)

/-- At most this many iteration rounds. -/
def maxIt : Nat := 400

/-- `ν_i = ceil_div((Σ_k B2[i][k]·u_k + R3_i)·num, den) + 1`. -/
def tubeNext (m : Nat) (B2 : List (List Int)) (R3 u : List Int) : List Int :=
  (List.range m).map fun i =>
    ceilDiv ((bw3 (B2.getD i []) u + R3.getD i 0) * tubeNum) tubeDen + 1

/-- At most `k` more rounds: stop with `u` when `ν ≤ u` everywhere, else `u := max(u, ν)`. -/
def tubeIter (m : Nat) (B2 : List (List Int)) (R3 : List Int) : Nat → List Int → Option (List Int)
  | 0, _ => none
  | k + 1, u =>
    let ν := tubeNext m B2 R3 u
    if (List.zipWith (fun a b => decide (a ≤ b)) ν u).all id then some u
    else tubeIter m B2 R3 k (List.zipWith max u ν)

/-- §13.6: the tube `u` (`2n` entries, scale `D`), or `none` (`freq-w`). -/
def tubeU (m : Nat) (B2 : List (List Int)) (R3 : List Int) : Option (List Int) :=
  tubeIter m B2 R3 maxIt
    ((List.range m).map fun i => ceilDiv (R3.getD i 0 * tubeNum) tubeDen + 1)

/-- `δ(c, w)`: `0` if `c − w ≤ 0 ≤ c + w`, else `min(|c − w|, |c + w|)`. -/
def dist0 (c w : Int) : Int :=
  if c - w ≤ 0 ∧ 0 ≤ c + w then 0 else min (iabs (c - w)) (iabs (c + w))

/-- `δ(σ·x̃_o, u_o)² + δ(σ·x̃_{n+o}, u_{n+o})² ≥ D²`. -/
def ugfOk (n o : Nat) (σ : Int) (x u : List Int) : Bool :=
  let dr := dist0 (σ * x.getD o 0) (u.getD o 0)
  let di := dist0 (σ * x.getD (n + o) 0) (u.getD (n + o) 0)
  decide (D * D ≤ dr * dr + di * di)

/-- One slice `[wa, wb]` of the system `(M, r)` with output `o`, sign `σ`, `C`, `Lt`. -/
def sliceOk (n Lt o : Nat) (σ : Int) (M : List (Nat × Nat × Form)) (r : List (Nat × Form))
    (C : List (List Rat)) (wa wb : Nat) : Bool :=
  let m := n + n
  let A := sliceA n Lt M C wa wb
  let b := sliceB Lt r
  match gaussJordan m (centreMat m A) with
  | none => false
  | some K =>
    let x := xTilde m K b
    let B2 := boundBOf m (Lt + 1) K A
    let R3 := gainRg m (Lt + 1) ⟨K, x, []⟩ A b
    match tubeU m B2 R3 with
    | none => false
    | some u =>
      u.length == m && u.all (fun z => decide (0 < z)) && gainRowsOk m B2 R3 u &&
        ugfOk n o σ x u

/-- Every slice `[ω_k, ω_{k+1}]` of the list from `ω_0 = prev`. -/
def slicesPass (n Lt o : Nat) (σ : Int) (M : List (Nat × Nat × Form)) (r : List (Nat × Form))
    (C : List (List Rat)) : Nat → List Nat → Bool
  | _, [] => true
  | p, w :: ws => sliceOk n Lt o σ M r C p w && slicesPass n Lt o σ M r C w ws

/-! ## Leaf, cover, certificate -/

/-- The UGF stage of a leaf: slice list, then every slice of the leaf's form-1 gain system. -/
def checkUgfLeaf {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (U : UgfSpec) (B : Box)
    (L : LeafData) (ws : List Nat) : Bool :=
  slicesOk U.f ws &&
    slicesPass n (tubeLt N) (gainOut N G) (gainSg G) (gainM N G B L) (gainR N G B L)
      (capC N) 0 ws

/-- The leaf check with the UGF: the DC leaf check, the gain stage, the UGF stage. -/
def checkULeaf {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (Sp : Spec n)
    (G : GainSpec n) (U : UgfSpec) (g : GainData) (ws : List Nat) : Bool :=
  checkGLeaf N B L Sp G g && checkUgfLeaf N G U B L ws

/-- Check a UGF tree over box `B` with at most `k` more splits on the path. -/
def checkUTree {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n)
    (U : UgfSpec) : Nat → UTree → Box → Bool
  | _, .leaf d g ws, B => checkULeaf N B d Sp G U g ws
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkUTree N Sp G U k lo (lowerBox B dim cut) &&
      checkUTree N Sp G U k hi (upperBox B dim cut)

/-- The UGF cover check: structure (§13.2), ranges, the tree from the root box. -/
def checkCoverUgf {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (U : UgfSpec) (t : UTree) : Bool :=
  specSignsOk N Sp && decide (0 < G.min.num) && N.plainVals && ugfStructureOk N G U && rangesOk R && checkUTree N Sp G U Parse.maxSplits t (rootBox R)

/-! ## §13.8 The text format `NC4` -/

namespace Parse

/-- The magic token, `NC4`. -/
def magicUgf : Tok := [78, 67, 52]

/-- `k` natural numbers. -/
def takeNats : Nat → List Tok → List Nat → Option (List Nat × List Tok)
  | 0, ts, acc => some (acc.reverse, ts)
  | _ + 1, [], _ => none
  | k + 1, t :: ts, acc =>
    match natTok t with
    | some v => takeNats k ts (v :: acc)
    | none => none

/-- The slice ends of a leaf: `"W" k ω_1 … ω_k`. -/
def slices (ts : List Tok) : Option (List Nat × List Tok) :=
  match ts with
  | t :: tk :: rest =>
    if t == [87] then  -- "W"
      match natTok tk with
      | some k => takeNats k rest []
      | none => none
    else none
  | _ => none

/-- One UGF tree in prefix order and the remaining tokens (as `gtree`). -/
def utree (n m nmos : Nat) : Nat → List Tok → Option (UTree × List Tok)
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
          | some (ws, rest) => some (.leaf d g ws, rest)
          | none => none
    else if t == [83] then  -- "S"
      match k, ts with
      | k + 1, td :: tc :: rest =>
        match natTok td, intTok tc with
        | some dim, some cut =>
          match utree n m nmos k rest with
          | none => none
          | some (lo, rest) =>
            match utree n m nmos k rest with
            | none => none
            | some (hi, rest) => some (.split dim cut lo hi, rest)
        | _, _ => none
      | _, _ => none
    else none

end Parse

/-- Parse the UTF-8 bytes of a UGF certificate (`NC4`); `none` on any malformed input. -/
def parseUBytes (bs : List UInt8) : Option UTree :=
  match Parse.tokenize bs [] [] with
  | magic :: tn :: tm :: tk :: rest =>
    if magic == Parse.magicUgf then
      match Parse.natTok tn, Parse.natTok tm, Parse.natTok tk with
      | some n, some m, some nmos =>
        match Parse.utree n m nmos Parse.maxSplits rest with
        | some (t, []) => some t
        | _ => none
      | _, _, _ => none
    else none
  | _ => none

/-- Parse a UGF certificate text (`NC4`). -/
def parseUCert (s : String) : Option UTree := parseUBytes s.toByteArray.data.toList

/-- Parse and check a UGF certificate; a text that does not parse fails. -/
def checkUCert {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (U : UgfSpec) (s : String) : Bool :=
  match parseUCert s with
  | some t => checkCoverUgf N R Sp G U t
  | none => false

/-! ## §13.10 Stage S2: intrinsic (Meyer) gate capacitance per region tag

The S1 functions above are unchanged; S2 is the parallel chain below (Python reference
`gen/net/freq.py`: `MEYER`, `two_terminal_caps`, `cap_pair`, `slice_system` with `Cr`,
`check_ugf_leaf`). Each MOS adds `(g, s)`, `(g, d)`, `(g, b)` capacitors with centre and radius
multiples of `X = cox·W·L` (`W = wl·l`) by the leaf's region tag; the radius matrix `Cr` widens
every `ωC` entry's remainder by `⌈ω_hi·Cr·D⌉`. With `coxN = coxP = 0`, `capCR N regs` is
`(capC N, 0)` and every S2 function returns what its S1 counterpart returns. -/

/-- §13.10 table: (centre, radius) multiples of `X` for `(g, s)`, `(g, d)`, `(g, b)`. -/
def meyerTab : Region → List (Rat × Rat)
  | .sat => [(2 / 3, 0), (0, 0), (0, 0)]
  | .triode => [(7 / 12, 1 / 12), (1 / 4, 1 / 4), (0, 0)]
  | .cutoff => [(1 / 3, 1 / 3), (0, 0), (1 / 2, 1 / 2)]

/-- The capacitors `(a, b, centre, radius)` (F) of one element under region tag `t`: S1's, then
(MOS, `X ≠ 0`) the intrinsic `(g, s)`, `(g, d)`, `(g, b)`. -/
def elemCapsR {n r nx : Nat} (N : Netlist n r nx) :
    Elem n r nx → Region → List (Node n r × Node n r × Rat × Rat)
  | .cap _ a b c, _ => [(a, b, c, 0)]
  | .mos _ _ pol d g s bk wl l, t =>
      let X := N.cox pol * (wl * l) * l
      [(g, s, (N.ov pol).cgso * (wl * l), 0), (g, d, (N.ov pol).cgdo * (wl * l), 0)] ++
        (if X = 0 then []
         else ([s, d, bk].zip (meyerTab t)).map fun e => (g, e.1, e.2.1 * X, e.2.2 * X))
  | _, _ => []

/-- All capacitors in element order, the MOS tags taken in order from `ts` (as
`Net.expandTags`: a missing tag reads `cutoff`). -/
def capsR {n r nx : Nat} (N : Netlist n r nx) :
    List (Elem n r nx) → List Region → List (Node n r × Node n r × Rat × Rat)
  | [], _ => []
  | (.mos nm md pol d g s bk wl l) :: es, ts =>
      elemCapsR N (.mos nm md pol d g s bk wl l) (ts.headD .cutoff) ++ capsR N es ts.tail
  | e :: es, ts => elemCapsR N e .cutoff ++ capsR N es ts

/-- Entry `(i, k)` of the radius matrix (µF): `Σ 10⁶·r·|w_a(i) − w_b(i)|·|w_a(k) − w_b(k)|`. -/
def capEntryR {n r : Nat} (caps : List (Node n r × Node n r × Rat × Rat)) (i k : Nat) : Rat :=
  (caps.map fun e =>
    let s : Nat := (nodeWI e.1 i - nodeWI e.2.1 i).natAbs * (nodeWI e.1 k - nodeWI e.2.1 k).natAbs
    (1000000 : Rat) * e.2.2.2 * (s : Rat)).foldr (· + ·) 0

/-- `(Cc, Cr)` (`n × n`, exact µF), row-major, for the MOS region tags `regs` in netlist order. -/
def capCR {n r nx : Nat} (N : Netlist n r nx) (regs : List Region) :
    List (List Rat) × List (List Rat) :=
  let caps := capsR N N.elems regs
  let cc := caps.map fun e => (e.1, e.2.1, e.2.2.1)
  ((List.range n).map fun i => (List.range n).map fun k => capEntry cc i k,
   (List.range n).map fun i => (List.range n).map fun k => capEntryR caps i k)

/-- §13.2 structure with S2: S1's, and `coxN ≥ 0`, `coxP ≥ 0`. -/
def ugfStructureOk2 {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (U : UgfSpec) : Bool :=
  ugfStructureOk N G U && decide (0 ≤ N.coxN) && decide (0 ≤ N.coxP)

/-- The `ωC` entries with the radius: for every `(i, k)` with `Cc ≠ 0` or `Cr ≠ 0`, S1's `W`
from `Cc`, its remainder plus `⌈wb·Cr·D⌉` when `Cr ≠ 0`. -/
def capEntries2 (n Lt : Nat) (Cc Cr : List (List Rat)) (wc wr : Rat) (wb : Nat) :
    List (Nat × Nat × Form) :=
  (List.range n).flatMap fun i => (List.range n).flatMap fun k =>
    let c := (Cc.getD i []).getD k 0
    let cr := (Cr.getD i []).getD k 0
    if c = 0 ∧ cr = 0 then []
    else
      let W0 := Form.add (qc (wc * c) (Lt + 1)) (qw (wr * c) Lt (Lt + 1))
      let W : Form :=
        if cr = 0 then W0
        else ⟨W0.c, W0.a, W0.r + ceilDiv ((wb : Int) * cr.num * D) (cr.den : Int)⟩
      [(n + i, k, W), (i, n + k, W.neg)]

/-- §13.4 `A` with S2 capacitances. -/
def sliceA2 (n Lt : Nat) (M : List (Nat × Nat × Form)) (Cc Cr : List (List Rat)) (wa wb : Nat) :
    List (Nat × Nat × Form) :=
  let wc : Rat := ((wa + wb : Nat) : Rat) / 2
  let wr : Rat := ((wb - wa : Nat) : Rat) / 2
  M.map (fun e => (e.1, e.2.1, lift1 e.2.2 (Lt + 1))) ++
    M.map (fun e => (n + e.1, n + e.2.1, lift1 e.2.2 (Lt + 1))) ++
    capEntries2 n Lt Cc Cr wc wr wb

/-- One slice with S2 capacitances (as `sliceOk`, with `sliceA2`). -/
def sliceOk2 (n Lt o : Nat) (σ : Int) (M : List (Nat × Nat × Form)) (r : List (Nat × Form))
    (Cc Cr : List (List Rat)) (wa wb : Nat) : Bool :=
  let m := n + n
  let A := sliceA2 n Lt M Cc Cr wa wb
  let b := sliceB Lt r
  match gaussJordan m (centreMat m A) with
  | none => false
  | some K =>
    let x := xTilde m K b
    let B2 := boundBOf m (Lt + 1) K A
    let R3 := gainRg m (Lt + 1) ⟨K, x, []⟩ A b
    match tubeU m B2 R3 with
    | none => false
    | some u =>
      u.length == m && u.all (fun z => decide (0 < z)) && gainRowsOk m B2 R3 u &&
        ugfOk n o σ x u

/-- Every slice of the list from `ω_0 = prev`, S2. -/
def slicesPass2 (n Lt o : Nat) (σ : Int) (M : List (Nat × Nat × Form)) (r : List (Nat × Form))
    (Cc Cr : List (List Rat)) : Nat → List Nat → Bool
  | _, [] => true
  | p, w :: ws => sliceOk2 n Lt o σ M r Cc Cr p w && slicesPass2 n Lt o σ M r Cc Cr w ws

/-- The UGF stage of a leaf, S2: the capacitances from the leaf's region tags. -/
def checkUgfLeaf2 {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (U : UgfSpec) (B : Box)
    (L : LeafData) (ws : List Nat) : Bool :=
  let CR := capCR N L.regions
  slicesOk U.f ws &&
    slicesPass2 n (tubeLt N) (gainOut N G) (gainSg G) (gainM N G B L) (gainR N G B L)
      CR.1 CR.2 0 ws

/-- The leaf check with the UGF, S2. -/
def checkULeaf2 {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (Sp : Spec n)
    (G : GainSpec n) (U : UgfSpec) (g : GainData) (ws : List Nat) : Bool :=
  checkGLeaf N B L Sp G g && checkUgfLeaf2 N G U B L ws

/-- A UGF tree, S2. -/
def checkUTree2 {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n)
    (U : UgfSpec) : Nat → UTree → Box → Bool
  | _, .leaf d g ws, B => checkULeaf2 N B d Sp G U g ws
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkUTree2 N Sp G U k lo (lowerBox B dim cut) &&
      checkUTree2 N Sp G U k hi (upperBox B dim cut)

/-- The UGF cover check, S2. -/
def checkCoverUgf2 {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (U : UgfSpec) (t : UTree) : Bool :=
  specSignsOk N Sp && decide (0 < G.min.num) && N.plainVals && ugfStructureOk2 N G U && rangesOk R && checkUTree2 N Sp G U Parse.maxSplits t (rootBox R)

/-- The UGF certificate check, S2 (same `NC4` text). -/
def checkUCert2 {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (U : UgfSpec) (s : String) : Bool :=
  match parseUCert s with
  | some t => checkCoverUgf2 N R Sp G U t
  | none => false

end NetCheck
