import NetCheck.Dev.Stab
import NetCheck.Dev.FreqPM

/-!
# Closed-loop bandwidth and peaking check (spec §20) over a device record

One certificate gives, at the DC solution of every leaf, the stability statement of §19 and the
bandwidth/peaking statement of the transfer function from external parameter `src` to free node
`out` (`Net.MeetsBW2M`). Per leaf, after the §19 leaf check (DC leaf and `Y` data):

1. the slice lists (§13.3 `slicesOk` for `f`, §13.11 `pmSlicesOk`);
2. the source-coupling box `(cuc, cur)` (`cuCR`): the capacitors of `capsR` (the leaf's region
   tags) with the rail weight of `src`;
3. every `ω` slice: the unbroken system (`circuitForms.jac`, `srcR src`, as the form-2 gain)
   with the S2 capacitance box (`sliceA2`) and the right-hand side `sliceB` plus the `ω·c_u`
   rows (`cuOmega`); every `μ` slice: `muA2`, `muB` plus the `c_u` rows (`cuMu`); per slice the
   enclosure `(x̃, u)` of `pmEncl`;
4. the verdicts on squared magnitudes at scale `D²` (`magLH`): `z₀` (the transfer at `ω = 0`)
   from the first `ω` slice, `ℓ₀ > 0`; the band test on the `ω` slices of the UGF prefix of `f`
   (`inUgfPrefix`); the peak test on every slice.

Certificate text `NC7` (§20.5). Soundness: `AnalogLean/Net/Dev/BWSound.lean`.
-/

namespace NetCheck

/-- The bandwidth spec (§20.2): the transfer function from external parameter `src` to free node
`out`; `f` in Hz, `a` (band) and `b` (peaking) exact rationals. -/
structure BWSpec (n nx : Nat) where
  src : Fin nx
  out : Fin n
  f : Rat
  a : Rat
  b : Rat
  deriving Repr, DecidableEq

/-- A bandwidth certificate tree: the §8.1 tree with `Y` data and the `ω` and `μ` slice ends at
every leaf. -/
inductive WTree
  | split (dim : Nat) (cut : Int) (lo hi : WTree)
  | leaf (d : LeafData) (y : YData) (ws mus : List Nat)

namespace BW

/-- `1` if terminal `a` is a rail driven by external parameter `k`, else `0`. -/
def railWI {n r nx : Nat} (N : Netlist n r nx) (k : Nat) : Node n r → Int
  | .rail j => if (N.railVal j).isExt k then 1 else 0
  | _ => 0

/-- Entry `i` of the source-coupling centre (µF): `Σ 10⁶·c·(w_a(i) − w_b(i))·(ρ_a − ρ_b)`. -/
def cuEntry {n r nx : Nat} (N : Netlist n r nx) (k : Nat)
    (caps : List (Node n r × Node n r × Rat × Rat)) (i : Nat) : Rat :=
  (caps.map fun e =>
    let s : Int := (nodeWI e.1 i - nodeWI e.2.1 i) * (railWI N k e.1 - railWI N k e.2.1)
    (1000000 : Rat) * e.2.2.1 * (s : Rat)).foldr (· + ·) 0

/-- Entry `i` of the source-coupling radius (µF): `Σ 10⁶·r·|w_a(i) − w_b(i)|·|ρ_a − ρ_b|`. -/
def cuEntryR {n r nx : Nat} (N : Netlist n r nx) (k : Nat)
    (caps : List (Node n r × Node n r × Rat × Rat)) (i : Nat) : Rat :=
  (caps.map fun e =>
    let s : Nat :=
      (nodeWI e.1 i - nodeWI e.2.1 i).natAbs * (railWI N k e.1 - railWI N k e.2.1).natAbs
    (1000000 : Rat) * e.2.2.2 * (s : Rat)).foldr (· + ·) 0

/-- The `ω·c_u` rows of an `ω` slice `[wa, wb]`: for every `i` with `cuc_i ≠ 0` or `cur_i ≠ 0`,
`neg W` at row `n + i`, `W` the S2 `ωC` entry form of `(cuc_i, cur_i)` (as `capEntries2`). -/
def cuOmega (n Lt : Nat) (cuc cur : List Rat) (wa wb : Nat) : List (Nat × Form) :=
  let wc : Rat := ((wa + wb : Nat) : Rat) / 2
  let wr : Rat := ((wb - wa : Nat) : Rat) / 2
  (List.range n).flatMap fun i =>
    let c := cuc.getD i 0
    let cr := cur.getD i 0
    if c = 0 ∧ cr = 0 then []
    else
      let W0 := Form.add (qc (wc * c) (Lt + 1)) (qw (wr * c) Lt (Lt + 1))
      let W : Form :=
        if cr = 0 then W0
        else ⟨W0.c, W0.a, W0.r + ceilDiv ((wb : Int) * cr.num * D) (cr.den : Int)⟩
      [(n + i, W.neg)]

/-- The `c_u` rows of a `μ` slice: for every `i` with `cuc_i ≠ 0` or `cur_i ≠ 0`, `neg W` at row
`i`, `W = qc(cuc_i)` with remainder `+ ⌈cur_i·D⌉` when `cur_i ≠ 0` (as `muCapEntries`). -/
def cuMu (n Lt : Nat) (cuc cur : List Rat) : List (Nat × Form) :=
  (List.range n).flatMap fun i =>
    let c := cuc.getD i 0
    let cr := cur.getD i 0
    if c = 0 ∧ cr = 0 then []
    else
      let W0 := qc c (Lt + 1)
      let W : Form :=
        if cr = 0 then W0 else ⟨W0.c, W0.a, W0.r + ceilDiv (cr.num * D) (cr.den : Int)⟩
      [(i, W.neg)]

/-- `(ℓ, h)` at scale `D²` for output `o`: `ℓ = δ(x̃_o, u_o)² + δ(x̃_{n+o}, u_{n+o})²` (below
`|z|²`) and `h = (|x̃_o| + u_o)² + (|x̃_{n+o}| + u_{n+o})²` (above `|z|²`). -/
def magLH (n o : Nat) (x u : List Int) : Int × Int :=
  let xr := x.getD o 0
  let xi := x.getD (n + o) 0
  let ur := u.getD o 0
  let ui := u.getD (n + o) 0
  let dr := dist0 xr ur
  let di := dist0 xi ui
  let hr := iabs xr + ur
  let hi := iabs xi + ui
  (dr * dr + di * di, hr * hr + hi * hi)

/-- `(ℓ, h)` of the slice system `(A, b)`, or `none` when the preconditioner or the tube fails. -/
def sliceMag (n Lt o : Nat) (A : List (Nat × Nat × Form)) (b : List (Nat × Form)) :
    Option (Int × Int) :=
  match gaussJordan (n + n) (centreMat (n + n) A) with
  | none => none
  | some K =>
    match pmEncl (n + n) Lt K (boundBOf (n + n) (Lt + 1) K A) A b with
    | none => none
    | some xu => some (magLH n o xu.1 xu.2)

/-- Band: `a²·h₀ ≤ ℓ` (`an²·h₀ ≤ ad²·ℓ`). -/
def bandOk (a : Rat) (h0 l : Int) : Bool :=
  decide (a.num * a.num * h0 ≤ (a.den : Int) * (a.den : Int) * l)

/-- Peaking: `h ≤ b²·ℓ₀` (`bd²·h ≤ bn²·ℓ₀`). -/
def peakOk (b : Rat) (l0 h : Int) : Bool :=
  decide ((b.den : Int) * (b.den : Int) * h ≤ b.num * b.num * l0)

/-- The `ω` slice `[wa, wb]` of the system `(M, r)` with the capacitance box `(Cc, Cr)` and the
source-coupling box `(cuc, cur)`. -/
def omegaMag (n Lt o : Nat) (M : List (Nat × Nat × Form)) (r : List (Nat × Form))
    (Cc Cr : List (List Rat)) (cuc cur : List Rat) (wa wb : Nat) : Option (Int × Int) :=
  sliceMag n Lt o (sliceA2 n Lt M Cc Cr wa wb) (sliceB Lt r ++ cuOmega n Lt cuc cur wa wb)

/-- The `μ` slice `[ma, mb]·10⁻¹⁵` s. -/
def muMag (n Lt o : Nat) (M : List (Nat × Nat × Form)) (r : List (Nat × Form))
    (Cc Cr : List (List Rat)) (cuc cur : List Rat) (ma mb : Nat) : Option (Int × Int) :=
  sliceMag n Lt o (muA2 n Lt M Cc Cr ma mb) (muB n Lt r ma mb ++ cuMu n Lt cuc cur)

/-- Every `ω` slice from `prev`: the band test on the UGF prefix of `f`, the peak test on all. -/
def omegaPassBW (n Lt o : Nat) (f a b : Rat) (M : List (Nat × Nat × Form))
    (r : List (Nat × Form)) (Cc Cr : List (List Rat)) (cuc cur : List Rat) (l0 h0 : Int) :
    Nat → List Nat → Bool
  | _, [] => true
  | p, w :: ws =>
    (match omegaMag n Lt o M r Cc Cr cuc cur p w with
     | none => false
     | some lh => (!inUgfPrefix f p || bandOk a h0 lh.1) && peakOk b l0 lh.2) &&
      omegaPassBW n Lt o f a b M r Cc Cr cuc cur l0 h0 w ws

/-- Every `μ` slice from `prev`: the peak test. -/
def muPassBW (n Lt o : Nat) (b : Rat) (M : List (Nat × Nat × Form)) (r : List (Nat × Form))
    (Cc Cr : List (List Rat)) (cuc cur : List Rat) (l0 : Int) : Nat → List Nat → Bool
  | _, [] => true
  | p, w :: ws =>
    (match muMag n Lt o M r Cc Cr cuc cur p w with
     | none => false
     | some lh => peakOk b l0 lh.2) &&
      muPassBW n Lt o b M r Cc Cr cuc cur l0 w ws

/-- The slice stage on given systems: the lists, `z₀` from the first `ω` slice, every slice. -/
def slicesBW (n Lt o : Nat) (f a b : Rat) (M : List (Nat × Nat × Form)) (r : List (Nat × Form))
    (Cc Cr : List (List Rat)) (cuc cur : List Rat) (ws mus : List Nat) : Bool :=
  slicesOk f ws && pmSlicesOk ws mus &&
    match ws with
    | [] => false
    | w1 :: _ =>
      match omegaMag n Lt o M r Cc Cr cuc cur 0 w1 with
      | none => false
      | some lh0 =>
        decide (0 < lh0.1) && omegaPassBW n Lt o f a b M r Cc Cr cuc cur lh0.1 lh0.2 0 ws &&
          muPassBW n Lt o b M r Cc Cr cuc cur lh0.1 0 mus

end BW

namespace Dev

section
variable (C : DevCheck)

open BW in
/-- The source-coupling box `(cuc, cur)` (`n` entries, exact µF) of external parameter `k` for the
MOS region tags `regs`. -/
def cuCR {n r nx : Nat} (N : Netlist n r nx) (k : Nat) (regs : List Region) :
    List Rat × List Rat :=
  let caps := capsR C N N.elems regs
  ((List.range n).map (cuEntry N k caps), (List.range n).map (cuEntryR N k caps))

/-- The bandwidth stage of a leaf (§20.4, steps 2–6). -/
def bwLeafOk {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (W : BWSpec n nx)
    (ws mus : List Nat) : Bool :=
  let CR := capCR C N L.regions
  let CU := cuCR C N W.src.val L.regions
  BW.slicesBW n (tubeLt N) W.out.val W.f W.a W.b (circuitForms C N B L).jac
    (srcR C N W.src.val B L) CR.1 CR.2 CU.1 CU.2 ws mus

/-- The bandwidth leaf check (§20.4): the §19 leaf check, then the bandwidth stage. -/
def checkBWLeaf {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (Sp : Spec n)
    (sg : Rat) (W : BWSpec n nx) (y : YData) (ws mus : List Nat) : Bool :=
  checkStabLeaf C N B L Sp sg y && bwLeafOk C N B L W ws mus

/-- A bandwidth tree. -/
def checkWTree {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (sg : Rat) (W : BWSpec n nx) :
    Nat → WTree → Box → Bool
  | _, .leaf d y ws mus, B => checkBWLeaf C N B d Sp sg W y ws mus
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkWTree N Sp sg W k lo (lowerBox B dim cut) &&
      checkWTree N Sp sg W k hi (upperBox B dim cut)

/-- The source of the transfer function (§20.2): used by exactly one source, not a ranged `λ0`,
free of the record's model parameters (as the form-2 gain source). -/
def bwSrcOk {n r nx : Nat} (N : Netlist n r nx) (W : BWSpec n nx) : Bool :=
  extUses N W.src.val == 1 && !lamExt N W.src.val && modelFree C N W.src.val

/-- The bandwidth cover check (§20): the stability cover's conditions, `0 < f`, `0 < a ≤ 1`,
`1 ≤ b`, the source, and every leaf. -/
def checkCoverBW {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (sg : Rat)
    (W : BWSpec n nx) (t : WTree) : Bool :=
  specSignsOk N Sp && N.plainVals && layoutOk C N && rangesOk R && decide (0 < n) &&
    decide (0 ≤ sg) && decide (0 ≤ N.coxN) && decide (0 ≤ N.coxP) && decide (0 < W.f) &&
    decide (0 < W.a) && decide (W.a ≤ 1) && decide (1 ≤ W.b) && bwSrcOk C N W &&
    checkWTree C N Sp sg W Parse.maxSplits t (rootBox R)

end

end Dev

/-! ## Certificate text `NC7` (§20.5)

    cert := "NC7" n m nmos tree
    tree := "S" dim cut tree tree
          | "L" <the §8.1 leaf> "Y" X LX LQ "W" m ω_1 … ω_m "U" k μ_1 … μ_k
-/

namespace Parse

def magicBW : Tok := [78, 67, 55]

/-- One bandwidth tree in prefix order and the remaining tokens. -/
def wtree (n m nmos : Nat) : Nat → List Tok → Option (WTree × List Tok)
  | _, [] => none
  | k, t :: ts =>
    if t == [76] then  -- "L"
      match leaf n m nmos ts with
      | none => none
      | some (d, rest) =>
        match ydata n rest with
        | none => none
        | some (y, rest) =>
          match slices rest with
          | none => none
          | some (ws, rest) =>
            match muSlices rest with
            | some (mus, rest) => some (.leaf d y ws mus, rest)
            | none => none
    else if t == [83] then  -- "S"
      match k, ts with
      | k + 1, td :: tc :: rest =>
        match natTok td, intTok tc with
        | some dim, some cut =>
          match wtree n m nmos k rest with
          | none => none
          | some (lo, rest) =>
            match wtree n m nmos k rest with
            | none => none
            | some (hi, rest) => some (.split dim cut lo hi, rest)
        | _, _ => none
      | _, _ => none
    else none

end Parse

/-- Parse the UTF-8 bytes of a bandwidth certificate (`NC7`); `none` on any malformed input. -/
def parseWBytes (bs : List UInt8) : Option WTree :=
  match Parse.tokenize bs [] [] with
  | magic :: tn :: tm :: tk :: rest =>
    if magic == Parse.magicBW then
      match Parse.natTok tn, Parse.natTok tm, Parse.natTok tk with
      | some n, some m, some nmos =>
        match Parse.wtree n m nmos Parse.maxSplits rest with
        | some (t, []) => some t
        | _ => none
      | _, _, _ => none
    else none
  | _ => none

/-- Parse a bandwidth certificate text (`NC7`). -/
def parseWCert (s : String) : Option WTree := parseWBytes s.toByteArray.data.toList

namespace Dev

/-- Parse and check a bandwidth certificate; a text that does not parse fails. -/
def checkBWCert (C : DevCheck) {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx)
    (Sp : Spec n) (sg : Rat) (W : BWSpec n nx) (s : String) : Bool :=
  match parseWCert s with
  | some t => checkCoverBW C N R Sp sg W t
  | none => false

end Dev

end NetCheck
