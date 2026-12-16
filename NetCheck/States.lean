import NetCheck.Cover

/-!
# Netlist checker: all DC states (spec §14)

The checker of the "states" stage (S1: no "off" leaves), bit-exact with the Python reference
`gen/net/states.py` (slope rule `mvt`, spec §14.8.3–4). Lean core only, structural recursion
only. Soundness: `NetSound.States.checkStates_sound` (`AnalogLean/Net/Sound/States.lean`): a
passing check gives `Net.AllStates`.

Statement values: the search box `B` (one `Interval` per free node, length `n`) and the windows
`W` (one list of `n` intervals per state). The semantics takes `Fin n → Interval`; the
generated module's box and windows are `fun i => Bl.getD i.val ⟨0, 0⟩` of these lists (the
check requires the lengths, so the default is never read). Every end must be exact at `D`.

Certificate: a parameter tree (`STree`, splits as §7) whose leaves carry one record per window
(`SRec`: a §4.3 DC leaf and the wide half-widths) and one node tree (`NTree`) over `B`.

Map of the spec:
* §14.3 structure: `States.structOk` (items 1–5, 7), `States.devsOk` (item 6, per leaf);
* §14.5 per-leaf numbers: `States.leafPre`, `States.devOf`, `States.prep`, `States.tv`,
  `States.centreHull`;
* §14.6 corner current: `States.etaU`, `ovUp`, `ovDn`, `coreUp`, `coreDn`, `corner`,
  `drainCur`;
* §14.7 `excl(i)`: `States.rowIv`, `States.exclOk`;
* §14.8 region: `States.gmgd`, `States.mvt` (item 3), `States.slopeMat` (item 4),
  `States.contractOk` (item 5), `States.regionOk` (items 1–5);
* §14.9 `inside(k)`: `States.insideOk`;
* §14.10 leaf and check: `States.checkNTree`, `States.checkSLeaf`, `States.checkSTree`,
  `checkStates`;
* §14.11 `NS1` text: `parseSBytes`, `parseSCert`, `checkSCert`.
-/

namespace NetCheck

/-- One state record of a parameter leaf (spec §14.4): the §4.3 DC leaf `d` (its centre forms,
tube half-widths `d.w`, preconditioner `d.C`) and the wide half-widths `wide` (`n` integers at
scale `D`) of the state's region around the same centre. -/
structure SRec where
  d : LeafData
  wide : List Int
  deriving DecidableEq, Repr

/-- Node tree over the search box (spec §14.4): a split of free node `node` at `cut` (children
`[lo, cut]` and `[cut, hi]`, non-strict), or a leaf tag `excl node` / `inside k`. -/
inductive NTree
  | split (node : Nat) (cut : Int) (lo hi : NTree)
  | excl (node : Nat)
  | inside (k : Nat)
  deriving DecidableEq, Repr

/-- Parameter tree of a states certificate: the splits of `Tree` (§7); a leaf carries one record
per window and one node tree. -/
inductive STree
  | split (dim : Nat) (cut : Int) (lo hi : STree)
  | leaf (recs : List SRec) (x : NTree)
  deriving DecidableEq, Repr

namespace States

/-- A fixed-point interval `(lo, hi)`. -/
abbrev Iv := Int × Int

def D2 : Int := D * D
def D3 : Int := D * D * D
def D4 : Int := D * D * D * D

/-- `pos(u) = max(u, 0)`. -/
def pos (u : Int) : Int := max u 0

def negIv (a : Iv) : Iv := (-a.2, -a.1)

def addIv (a b : Iv) : Iv := (a.1 + b.1, a.2 + b.2)

/-- The hull of two intervals. -/
def hull (a b : Iv) : Iv := (min a.1 b.1, max a.2 b.2)

/-! ## §14.2–§14.3 Statement values and structure -/

/-- `q·D` is an integer. -/
def exactD (q : Rat) : Bool := (q.num * D) % (q.den : Int) == 0

/-- `q·D` (exact when `exactD q`). -/
def fixOf (q : Rat) : Int := (q.num * D) / (q.den : Int)

def ivExact (I : Interval) : Bool := exactD I.lo && exactD I.hi

def ivFix (I : Interval) : Iv := (fixOf I.lo, fixOf I.hi)

/-- `0 ≤ q`. -/
def nonnegQ (q : Rat) : Bool := decide (0 ≤ q.num)

/-- §14.3.3: `BL_i ≤ BH_i`. -/
def boxWf (B : List Iv) : Bool := B.all fun p => decide (p.1 ≤ p.2)

/-- §14.3.4: window `w` inside box `B`, node by node (`BL ≤ WL ≤ WH ≤ BH`); fails on a length
mismatch. -/
def winIn : List Iv → List Iv → Bool
  | [], [] => true
  | a :: w, b :: B =>
    decide (b.1 ≤ a.1) && decide (a.1 ≤ a.2) && decide (a.2 ≤ b.2) && winIn w B
  | _, _ => false

/-- Two windows are apart: some node with `WH_a < WL_b` or `WH_b < WL_a` (strict). -/
def apart (a b : List Iv) : Bool :=
  (List.zip a b).any fun p => decide (p.1.2 < p.2.1) || decide (p.2.2 < p.1.1)

/-- §14.3.5: windows pairwise apart (`List.Pairwise`). -/
def pairApart : List (List Iv) → Bool
  | [] => true
  | a :: ws => ws.all (apart a) && pairApart ws

/-- §14.3.2 for one polarity's ranges: `mucox_lo ≥ 0`, `eta_lo ≥ 0`. -/
def procOk (P : ProcRange) : Bool := nonnegQ P.mucox.lo && nonnegQ P.eta.lo

/-- §14.3.2: `λ0 ≥ 0` (constant) or its range's lower end `≥ 0` (ranged). -/
def lamOk {nx : Nat} (R : Ranges nx) : SrcVal nx → Bool
  | .const c => nonnegQ c
  | .ext k => nonnegQ (R.param ⟨7 + k.val, Nat.add_lt_add_left k.isLt 7⟩).lo

/-- A resistor has a positive conductance (the Python netlist loader's rule; the §14.7 and
§14.8.4 resistor enclosures rely on it). -/
def resOk {n r nx : Nat} : Elem n r nx → Bool
  | .res _ _ _ g => decide (0 < g.num)
  | _ => true

/-- §14.3 (and the facts the Python reference takes from its loaders): ranges well formed
(`rangesOk`, the non-empty ranges of item 6), every MOS `mosOk` (item 1: bulk on ground or a
rail; `l > 0`, `W/L > 0`), `T0` positive and exact, one rail per rail index, positive resistor
conductances, item 2, the box and every window `n` long and exact at `D`, items 3–5 on the
fixed values. -/
def structOk {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (B : List Interval)
    (W : List (List Interval)) : Bool :=
  N.plainVals && rangesOk R && N.mosList.all mosOk && t0Ok N && N.rails.length == r &&
    N.elems.all resOk &&
    procOk R.nmos && procOk R.pmos && lamOk R N.techN.lambda0 && lamOk R N.techP.lambda0 &&
    B.length == n && B.all ivExact && W.all (fun w => w.length == n && w.all ivExact) &&
    boxWf (B.map ivFix) && W.all (fun w => winIn (w.map ivFix) (B.map ivFix)) &&
    pairApart (W.map fun w => w.map ivFix)

/-- The `Spec` of every per-state DC leaf check (the states theorem claims no `MeetsSpec`):
no headroom spec (every MOS triode by design, `margin = dMin = 0`), the search box as the
window of every node, isolation radius 0. `checkLeaf` with it checks only §6.2–§6.6 plus the
window `tube ⊆ B` (implied in practice by §14.8.2, `W_k ⊆ B`, but checked). One value for all
states, as `StatesLeafSem` takes one `Sp`. -/
def minSpec {n r nx : Nat} (N : Netlist n r nx) (B : List Interval) : Spec n :=
  { margin := 0, dMin := 0, triodeByDesign := N.mosList.map (·.name), windows := B,
    rads := List.replicate n 0 }

/-! ## §14.5 Per parameter leaf -/

/-- Entry `j` of a box (`(0, 0)` past its end; never read on a passing check). -/
def boxAt (B : Box) (j : Nat) : Iv := B.getD j (0, 0)

/-- A rational constant as `[floor_div(vn·D, vd), ceil_div(vn·D, vd)]`. -/
def constIv (c : Rat) : Iv := (floorDiv (c.num * D) c.den, ceilDiv (c.num * D) c.den)

/-- Value interval of a source on the parameter box. -/
def srcIv {nx : Nat} (B : Box) : SrcVal nx → Iv
  | .const c => constIv c
  | .ext k => boxAt B (7 + k.val)

/-- Terminal value interval of a node on the node box `Y` (one interval per free node). -/
def tv {n r nx : Nat} (N : Netlist n r nx) (B : Box) (Y : List Iv) : Node n r → Iv
  | .gnd => (0, 0)
  | .rail j => srcIv B (N.railVal j)
  | .free i => Y.getD i.val (0, 0)

/-- `KΔ = [floor_div(min(a, b), kd), ceil_div(max(a, b), kd)]`, `a = kn·(T_lo − T0)`,
`b = kn·(T_hi − T0)`. -/
def kDelta (kap : Rat) (tlo thi t0 : Int) : Iv :=
  let a := kap.num * (tlo - t0)
  let b := kap.num * (thi - t0)
  (floorDiv (min a b) kap.den, ceilDiv (max a b) kap.den)

/-- `λ` of a device of length `l`: constant `λ0 = an/ad`: `[floor_div(an·ld·D, ad·ln),
ceil_div(…)]`; ranged (`Λ` = parameter `7 + k`): `[floor_div(ΛL·ld, ln), ceil_div(ΛH·ld, ln)]`. -/
def lamIv {nx : Nat} (B : Box) (l : Rat) : SrcVal nx → Iv
  | .const a =>
    (floorDiv (a.num * l.den * D) (a.den * l.num), ceilDiv (a.num * l.den * D) (a.den * l.num))
  | .ext k =>
    let L := boxAt B (7 + k.val)
    (floorDiv (L.1 * l.den) l.num, ceilDiv (L.2 * l.den) l.num)

/-- The numbers of one MOS on a parameter leaf (§14.5): terminals, polarity, `kT ∈ k`,
`λ ∈ lam`, `vt0 ∈ vt`, `η ∈ eta`, `κ·(T − T0) ∈ K`. -/
structure Dev (n r : Nat) where
  pol : Pol
  d : Node n r
  g : Node n r
  s : Node n r
  b : Node n r
  k : Iv
  lam : Iv
  vt : Iv
  eta : Iv
  K : Iv
  deriving Repr

/-- §14.5 for one MOS, with the leaf's θ bounds `th`. -/
def devOf {n r nx : Nat} (N : Netlist n r nx) (B : Box) (th : Iv) (pol : Pol)
    (d g s b : Node n r) (wl l : Rat) : Dev n r :=
  let base := polBase pol
  let mu := boxAt B base
  let t := boxT B
  let tech := N.tech pol
  { pol := pol, d := d, g := g, s := s, b := b,
    k := (floorDiv (mu.1 * wl.num * th.1) (wl.den * D),
          ceilDiv (mu.2 * wl.num * th.2) (wl.den * D)),
    lam := lamIv B l tech.lambda0,
    vt := boxAt B (base + 1),
    eta := boxAt B (base + 2),
    K := kDelta tech.kappa t.1 t.2 (t0Fx N) }

/-- An element with its leaf numbers. -/
inductive ENum (n r : Nat)
  | mos (dv : Dev n r)
  | res (a b : Node n r) (g : Rat)
  | isrc (a b : Node n r) (c : Iv)
  | other

/-- The elements of the netlist, in order, with their leaf numbers. -/
def prep {n r nx : Nat} (N : Netlist n r nx) (B : Box) (th : Iv) : List (ENum n r) :=
  N.elems.map fun e =>
    match e with
    | .mos _ _ pol d g s b wl l => .mos (devOf N B th pol d g s b wl l)
    | .res _ a b g => .res a b g
    | .isrc _ a b v => .isrc a b (srcIv B v)
    | .cap _ _ _ _ => .other

/-- The leaf's preconditions that a DC leaf check would give (none is checked by §6 when there
are no windows): the lowest temperature positive and the θ certificate. -/
def leafPre {n r nx : Nat} (N : Netlist n r nx) (B : Box) : Bool :=
  let t := boxT B
  let th := leafTheta N B
  decide (0 < t.1) && thetaCertOk th.1 th.2 t.1 t.2 (t0Fx N)

/-- §14.3 item 6 (per leaf): `kL ≥ 0`, `lL ≥ 0`, `eL ≥ 0` for every MOS (`HullOK`). -/
def devsOk {n r : Nat} (es : List (ENum n r)) : Bool :=
  es.all fun e =>
    match e with
    | .mos dv => decide (0 ≤ dv.k.1) && decide (0 ≤ dv.lam.1) && decide (0 ≤ dv.eta.1)
    | _ => true

/-- NMOS-normalised `(d, g, s, b)` intervals of a device on the node box `Y`. -/
def norm {n r nx : Nat} (N : Netlist n r nx) (B : Box) (Y : List Iv) (dv : Dev n r) :
    Iv × Iv × Iv × Iv :=
  let f : Node n r → Iv := fun t =>
    match dv.pol with
    | .n => tv N B Y t
    | .p => negIv (tv N B Y t)
  (f dv.d, f dv.g, f dv.s, f dv.b)

/-- Running sum of one centre-hull row (scale `D²`): parameter columns against the box, then
the θ column against `[tL, tH]`. -/
def hullRow (tLH : Iv) : List Int → Box → Iv → Iv
  | s :: ss, p :: bs, acc =>
    let p0 := (p.1 + p.2) / 2
    let a := s * (p.1 - p0)
    let b := s * (p.2 - p0)
    hullRow tLH ss bs (acc.1 + min a b, acc.2 + max a b)
  | [s], [], acc =>
    let a := s * tLH.1
    let b := s * tLH.2
    (acc.1 + min a b, acc.2 + max a b)
  | _, _, acc => acc

/-- `(cmin, cmax)` of `LeafCert.centre` over the box (§14.5). -/
def centreHull (B : Box) (th : Iv) (L : LeafData) : List Int × List Int :=
  let thm := (th.1 + th.2) / 2
  let tLH : Iv := (th.1 - thm, th.2 - thm)
  let rows := List.zipWith (fun c0 Sr => hullRow tLH Sr B (c0 * D, c0 * D)) L.c0 L.S
  (rows.map fun h => floorDiv h.1 D, rows.map fun h => ceilDiv h.2 D)

/-! ## §14.6 Overdrive bounds and the corner current -/

/-- `[ηlo, ηhi]` of `η·(v − vb)` (scale `D`). -/
def etaU {n r : Nat} (dv : Dev n r) (v : Int) (b : Iv) : Iv :=
  let uL := v - b.2
  let uH := v - b.1
  let e := dv.eta
  let p1 := e.1 * uL
  let p2 := e.1 * uH
  let p3 := e.2 * uL
  let p4 := e.2 * uH
  (floorDiv (min (min p1 p2) (min p3 p4)) D, ceilDiv (max (max p1 p2) (max p3 p4)) D)

/-- `ovUp(v) = gH − v − tL + KH − ηlo(v)`. -/
def ovUp {n r : Nat} (dv : Dev n r) (g : Iv) (v : Int) (b : Iv) : Int :=
  g.2 - v - dv.vt.1 + dv.K.2 - (etaU dv v b).1

/-- `ovDn(v) = gL − v − tH + KL − ηhi(v)`. -/
def ovDn {n r : Nat} (dv : Dev n r) (g : Iv) (v : Int) (b : Iv) : Int :=
  g.1 - v - dv.vt.2 + dv.K.1 - (etaU dv v b).2

/-- Numerator of `core` (scale `2·D⁴`). -/
def coreNum (k d x lam : Int) : Int :=
  if d ≤ 0 then 0
  else if x < d then k * (2 * d * x - x * x) * (D2 + lam * x)
  else k * d * d * (D2 + lam * x)

def coreUp (k d x lam : Int) : Int := ceilDiv (coreNum k d x lam) (2 * D4)

def coreDn (k d x lam : Int) : Int := floorDiv (coreNum k d x lam) (2 * D4)

/-- `[lo, hi]` of the NMOS-normalised channel current on the box (`Mono.cornerLo/cornerHi`),
orientation by the node corner first. -/
def corner {n r : Nat} (dv : Dev n r) (d g s b : Iv) : Iv :=
  let hi :=
    if s.1 ≤ d.2 then coreUp dv.k.2 (ovUp dv g s.1 b) (d.2 - s.1) dv.lam.2
    else -coreDn dv.k.1 (ovDn dv g d.2 b) (s.1 - d.2) dv.lam.1
  let lo :=
    if s.2 ≤ d.1 then coreDn dv.k.1 (ovDn dv g s.2 b) (d.1 - s.2) dv.lam.1
    else -coreUp dv.k.2 (ovUp dv g d.1 b) (s.2 - d.1) dv.lam.2
  (lo, hi)

/-- Drain current interval on the node box: NMOS `[lo, hi]`, PMOS `[−hi, −lo]`. -/
def drainCur {n r nx : Nat} (N : Netlist n r nx) (B : Box) (Y : List Iv) (dv : Dev n r) : Iv :=
  let t := norm N B Y dv
  let c := corner dv t.1 t.2.1 t.2.2.1 t.2.2.2
  match dv.pol with
  | .n => c
  | .p => negIv c

/-! ## §14.7 Tag `excl(i)` -/

/-- Terminal `t` is free node `i`. -/
def onI {n r : Nat} (t : Node n r) (i : Nat) : Bool := t.idx == some i

/-- `0`/`1` of `onI`. -/
def ind {n r : Nat} (t : Node n r) (i : Nat) : Int := if onI t i then 1 else 0

/-- Add `+c` if `a` is node `i`, `−c` if `b` is; nothing if both or neither. -/
def rowAdd {n r : Nat} (acc c : Iv) (a b : Node n r) (i : Nat) : Iv :=
  if onI a i == onI b i then acc
  else if onI a i then addIv acc c
  else addIv acc (negIv c)

/-- Resistor current interval `a → b` on the node box. -/
def resCur {n r nx : Nat} (N : Netlist n r nx) (B : Box) (Y : List Iv) (a b : Node n r)
    (g : Rat) : Iv :=
  let va := tv N B Y a
  let vb := tv N B Y b
  (floorDiv (g.num * (va.1 - vb.2)) g.den, ceilDiv (g.num * (va.2 - vb.1)) g.den)

/-- One element's term of KCL row `i` on the node box. -/
def rowTerm {n r nx : Nat} (N : Netlist n r nx) (B : Box) (Y : List Iv) (i : Nat) (acc : Iv) :
    ENum n r → Iv
  | .mos dv => if onI dv.d i == onI dv.s i then acc else rowAdd acc (drainCur N B Y dv) dv.d dv.s i
  | .res a b g => if onI a i == onI b i then acc else rowAdd acc (resCur N B Y a b g) a b i
  | .isrc a b c => rowAdd acc c a b i
  | .other => acc

/-- The interval of KCL row `i` on the node box, summed in netlist order (§14.7). -/
def rowIv {n r nx : Nat} (N : Netlist n r nx) (B : Box) (es : List (ENum n r)) (Y : List Iv)
    (i : Nat) : Iv :=
  es.foldl (rowTerm N B Y i) (0, 0)

/-- §14.7: free node `i` and row `i` excludes 0. -/
def exclOk {n r nx : Nat} (N : Netlist n r nx) (B : Box) (es : List (ENum n r)) (Y : List Iv)
    (i : Nat) : Bool :=
  decide (i < n) &&
    (let row := rowIv N B es Y i
     decide (0 < row.1) || decide (row.2 < 0))

/-! ## §14.8 The region of a state -/

/-- `G(xL, xH, aL, aH, cL, cH)` of §14.8.3: `([GmL, GmH], [GdL, GdH])`. -/
def gmgd {n r : Nat} (dv : Dev n r) (xL xH aL aH cL cH : Int) : Iv × Iv :=
  let kL := dv.k.1
  let kH := dv.k.2
  let lL := dv.lam.1
  let lH := dv.lam.2
  let mL := pos (min aL xL)
  let mH := pos (min aH xH)
  let qL := pos cL
  let qH := pos cH
  ((floorDiv (kL * (D2 + lL * xL) * mL) D3, ceilDiv (kH * (D2 + lH * xH) * mH) D3),
   (floorDiv (kL * (2 * (D2 + lL * xL) * qL + lL * mL * (mL + 2 * qL))) (2 * D3),
    ceilDiv (kH * (2 * (D2 + lH * xH) * qH + lH * mH * (mH + 2 * qH))) (2 * D3)))

/-- Forward orientation (source `s`), §14.8.3: `(drain, gate, source)` slope intervals. -/
def mvtFwd {n r : Nat} (dv : Dev n r) (d g s b : Iv) : Iv × Iv × Iv :=
  let aH := ovUp dv g s.1 b
  let aL := ovDn dv g s.2 b
  let cH := g.2 - d.1 - dv.vt.1 + dv.K.2 - (etaU dv s.1 b).1
  let cL := g.1 - d.2 - dv.vt.2 + dv.K.1 - (etaU dv s.2 b).2
  let G := gmgd dv (max 0 (d.1 - s.2)) (d.2 - s.1) aL aH cL cH
  let gm := G.1
  let gd := G.2
  (gd, gm, (-gd.2 - ceilDiv ((D + dv.eta.2) * gm.2) D, -gd.1 - floorDiv ((D + dv.eta.1) * gm.1) D))

/-- Reverse orientation (source `d`), §14.8.3. -/
def mvtRev {n r : Nat} (dv : Dev n r) (d g s b : Iv) : Iv × Iv × Iv :=
  let aH := ovUp dv g d.1 b
  let aL := ovDn dv g d.2 b
  let cH := g.2 - s.1 - dv.vt.1 + dv.K.2 - (etaU dv d.1 b).1
  let cL := g.1 - s.2 - dv.vt.2 + dv.K.1 - (etaU dv d.2 b).2
  let G := gmgd dv (max 0 (s.1 - d.2)) (s.2 - d.1) aL aH cL cH
  let gm := G.1
  let gd := G.2
  ((gd.1 + floorDiv ((D + dv.eta.1) * gm.1) D, gd.2 + ceilDiv ((D + dv.eta.2) * gm.2) D),
   negIv gm, negIv gd)

/-- §14.8.3: the hull over the possible orientations, forward first (forward iff `sL ≤ dH`,
reverse iff `dL ≤ sH`); `none` (the check rejects) when neither is possible. -/
def mvt {n r : Nat} (dv : Dev n r) (d g s b : Iv) : Option (Iv × Iv × Iv) :=
  if s.1 ≤ d.2 then
    let f := mvtFwd dv d g s b
    if d.1 ≤ s.2 then
      let v := mvtRev dv d g s b
      some (hull f.1 v.1, hull f.2.1 v.2.1, hull f.2.2 v.2.2)
    else some f
  else if d.1 ≤ s.2 then some (mvtRev dv d g s b)
  else none

/-- An element with its slope data on the region box. -/
inductive SNum (n r : Nat)
  | mos (d g s : Node n r) (pd pg ps : Iv)
  | res (a b : Node n r) (g : Rat)
  | other

/-- One element's slope data on the box `H` (PMOS on the negated box, no sign flip); `none` when
a MOS has no possible orientation. -/
def slopeOne {n r nx : Nat} (N : Netlist n r nx) (B : Box) (H : List Iv) : ENum n r →
    Option (SNum n r)
  | .mos dv =>
    let t := norm N B H dv
    match mvt dv t.1 t.2.1 t.2.2.1 t.2.2.2 with
    | some p => some (.mos dv.d dv.g dv.s p.1 p.2.1 p.2.2)
    | none => none
  | .res a b g => some (.res a b g)
  | _ => some .other

/-- The slope data of every element on the box `H`; `none` if any MOS has no orientation. -/
def slopeElems {n r nx : Nat} (N : Netlist n r nx) (B : Box) (H : List Iv) :
    List (ENum n r) → Option (List (SNum n r))
  | [] => some []
  | e :: es =>
    match slopeOne N B H e, slopeElems N B H es with
    | some x, some xs => some (x :: xs)
    | _, _ => none

/-- `σ·[lo, hi]` for `σ ∈ {1, −1}` (`[−hi, −lo]` for `−1`). -/
def sgnIv (sig : Int) (a : Iv) : Iv := if 0 < sig then a else negIv a

/-- Add terminal `t`'s interval at column `j`. -/
def termAdd {n r : Nat} (acc : Iv) (sig : Int) (t : Node n r) (j : Nat) (p : Iv) : Iv :=
  if onI t j then addIv acc (sgnIv sig p) else acc

/-- One element's term of slope entry `(i, j)` (§14.8.4). -/
def entryTerm {n r : Nat} (i j : Nat) (acc : Iv) : SNum n r → Iv
  | .mos d g s pd pg ps =>
    let sig := ind d i - ind s i
    if sig == 0 then acc
    else termAdd (termAdd (termAdd acc sig d j pd) sig g j pg) sig s j ps
  | .res a b g =>
    let c := ind a i * (ind a j - ind b j) + ind b i * (ind b j - ind a j)
    if c == 0 then acc
    else addIv acc (floorDiv (c * g.num * D) g.den, ceilDiv (c * g.num * D) g.den)
  | .other => acc

/-- §14.8.4: the `n × n` slope bounds, entry `(i, j) = [Slo_ij, Shi_ij]`. -/
def slopeMat {n r : Nat} (ss : List (SNum n r)) : List (List Iv) :=
  (List.range n).map fun i => (List.range n).map fun j => ss.foldl (entryTerm i j) (0, 0)

/-- `acc + c·f(row)`, entry by entry. -/
def axpy (f : Iv → Int) (acc : List Int) (c : Int) (row : List Iv) : List Int :=
  List.zipWith (fun a s => a + c * f s) acc row

/-- `Σ_j c_j·f(S_j·)` over the rows of `S`. -/
def comb (f : Iv → Int) : List Int → List (List Iv) → List Int → List Int
  | c :: cs, row :: rows, acc => comb f cs rows (axpy f acc c row)
  | _, _, acc => acc

/-- `Σ_k M_ik·w_k` from `mid_k = Σ_j C_ij·(Slo_jk + Shi_jk)` and
`rad_k = Σ_j |C_ij|·(Shi_jk − Slo_jk)`; `k` counts from `k0`. -/
def mRow (i : Nat) : Nat → List Int → List Int → List Int → Int
  | k, m :: ms, rd :: rs, w :: ws =>
    (iabs ((if k == i then 2 * D2 else 0) - m) + rd) * w + mRow i (k + 1) ms rs ws
  | _, _, _, _ => 0

/-- §14.8.5 rows from `i0`: `Σ_k M_ik·w_k < 2·D²·w_i` for every row of `C`. -/
def contractRows (S : List (List Iv)) (w : List Int) (n : Nat) : Nat → List (List Int) → List Int → Bool
  | i, Ci :: Cs, wi :: ws =>
    let z := List.replicate n 0
    let mid := comb (fun s => s.1 + s.2) Ci S z
    let rad := comb (fun s => s.2 - s.1) (Ci.map iabs) S z
    decide (mRow i 0 mid rad w < 2 * D2 * wi) && contractRows S w n (i + 1) Cs ws
  | _, [], [] => true
  | _, _, _ => false

/-- Row `i` of `M` (scale `2·D²`), `k` counting from `k`. -/
def mRowVec (i : Nat) : Nat → List Int → List Int → List Int
  | k, m :: ms, rd :: rs => (iabs ((if k == i then 2 * D2 else 0) - m) + rd) :: mRowVec i (k + 1) ms rs
  | _, _, _ => []

/-- The matrix `M = 2·D²·B` of §14.8.5 (stage value for the vectors; `contractOk` does not build
it). -/
def mMat (n : Nat) (C : List (List Int)) (S : List (List Iv)) : List (List Int) :=
  let z := List.replicate n 0
  (List.range n).map fun i =>
    let Ci := C.getD i []
    mRowVec i 0 (comb (fun s => s.1 + s.2) Ci S z) (comb (fun s => s.2 - s.1) (Ci.map iabs) S z)

/-- §14.8.5. -/
def contractOk (n : Nat) (C : List (List Int)) (S : List (List Iv)) (w : List Int) : Bool :=
  contractRows S w n 0 C w

/-- §14.8.1: `w_i > 0` and `L.w_i ≤ w_i`. -/
def existOk : List Int → List Int → Bool
  | wi :: ws, li :: ls => decide (0 < wi) && decide (li ≤ wi) && existOk ws ls
  | [], [] => true
  | _, _ => false

/-- §14.8.2: `WL_i ≤ cmin_i − w_i` and `cmax_i + w_i ≤ WH_i`. -/
def windowOk : List Iv → List Int → List Int → List Int → Bool
  | v :: vs, a :: as, b :: bs, w :: ws =>
    decide (v.1 ≤ a - w) && decide (b + w ≤ v.2) && windowOk vs as bs ws
  | [], [], [], [] => true
  | _, _, _, _ => false

/-- The region box `H = [cmin − w, cmax + w]`. -/
def regionBox (cmin cmax w : List Int) : List Iv :=
  List.zipWith (fun a bw => (a - bw.2, bw.1 + bw.2)) cmin (List.zip cmax w)

/-- §14.8 for one state: items 1, 2 and the contraction test on `H`. -/
def regionOk {n r nx : Nat} (N : Netlist n r nx) (B : Box) (es : List (ENum n r)) (rc : SRec)
    (win : List Iv) (cmin cmax : List Int) : Bool :=
  let w := rc.wide
  existOk w rc.d.w && windowOk win cmin cmax w &&
    match slopeElems N B (regionBox cmin cmax w) es with
    | some ss => contractOk n rc.d.C (slopeMat ss) w
    | none => false

/-! ## §14.9 Tag `inside(k)` -/

/-- `cmax_i − w_i ≤ YL_i` and `YH_i ≤ cmin_i + w_i` for every node. -/
def insideOk : List Int → List Int → List Int → List Iv → Bool
  | a :: as, b :: bs, w :: ws, y :: ys =>
    decide (b - w ≤ y.1) && decide (y.2 ≤ a + w) && insideOk as bs ws ys
  | [], [], [], [] => true
  | _, _, _, _ => false

/-- The data of a state the node tree reads: `(cmin, cmax, wide)`. -/
structure Hull where
  cmin : List Int
  cmax : List Int
  wide : List Int
  deriving Repr

/-! ## §14.10 The leaf and the check -/

/-- The node tree over the box `Y` with at most `k` more splits on the path. -/
def checkNTree {n r nx : Nat} (N : Netlist n r nx) (B : Box) (es : List (ENum n r))
    (hs : List Hull) : Nat → NTree → List Iv → Bool
  | _, .excl i, Y => exclOk N B es Y i
  | _, .inside k, Y =>
    match hs[k]? with
    | some h => insideOk h.cmin h.cmax h.wide Y
    | none => false
  | 0, .split _ _ _ _, _ => false
  | f + 1, .split i c lo hi, Y =>
    match Y[i]? with
    | some p =>
      decide (i < n) && decide (p.1 ≤ c) && decide (c ≤ p.2) && checkNTree N B es hs f lo (Y.set i (p.1, c)) &&
        checkNTree N B es hs f hi (Y.set i (c, p.2))
    | none => false

/-- The state records against the windows: §6 on each DC leaf, the length of `wide`, §14.8;
collects the hulls (in reverse) for the node tree. -/
def checkRecs {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (B : Box) (th : Iv)
    (es : List (ENum n r)) : List SRec → List (List Iv) → List Hull → Option (List Hull)
  | [], [], acc => some acc.reverse
  | rc :: recs, win :: ws, acc =>
    let h := centreHull B th rc.d
    if checkLeaf N B rc.d Sp && rc.wide.length == n && regionOk N B es rc win h.1 h.2 then
      checkRecs N Sp B th es recs ws (⟨h.1, h.2, rc.wide⟩ :: acc)
    else none
  | _, _, _ => none

/-- §14.10: one parameter leaf on the box `B`, with the fixed windows `W` and search box `Bx`. -/
def checkSLeaf {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (W : List (List Iv))
    (Bx : List Iv) (B : Box) (recs : List SRec) (x : NTree) : Bool :=
  leafPre N B && recs.length == W.length &&
    (let th := leafTheta N B
     let es := prep N B th
     devsOk es &&
     match checkRecs N Sp B th es recs W [] with
     | some hs => checkNTree N B es hs Parse.maxSplits x Bx
     | none => false)

/-- The parameter tree over `B` with at most `k` more splits on the path (§7). -/
def checkSTree {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (W : List (List Iv))
    (Bx : List Iv) : Nat → STree → Box → Bool
  | _, .leaf recs x, B => checkSLeaf N Sp W Bx B recs x
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkSTree N Sp W Bx k lo (lowerBox B dim cut) &&
      checkSTree N Sp W Bx k hi (upperBox B dim cut)

/-! ## Stage values by index (for the conformance vectors) -/

/-- The leaf's elements with their numbers. -/
def prepOf {n r nx : Nat} (N : Netlist n r nx) (B : Box) : List (ENum n r) := prep N B (leafTheta N B)

/-- The devices of the leaf, in netlist order. -/
def devsOf {n r nx : Nat} (N : Netlist n r nx) (B : Box) : List (Dev n r) :=
  (prepOf N B).filterMap fun e =>
    match e with
    | .mos dv => some dv
    | _ => none

/-- `(kL, kH, lL, lH)` per MOS. -/
def devConsts {n r nx : Nat} (N : Netlist n r nx) (B : Box) : List (Int × Int × Int × Int) :=
  (devsOf N B).map fun dv => (dv.k.1, dv.k.2, dv.lam.1, dv.lam.2)

/-- `(cmin, cmax)` of a DC leaf on the parameter box. -/
def hullOf {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) : List Int × List Int :=
  centreHull B (leafTheta N B) L

/-- Drain current interval of MOS `k` on the node box `Y`. -/
def drainAt {n r nx : Nat} (N : Netlist n r nx) (B : Box) (Y : List Iv) (k : Nat) : Iv :=
  match (devsOf N B)[k]? with
  | some dv => drainCur N B Y dv
  | none => (0, 0)

/-- Interval of KCL row `i` on the node box `Y`. -/
def rowAt {n r nx : Nat} (N : Netlist n r nx) (B : Box) (Y : List Iv) (i : Nat) : Iv :=
  rowIv N B (prepOf N B) Y i

/-- `[drain, gate, source]` slope intervals of MOS `k` on the box `H`. -/
def slopesAt {n r nx : Nat} (N : Netlist n r nx) (B : Box) (H : List Iv) (k : Nat) : List Iv :=
  match (devsOf N B)[k]? with
  | some dv =>
    let t := norm N B H dv
    match mvt dv t.1 t.2.1 t.2.2.1 t.2.2.2 with
    | some p => [p.1, p.2.1, p.2.2]
    | none => []
  | none => []

/-- The slope bounds on the box `H`: entry `(i, j) = (Slo_ij, Shi_ij)`; `none` if a MOS has no
orientation. -/
def slopeBoundsAt {n r nx : Nat} (N : Netlist n r nx) (B : Box) (H : List Iv) :
    Option (List (List Iv)) :=
  (slopeElems N B H (prepOf N B)).map slopeMat

/-- `M` of a state record on the parameter box. -/
def mAt {n r nx : Nat} (N : Netlist n r nx) (B : Box) (rc : SRec) : Option (List (List Int)) :=
  let h := hullOf N B rc.d
  (slopeBoundsAt N B (regionBox h.1 h.2 rc.wide)).map (mMat n rc.d.C)

/-- §14.8 verdict of a state record against its fixed window. -/
def regionAt {n r nx : Nat} (N : Netlist n r nx) (B : Box) (rc : SRec) (win : List Iv) : Bool :=
  let h := hullOf N B rc.d
  regionOk N B (prepOf N B) rc win h.1 h.2

/-- §14.9 verdict of a state record on the node box `Y`. -/
def insideAt {n r nx : Nat} (N : Netlist n r nx) (B : Box) (rc : SRec) (Y : List Iv) : Bool :=
  let h := hullOf N B rc.d
  insideOk h.1 h.2 rc.wide Y

end States

/-- **The states check** (spec §14.10): §14.3 holds, and the parameter tree (DC leaves
checked with `States.minSpec N B`) from the root box
of the ranges passes, every leaf with its records and node tree. -/
def checkStates {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx)
    (B : List Interval) (W : List (List Interval)) (t : STree) : Bool :=
  States.structOk N R B W &&
    States.checkSTree N (States.minSpec N B) (W.map fun w => w.map States.ivFix) (B.map States.ivFix)
      Parse.maxSplits t (rootBox R)

/-! ## §14.11 The `NS1` text -/

namespace Parse

/-- `NS1`. -/
def magicStates : Tok := [78, 83, 49]

/-- A state record: a DC leaf body (§8.1) followed by `n` wide half-widths. -/
def srec (n m nmos : Nat) (ts : List Tok) : Option (SRec × List Tok) :=
  match leaf n m nmos ts with
  | none => none
  | some (d, ts) =>
    match takeInts n ts [] with
    | some (wide, ts) => some (⟨d, wide⟩, ts)
    | none => none

/-- `k` state records (collected in reverse in `acc`). -/
def srecs (n m nmos : Nat) : Nat → List Tok → List SRec → Option (List SRec × List Tok)
  | 0, ts, acc => some (acc.reverse, ts)
  | k + 1, ts, acc =>
    match srec n m nmos ts with
    | some (rc, rest) => srecs n m nmos k rest (rc :: acc)
    | none => none

/-- A node tree in prefix order, at most `k` more splits on the path. -/
def ntree : Nat → List Tok → Option (NTree × List Tok)
  | _, [] => none
  | k, t :: ts =>
    if t == [69] then  -- "E"
      match ts with
      | tn :: rest =>
        match natTok tn with
        | some i => some (.excl i, rest)
        | none => none
      | [] => none
    else if t == [73] then  -- "I"
      match ts with
      | tk :: rest =>
        match natTok tk with
        | some i => some (.inside i, rest)
        | none => none
      | [] => none
    else if t == [83] then  -- "S"
      match k, ts with
      | k + 1, tn :: tc :: rest =>
        match natTok tn, intTok tc with
        | some i, some cut =>
          match ntree k rest with
          | none => none
          | some (lo, rest) =>
            match ntree k rest with
            | none => none
            | some (hi, rest) => some (.split i cut lo hi, rest)
        | _, _ => none
      | _, _ => none
    else none

/-- A parameter tree in prefix order, at most `k` more splits on the path; each leaf `P` has
`K` records and a node tree (with its own split limit). -/
def stree (n m nmos K : Nat) : Nat → List Tok → Option (STree × List Tok)
  | _, [] => none
  | k, t :: ts =>
    if t == [80] then  -- "P"
      match srecs n m nmos K ts [] with
      | none => none
      | some (recs, rest) =>
        match ntree maxSplits rest with
        | some (x, rest) => some (.leaf recs x, rest)
        | none => none
    else if t == [83] then  -- "S"
      match k, ts with
      | k + 1, td :: tc :: rest =>
        match natTok td, intTok tc with
        | some dim, some cut =>
          match stree n m nmos K k rest with
          | none => none
          | some (lo, rest) =>
            match stree n m nmos K k rest with
            | none => none
            | some (hi, rest) => some (.split dim cut lo hi, rest)
        | _, _ => none
      | _, _ => none
    else none

end Parse

/-- Parse the UTF-8 bytes of a states certificate (spec §14.11); `none` on any malformed
input. -/
def parseSBytes (bs : List UInt8) : Option STree :=
  match Parse.tokenize bs [] [] with
  | magic :: tn :: tm :: tk :: tK :: rest =>
    if magic == Parse.magicStates then
      match Parse.natTok tn, Parse.natTok tm, Parse.natTok tk, Parse.natTok tK with
      | some n, some m, some nmos, some K =>
        match Parse.stree n m nmos K Parse.maxSplits rest with
        | some (t, []) => some t
        | _ => none
      | _, _, _, _ => none
    else none
  | _ => none

/-- Parse a states certificate (spec §14.11); `none` on any malformed input. -/
def parseSCert (s : String) : Option STree := parseSBytes s.toByteArray.data.toList

/-- Parse a states certificate text and check it; a text that does not parse fails. -/
def checkSCert {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx)
    (B : List Interval) (W : List (List Interval)) (s : String) : Bool :=
  match parseSCert s with
  | some t => checkStates N R B W t
  | none => false

/-! # States v2: slope existence (spec §14.14)

A parallel chain; every v1 function above is unchanged. Per parameter leaf and window a record
`(c0, C, wide)` with a centre `c0` CONSTANT over the leaf: no §6 record, no region tags, no
minimal spec. A state passes iff `wide > 0`, the region `H = [c0 − wide, c0 + wide]` lies in
the window, the mvt slopes on `H` exist, the contraction test holds (v1's `contractOk`) and the
self-map test `2·D·R_i + Σ_k M_ik·wide_k ≤ 2·D²·wide_i` holds, with `R` from the §14.7 row
intervals on the thin box `[c0, c0]` (§14.14.2–§14.14.3). Statement, structure, per-leaf
numbers, node tree and parameter tree are v1's. -/

/-- A v2 state record (§14.14.1): centre `c0`, preconditioner `C`, half-widths `wide` (scale
`D`). -/
structure SRec2 where
  c0 : List Int
  C : List (List Int)
  wide : List Int
  deriving DecidableEq, Repr

/-- Parameter tree of a v2 certificate. -/
inductive STree2
  | split (dim : Nat) (cut : Int) (lo hi : STree2)
  | leaf (recs : List SRec2) (x : NTree)
  deriving DecidableEq, Repr

namespace States

/-- §14.14.1 shape: `c0`, `wide` of length `n`, `C` with `n` rows of length `n`. -/
def shape2 (n : Nat) (rc : SRec2) : Bool :=
  rc.c0.length == n && rc.wide.length == n && rc.C.length == n && rc.C.all (·.length == n)

/-- §14.14.3 item 1: `wide_i > 0`. -/
def widePos (w : List Int) : Bool := w.all fun x => decide (0 < x)

/-- The thin node box `[c0, c0]`. -/
def thinBox (c0 : List Int) : List Iv := c0.map fun c => (c, c)

/-- `(Σ_j max(C_ij·Flo_j, C_ij·Fhi_j), Σ_j min(…))` of one row (scale `D²`), walking the row and
`F` together; `none` on a length mismatch. -/
def rowUL : List Int → List Iv → Option Iv
  | [], [] => some (0, 0)
  | c :: cs, f :: fs =>
    match rowUL cs fs with
    | some r => some (r.1 + max (c * f.1) (c * f.2), r.2 + min (c * f.1) (c * f.2))
    | none => none
  | _, _ => none

/-- `R_i = max(|u_i|, |l_i|)` per row of `C` from the row enclosures `F` (§14.14.2); `none` if a
row's length differs from `F`'s. -/
def resBound : List (List Int) → List Iv → Option (List Int)
  | [], _ => some []
  | Ci :: Cs, F =>
    match rowUL Ci F, resBound Cs F with
    | some ul, some rest => some (max (iabs ul.1) (iabs ul.2) :: rest)
    | _, _ => none

/-- §14.14.2: `R` of a record on the parameter leaf (rows `j = 0 … n−1` of §14.7 on
`[c0, c0]`). -/
def residualBound {n r nx : Nat} (N : Netlist n r nx) (B : Box) (es : List (ENum n r))
    (C : List (List Int)) (c0 : List Int) : Option (List Int) :=
  resBound C ((List.range n).map fun j => rowIv N B es (thinBox c0) j)

/-- §14.14.3 item 4, self-map, rows from `i`: `2·D·R_i + Σ_k M_ik·w_k ≤ 2·D²·w_i`, with
`Σ_k M_ik·w_k = mRow i 0 mid rad w` built exactly as in `contractRows`; a length mismatch
fails. -/
def selfmapRows (S : List (List Iv)) (w : List Int) (n : Nat) :
    Nat → List (List Int) → List Int → List Int → Bool
  | i, Ci :: Cs, Ri :: Rs, wi :: ws =>
    let z := List.replicate n 0
    let mid := comb (fun s => s.1 + s.2) Ci S z
    let rad := comb (fun s => s.2 - s.1) (Ci.map iabs) S z
    decide (2 * D * Ri + mRow i 0 mid rad w ≤ 2 * D2 * wi) && selfmapRows S w n (i + 1) Cs Rs ws
  | _, [], [], [] => true
  | _, _, _, _ => false

/-- §14.14.3 item 4, self-map. -/
def selfmapOk (n : Nat) (C : List (List Int)) (S : List (List Iv)) (R w : List Int) : Bool :=
  selfmapRows S w n 0 C R w

/-- §14.14.3, items 1–4, for one state against its fixed window. -/
def stateOk2 {n r nx : Nat} (N : Netlist n r nx) (B : Box) (es : List (ENum n r)) (rc : SRec2)
    (win : List Iv) : Bool :=
  widePos rc.wide && windowOk win rc.c0 rc.c0 rc.wide &&
    match slopeElems N B (regionBox rc.c0 rc.c0 rc.wide) es with
    | some ss =>
      let S := slopeMat ss
      contractOk n rc.C S rc.wide &&
        match residualBound N B es rc.C rc.c0 with
        | some R => selfmapOk n rc.C S R rc.wide
        | none => false
    | none => false

/-- The v2 records against the windows: shape and §14.14.3; collects the hulls
`⟨c0, c0, wide⟩` (in record order) for the node tree. -/
def checkRecs2 {n r nx : Nat} (N : Netlist n r nx) (B : Box) (es : List (ENum n r)) :
    List SRec2 → List (List Iv) → List Hull → Option (List Hull)
  | [], [], acc => some acc.reverse
  | rc :: recs, win :: ws, acc =>
    if shape2 n rc && stateOk2 N B es rc win then
      checkRecs2 N B es recs ws (⟨rc.c0, rc.c0, rc.wide⟩ :: acc)
    else none
  | _, _, _ => none

/-- §14.14.5: one v2 parameter leaf (§14.3 items 11–13, the records, the node tree). -/
def checkSLeaf2 {n r nx : Nat} (N : Netlist n r nx) (W : List (List Iv)) (Bx : List Iv)
    (B : Box) (recs : List SRec2) (x : NTree) : Bool :=
  leafPre N B && recs.length == W.length &&
    (let es := prep N B (leafTheta N B)
     devsOk es &&
     match checkRecs2 N B es recs W [] with
     | some hs => checkNTree N B es hs Parse.maxSplits x Bx
     | none => false)

/-- The v2 parameter tree over `B` with at most `k` more splits on the path (§7). -/
def checkSTree2 {n r nx : Nat} (N : Netlist n r nx) (W : List (List Iv)) (Bx : List Iv) :
    Nat → STree2 → Box → Bool
  | _, .leaf recs x, B => checkSLeaf2 N W Bx B recs x
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkSTree2 N W Bx k lo (lowerBox B dim cut) &&
      checkSTree2 N W Bx k hi (upperBox B dim cut)

/-- `R` of a v2 record on the parameter box (stage value for the vectors). -/
def residualAt {n r nx : Nat} (N : Netlist n r nx) (B : Box) (rc : SRec2) : Option (List Int) :=
  residualBound N B (prepOf N B) rc.C rc.c0

/-- `M` of a v2 record on its region box (stage value for the vectors). -/
def mAt2 {n r nx : Nat} (N : Netlist n r nx) (B : Box) (rc : SRec2) : Option (List (List Int)) :=
  (slopeBoundsAt N B (regionBox rc.c0 rc.c0 rc.wide)).map (mMat n rc.C)

/-- §14.14.3 verdict of a v2 record against its fixed window (stage value). -/
def stateAt2 {n r nx : Nat} (N : Netlist n r nx) (B : Box) (rc : SRec2) (win : List Iv) : Bool :=
  stateOk2 N B (prepOf N B) rc win

end States

/-- **The v2 states check** (spec §14.14.5): §14.3 holds and the v2 parameter tree from the
root box of the ranges passes. -/
def checkStates2 {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx)
    (B : List Interval) (W : List (List Interval)) (t : STree2) : Bool :=
  States.structOk N R B W &&
    States.checkSTree2 N (W.map fun w => w.map States.ivFix) (B.map States.ivFix)
      Parse.maxSplits t (rootBox R)

namespace Parse

/-- `NS2`. -/
def magicStates2 : Tok := [78, 83, 50]

/-- A v2 record: `c0[n] C[n·n] wide[n]`. -/
def srec2 (n : Nat) (ts : List Tok) : Option (SRec2 × List Tok) :=
  match takeInts n ts [] with
  | none => none
  | some (c0, ts) =>
  match takeRows n n ts [] with
  | none => none
  | some (C, ts) =>
  match takeInts n ts [] with
  | none => none
  | some (wide, ts) => some (⟨c0, C, wide⟩, ts)

/-- `k` v2 records (collected in reverse in `acc`). -/
def srecs2 (n : Nat) : Nat → List Tok → List SRec2 → Option (List SRec2 × List Tok)
  | 0, ts, acc => some (acc.reverse, ts)
  | k + 1, ts, acc =>
    match srec2 n ts with
    | some (rc, rest) => srecs2 n k rest (rc :: acc)
    | none => none

/-- A v2 parameter tree in prefix order, at most `k` more splits on the path; each leaf `P` has
`K` records and a node tree (its own split limit, as `NS1`). -/
def stree2 (n K : Nat) : Nat → List Tok → Option (STree2 × List Tok)
  | _, [] => none
  | k, t :: ts =>
    if t == [80] then  -- "P"
      match srecs2 n K ts [] with
      | none => none
      | some (recs, rest) =>
        match ntree maxSplits rest with
        | some (x, rest) => some (.leaf recs x, rest)
        | none => none
    else if t == [83] then  -- "S"
      match k, ts with
      | k + 1, td :: tc :: rest =>
        match natTok td, intTok tc with
        | some dim, some cut =>
          match stree2 n K k rest with
          | none => none
          | some (lo, rest) =>
            match stree2 n K k rest with
            | none => none
            | some (hi, rest) => some (.split dim cut lo hi, rest)
        | _, _ => none
      | _, _ => none
    else none

end Parse

/-- Parse the UTF-8 bytes of a v2 states certificate (spec §14.14.6); `none` on any malformed
input. -/
def parseSBytes2 (bs : List UInt8) : Option STree2 :=
  match Parse.tokenize bs [] [] with
  | magic :: tn :: tm :: tK :: rest =>
    if magic == Parse.magicStates2 then
      match Parse.natTok tn, Parse.natTok tm, Parse.natTok tK with
      | some n, some _, some K =>
        match Parse.stree2 n K Parse.maxSplits rest with
        | some (t, []) => some t
        | _ => none
      | _, _, _ => none
    else none
  | _ => none

/-- Parse a v2 states certificate (spec §14.14.6); `none` on any malformed input. -/
def parseSCert2 (s : String) : Option STree2 := parseSBytes2 s.toByteArray.data.toList

/-- Parse a v2 states certificate text and check it; a text that does not parse fails. -/
def checkSCert2 {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx)
    (B : List Interval) (W : List (List Interval)) (s : String) : Bool :=
  match parseSCert2 s with
  | some t => checkStates2 N R B W t
  | none => false

end NetCheck
