import Lean
import NetCheck
import NetCheck.Circuit
import NetCheck.Cover
import NetCheck.Data
import NetCheck.Dead
import NetCheck.Degrees
import NetCheck.Dev.Basic
import NetCheck.Dev.Bridge
import NetCheck.Dev.BridgeForced
import NetCheck.Dev.BridgeFreq
import NetCheck.Dev.BridgeFreqX
import NetCheck.Dev.BridgeGain
import NetCheck.Dev.BridgeStates2
import NetCheck.Dev.BW
import NetCheck.Dev.Confine
import NetCheck.Dev.ConfineSlice
import NetCheck.Dev.DC
import NetCheck.Dev.DCX
import NetCheck.Dev.Dead
import NetCheck.Dev.DeadX
import NetCheck.Dev.DiffX
import NetCheck.Dev.DioCheck
import NetCheck.Dev.Fit
import NetCheck.Dev.FitData
import NetCheck.Dev.FitGain
import NetCheck.Dev.FitPVT
import NetCheck.Dev.FitPVTData
import NetCheck.Dev.FitPVTGain
import NetCheck.Dev.Forced
import NetCheck.Dev.Freq
import NetCheck.Dev.FreqPM
import NetCheck.Dev.FreqPMX
import NetCheck.Dev.Gain
import NetCheck.Dev.GainX
import NetCheck.Dev.Level1BD
import NetCheck.Dev.Level1BDStates
import NetCheck.Dev.Level1Lin
import NetCheck.Dev.Level1LinDead
import NetCheck.Dev.Level1LinS
import NetCheck.Dev.Level1T
import NetCheck.Dev.Stab
import NetCheck.Dev.States2
import NetCheck.Dev.States3
import NetCheck.Dev.States3Shard
import NetCheck.Fixed
import NetCheck.Forced
import NetCheck.Form
import NetCheck.Freq
import NetCheck.FreqPM
import NetCheck.FreqPMX
import NetCheck.Gain
import NetCheck.Join
import NetCheck.JoinDev
import NetCheck.JoinFitStab
import NetCheck.JoinFitPVT
import NetCheck.JoinPM
import NetCheck.JoinStates
import NetCheck.JoinX
import NetCheck.Leaf
import NetCheck.Parse
import NetCheck.QForm
import NetCheck.States
import NetCheck.StatesV3
import NetCheck.Unary

/-!
# `lake exe netcheck`: the Lean checker as a resident process for the search

One process per circuit, requests on stdin, one reply line each on stdout (protocol in
`gen/net/leanexe.py`):

    CIRCUIT <name> NBYTES  + Lean source of `netlist`, `ranges`, `spec` [, `gainSpec`] [, `fits`]
    LEAF [pvt-|fit-]dc|[pvt-|fit-]gain|forced|xdc|xwdc|xgain|stab|bw|ugf|ugf2|pm|pmx|states2|
         states3|confine NBYTES  + "B lo hi …" line, then a one-leaf NC1 / NC2 / NC3 / NC6 / NC7 /
         NC4 / NC5 / NS2 / NS3 / NCF text
    CERT [pvt-|fit-]nc1|[pvt-|fit-]nc2|nc3|xnc1|xwnc1|xnc2|nc6|nc7|nc4|nc4-2|nc5|nc5x NBYTES
         + a whole certificate text (nc4: S1 UGF, nc4-2: S2, nc5: PM S3, nc5x: crossover)
    CERT ns2|ncf NBYTES  + a whole NS2 / NCF text; CERT dead|deadx 0 (checks `cand`)

Optional circuit definitions read by some kinds: `gainSpec`, `fits`, `solveSpec`, `wins`
(`xwdc`), `stabSpec` (`stab`, `bw`: its `sigma`), `bwSpec` (`bw`), `ugfSpec` (`ugf`, `ugf2`), `pmSpec`
(`pm`, `pmx`), `xSpec` (`pmx`), `box` and `windows` (`states2`, `states3`, `ns2`), `box` and
`region` (`confine`, `ncf`), `cand` (`dead`, `deadx`). Without `spec` an empty spec stands in.
    QUIT 0

The circuit source is the theorem module's own text: this process elaborates it against the
compiled-in `NetCheck` (core only, so the import is cheap) and evaluates the definitions; the
checks then run as compiled code, on the same `NetCheck` definitions that the theorem's
`native_decide` evaluates: `NetCheck.checkLeaf`/`checkGLeaf`/`checkCert`/`checkGCert` for the
reference model,
`NetCheck.Dev.FitPVT.checkLeaf`/`checkGLeaf`/`checkCertC`/`checkGCertC` for the PVT-box kind
(`pvt-` prefix; the source defines `fits`). A LEAF reply names the first failing conjunct of
the leaf check (the stages are evaluated in the conjunction's order), or gives the tube's node
windows (the claim is made of them).

This file lives outside `NetCheck/` (it uses `Lean` and `unsafe`; `NetCheck/` may use core Lean
only, without `unsafe` and the other constructs that bypass or extend the kernel). It is a
search tool, not a theorem: a module's result is its `native_decide` check in Lean and the
soundness theorem.
-/

namespace NetCheckExe

open Lean NetCheck

/-- A circuit with its dimensions: netlist, ranges, spec, gain spec, coordinate fit table
(PVT-box kind), fit table (fitted kind), solve spec (forced kind), difference windows (`wins`),
decay rate σ (`stabSpec.sigma`), bandwidth spec (`bw`), UGF, PM and crossover specs, the states /
confinement search box, windows and region, the dead-state candidate. -/
abbrev Circ := Σ n r nx : Nat, Netlist n r nx × Ranges nx × Spec n × Option (GainSpec n) ×
  Option (FitTableC nx) × Option FitTable × Option (SolveSpec n) × Option (List (DiffWin n r)) ×
  Option Rat × Option (BWSpec n nx) × Option UgfSpec × Option PMSpec × Option XSpec ×
  Option (List Interval) × Option (List (List Interval)) × Option (List Interval) ×
  Option (List (SrcVal nx))

/-- Every NetCheck module, imported (and linked) so that an EVAL payload's NetCheck imports are
all available and the checks run as compiled code. -/
def allModules : Array Name := #[`NetCheck, `NetCheck.Circuit, `NetCheck.Cover, `NetCheck.Data, `NetCheck.Dead, `NetCheck.Degrees, `NetCheck.Dev.Basic, `NetCheck.Dev.Bridge, `NetCheck.Dev.BridgeForced, `NetCheck.Dev.BridgeFreq, `NetCheck.Dev.BridgeFreqX, `NetCheck.Dev.BridgeGain, `NetCheck.Dev.BridgeStates2, `NetCheck.Dev.BW, `NetCheck.Dev.Confine, `NetCheck.Dev.ConfineSlice, `NetCheck.Dev.DC, `NetCheck.Dev.DCX, `NetCheck.Dev.Dead, `NetCheck.Dev.DeadX, `NetCheck.Dev.DiffX, `NetCheck.Dev.DioCheck, `NetCheck.Dev.Fit, `NetCheck.Dev.FitData, `NetCheck.Dev.FitGain, `NetCheck.Dev.FitPVT, `NetCheck.Dev.FitPVTData, `NetCheck.Dev.FitPVTGain, `NetCheck.Dev.Forced, `NetCheck.Dev.Freq, `NetCheck.Dev.FreqPM, `NetCheck.Dev.FreqPMX, `NetCheck.Dev.Gain, `NetCheck.Dev.GainX, `NetCheck.Dev.Level1BD, `NetCheck.Dev.Level1BDStates, `NetCheck.Dev.Level1Lin, `NetCheck.Dev.Level1LinDead, `NetCheck.Dev.Level1LinS, `NetCheck.Dev.Level1T, `NetCheck.Dev.Stab, `NetCheck.Dev.States2, `NetCheck.Dev.States3, `NetCheck.Dev.States3Shard, `NetCheck.Fixed, `NetCheck.Forced, `NetCheck.Form, `NetCheck.Freq, `NetCheck.FreqPM, `NetCheck.FreqPMX, `NetCheck.Gain, `NetCheck.Join, `NetCheck.JoinDev, `NetCheck.JoinFitStab, `NetCheck.JoinFitPVT, `NetCheck.JoinPM, `NetCheck.JoinStates, `NetCheck.JoinX, `NetCheck.Leaf, `NetCheck.Parse, `NetCheck.QForm, `NetCheck.States, `NetCheck.StatesV3, `NetCheck.Unary]

/-- Read exactly `k` bytes. -/
partial def readN (h : IO.FS.Stream) (k : Nat) (acc : ByteArray := .empty) : IO ByteArray := do
  if acc.size ≥ k then return acc
  let chunk ← h.read (USize.ofNat (k - acc.size))
  if chunk.isEmpty then throw (IO.userError "end of input inside a payload")
  readN h k (acc ++ chunk)

/-- Elaborate `src` (in `namespace name`) on top of `env` and evaluate the circuit. -/
unsafe def loadCirc (env : Environment) (name src : String) : IO (Except String Circ) := do
  let ns := name.toName
  let run (env : Environment) (text : String) : IO (Environment × List String) := do
    let (env', msgs) ← Elab.process text env {} "<circuit>"
    let errs := msgs.toList.filter fun m => m.severity == .error
    let errs ← errs.mapM fun m => m.toString
    return (env', errs)
  let (env1, errs) ← run env s!"namespace {name}\n{src}\nend {name}\n"
  if !errs.isEmpty then return .error ((" ".intercalate errs).replace "\n" " ")
  let has (s : String) := env1.contains (ns ++ s.toName)
  if !(has "netlist" && has "ranges") then
    return .error "the circuit source must define netlist and ranges"
  let g := if has "gainSpec" then "some gainSpec" else "none"
  -- a states, confinement or dead-state circuit has no DC spec: an empty one stands in (every
  -- kind that reads `spec` refuses it by `specSignsOk`)
  let spc := if has "spec" then "spec" else
    "(⟨0, 0, [], [], []⟩ : NetCheck.Spec _)"
  -- `fits` of the fitted kind (`NetCheck.FitTable`) or of the PVT-box kind (`FitTableC nx`)
  let plain := match env1.find? (ns ++ `fits) with
    | some ci => ci.type == mkConst ``NetCheck.FitTable
    | none => false
  let f := if has "fits" && !plain then "some fits" else "none"
  let fp := if plain then "some fits" else "none"
  let sv := if has "solveSpec" then "some solveSpec" else "none"
  let dw := if has "wins" then "some wins" else "none"
  let sg := if has "stabSpec" then "some stabSpec.sigma" else "none"
  let bw := if has "bwSpec" then "some bwSpec" else "none"
  let us := if has "ugfSpec" then "some ugfSpec" else "none"
  let ps := if has "pmSpec" then "some pmSpec" else "none"
  let xs := if has "xSpec" then "some xSpec" else "none"
  let bx := if has "box" then "some box" else "none"
  let wn := if has "windows" then "some windows" else "none"
  let rgn := if has "region" then "some region" else "none"
  let cd := if has "cand" then "some cand" else "none"
  let (env2, errs) ← run env1 s!"namespace {name}\ndef __circ : (Σ n r nx : Nat, NetCheck.Netlist n r nx × NetCheck.Ranges nx × NetCheck.Spec n × Option (NetCheck.GainSpec n) × Option (NetCheck.FitTableC nx) × Option NetCheck.FitTable × Option (NetCheck.SolveSpec n) × Option (List (NetCheck.DiffWin n r)) × Option Rat × Option (NetCheck.BWSpec n nx) × Option NetCheck.UgfSpec × Option NetCheck.PMSpec × Option NetCheck.XSpec × Option (List NetCheck.Interval) × Option (List (List NetCheck.Interval)) × Option (List NetCheck.Interval) × Option (List (NetCheck.SrcVal nx))) := ⟨_, _, _, netlist, ranges, {spc}, {g}, {f}, {fp}, {sv}, {dw}, {sg}, {bw}, {us}, {ps}, {xs}, {bx}, {wn}, {rgn}, {cd}⟩\nend {name}\n"
  if !errs.isEmpty then return .error ((" ".intercalate errs).replace "\n" " ")
  match env2.evalConst Circ {} (ns ++ `__circ) with
  | .ok c => return .ok c
  | .error e => return .error e

/-- The box of a LEAF payload's first line `B lo hi lo hi …`. -/
def parseBox (line : String) : Option Box :=
  match (line.splitOn " ").filter (· ≠ "") with
  | "B" :: nums =>
    let ints := nums.filterMap String.toInt?
    if ints.length ≠ nums.length || ints.length % 2 ≠ 0 then none else
      let rec pairs : List Int → Box
        | a :: b :: t => (a, b) :: pairs t
        | _ => []
      some (pairs ints)
  | _ => none

/-- The node windows of a tube pass, `lo hi` per node at D. -/
def windows (n : Nat) (X : List Form) : String :=
  " ".intercalate ((List.range n).map fun i =>
    let x := X.getD i (Form.const 0 0)
    s!"{x.lo} {x.hi}")

/-- The reference leaf check, stage by stage (the conjuncts of `checkLeaf` in order). -/
def refLeaf {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (Sp : Spec n) :
    Except String String :=
  if !structureOk N B L Sp then .error "structure" else
  let T := circuitForms N B L
  let B2 := boundBOf n (tubeLt N) L.C T.jac
  let rho := residualRho N B L
  if !guardsOk L T then .error "region"
  else if !contractionOk n B2 L.w then .error "contraction"
  else if !selfMapOk n B2 rho L.w then .error "self-map"
  else if !specsOk N Sp T then .error "spec"
  else if !claimOk Sp T.X L.w then .error "claim"
  else .ok (windows n T.X)

/-- The PVT-box leaf check, stage by stage (the conjuncts of `Dev.FitPVT.checkLeaf`). -/
def pvtLeaf {n r nx : Nat} (fits : FitTableC nx) (N : Netlist n r nx) (B : Box) (L : LeafData)
    (Sp : Spec n) : Except String String :=
  if !structureOk N B L Sp then .error "structure" else
  let T := Dev.FitPVT.circuitForms fits N B L
  let B2 := boundBOf n (tubeLt N) L.C T.jac
  let rho := Dev.FitPVT.residualRho fits N B L
  if !Dev.FitPVT.guardsOk fits N T then .error "region"
  else if !contractionOk n B2 L.w then .error "contraction"
  else if !selfMapOk n B2 rho L.w then .error "self-map"
  else if !claimOk Sp T.X L.w then .error "claim"
  else .ok (windows n T.X)

/-- The fitted-kind leaf check, stage by stage (the conjuncts of `Dev.Fit.checkLeaf`). -/
def fitLeaf {n r nx : Nat} (fits : FitTable) (N : Netlist n r nx) (B : Box) (L : LeafData)
    (Sp : Spec n) : Except String String :=
  if !structureOk N B L Sp then .error "structure" else
  let T := Dev.Fit.circuitForms fits N B L
  let B2 := boundBOf n (tubeLt N) L.C T.jac
  let rho := Dev.Fit.residualRho fits N B L
  if !Dev.Fit.guardsOk fits N T then .error "region"
  else if !contractionOk n B2 L.w then .error "contraction"
  else if !selfMapOk n B2 rho L.w then .error "self-map"
  else if !claimOk Sp T.X L.w then .error "claim"
  else .ok (windows n T.X)

/-- The forced leaf check (spec §12), stage by stage (the conjuncts of `checkForcedLeaf`). -/
def forcedLeaf {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n)
    (S : SolveSpec n) (B : Box) (L : LeafData) (g : GainData) : Except String String :=
  let T := fTube N S B L
  let B2 := fB N S B L
  let rho := fRho N S B L
  let Bg2 := gainBg n (tubeLt N) g T.jac
  let Rg := gainRg n (tubeLt N) g T.jac (fR N S B L)
  if !forcedStructureOk N Sp G S B L g then .error "structure"
  else if !guardsOk L T then .error "region"
  else if !contractionOk n B2 L.w then .error "contraction"
  else if !selfMapOk n B2 rho L.w then .error "self-map"
  else if !specsOk N Sp T then .error "spec"
  else if !offsetOk S (offsetForm N S B L) then .error "offset"
  else if !claimOk Sp T.X L.w then .error "claim"
  else if !(gainRowsOk n Bg2 Rg g.w && gainMinOk G (gainBound (gainSg G) g.x g.w S.node.val))
    then .error "gain"
  else .ok (windows n T.X)

/-- The X-path leaf check (spec §16, §17: offsets, ranged resistors, diodes; record `level1t`),
stage by stage (the conjuncts of `Dev.checkLeafX` in order). -/
def xLeaf {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (Sp : Spec n) :
    Except String String :=
  if !structureOk N B L Sp then .error "structure" else
  let T := Dev.circuitFormsX Dev.level1t N B L
  let B2 := boundBOf n (Dev.tubeLtX N) L.C T.1.jac
  let rho := Dev.residualRhoX Dev.level1t N B L
  if !Dev.guardsOkX Dev.level1t L T then .error "region"
  else if !contractionOk n B2 L.w then .error "contraction"
  else if !selfMapOk n B2 rho L.w then .error "self-map"
  else if !Dev.specsOk Dev.level1t N Sp T.1 then .error "spec"
  else if !claimOk Sp T.1.X L.w then .error "claim"
  else .ok (windows n T.1.X)

def reply : Except String String → String
  | .ok w => if w.isEmpty then "ok" else s!"ok {w}"
  | .error s => s!"fail {s}"

/-- The reply of a LEAF: the verdict is the checker's own function (`ok`); the stage chain only
names the stage, and a disagreement between the two is an `err`. -/
def verdict (dcOk : Bool) (stages : Except String String) (gainOk : Bool := true)
    (stage : String := "gain") : String :=
  match dcOk, stages with
  | true, .ok w => if gainOk then reply (.ok w) else s!"fail {stage}"
  | false, .error s => s!"fail {s}"
  | _, _ => "err stage chain disagrees with the checker"

/-- The three device kinds of LEAF/CERT: the reference model, `pvt-` (coordinate fits), `fit-`
(fits). -/
inductive Kind | ref | pvt | fit

/-- Split a kind prefix off. -/
def kindOf (s : String) : Kind × String :=
  if s.startsWith "pvt-" then (.pvt, (s.drop 4).toString)
  else if s.startsWith "fit-" then (.fit, (s.drop 4).toString)
  else (.ref, s)

/-- Answer one LEAF request. -/
def leaf (c : Circ) (kind : String) (payload : String) : String :=
  let ⟨n, _, _, N, _, Sp, G, F, FP, SV, DW, SG, BWS, US, PS, XS, BX, WN, RGN, _⟩ := c
  match payload.splitOn "\n" with
  | [] => "err empty LEAF payload"
  | first :: rest =>
    match parseBox first with
    | none => "err bad box line"
    | some B =>
      let text := "\n".intercalate rest
      -- the X path (reference record `level1t`; diodes by `shockleyDio` in the cover only)
      if kind == "xdc" || kind == "xwdc" then
        match parseCert text with
        | some (.leaf L) =>
          let dcOk := Dev.checkLeafX Dev.level1t N B L Sp
          if kind == "xdc" then verdict dcOk (xLeaf N B L Sp) else
          match DW with
          | none => "err xwdc request but the circuit defines no wins"
          | some W =>
            let all := Dev.checkLeafXW Dev.level1t N B L Sp W
            let dOk := Dev.diffsOk N B L W
            if all != (dcOk && dOk) then "err xwdc verdict disagrees with its conjuncts" else
            match verdict dcOk (xLeaf N B L Sp) with
            | r@"err stage chain disagrees with the checker" => r
            | r => if dcOk && !dOk then "fail diff" else r
        | _ => "err not a one-leaf NC1 text"
      else if kind == "xgain" then
        match G with
        | none => "err xgain request but the circuit defines no gainSpec"
        | some G =>
          match parseGCert text with
          | some (.leaf L g) =>
            let dcOk := Dev.checkLeafX Dev.level1t N B L Sp
            let gOk := Dev.checkGainLeafX Dev.level1t N G B L g
            if Dev.checkGLeafX Dev.level1t N B L Sp G g != (dcOk && gOk) then
              "err gain verdict disagrees with its conjuncts" else
            verdict dcOk (xLeaf N B L Sp) gOk
          | _ => "err not a one-leaf NC2 text"
      -- closed-loop stability (§19) and bandwidth (§20), record `level1t`
      else if kind == "stab" || kind == "bw" then
        match SG with
        | none => s!"err {kind} request but the circuit defines no stabSpec"
        | some sg =>
          let dcOk (L : LeafData) := Dev.checkLeaf Dev.level1t N B L Sp
          if kind == "stab" then
            match parseYCert text with
            | some (.leaf L y) =>
              let yOk := Dev.stabLeafOk Dev.level1t N B L sg y
              if Dev.checkStabLeaf Dev.level1t N B L Sp sg y != (dcOk L && yOk) then
                "err stab verdict disagrees with its conjuncts" else
              verdict (dcOk L) (refLeaf N B L Sp) yOk "stab"
            | _ => "err not a one-leaf NC6 text"
          else
            match BWS with
            | none => "err bw request but the circuit defines no bwSpec"
            | some W =>
              match parseWCert text with
              | some (.leaf L y ws mus) =>
                let yOk := Dev.stabLeafOk Dev.level1t N B L sg y
                let wOk := Dev.bwLeafOk Dev.level1t N B L W ws mus
                if Dev.checkBWLeaf Dev.level1t N B L Sp sg W y ws mus != (dcOk L && yOk && wOk)
                  then "err bw verdict disagrees with its conjuncts" else
                if dcOk L && !yOk then "fail stab" else
                verdict (dcOk L) (refLeaf N B L Sp) wOk "bw"
              | _ => "err not a one-leaf NC7 text"
      -- frequency (§13; reference checker): DC stages, then gain, then the frequency stage
      else if kind == "ugf" || kind == "ugf2" || kind == "pm" || kind == "pmx" then
        match G with
        | none => s!"err {kind} request but the circuit defines no gainSpec"
        | some G =>
          let fin (L : LeafData) (g : GainData) (all fOk : Bool) : String :=
            let dcOk := checkLeaf N B L Sp
            let gOk := checkGainLeaf N G B L g
            if all != (dcOk && gOk && fOk) then s!"err {kind} verdict disagrees with its conjuncts"
            else if dcOk && !gOk then "fail gain"
            else verdict dcOk (refLeaf N B L Sp) fOk kind
          if kind == "ugf" || kind == "ugf2" then
            match US with
            | none => s!"err {kind} request but the circuit defines no ugfSpec"
            | some U =>
              match parseUCert text with
              | some (.leaf L g ws) =>
                if kind == "ugf" then
                  fin L g (checkULeaf N B L Sp G U g ws) (checkUgfLeaf N G U B L ws)
                else fin L g (checkULeaf2 N B L Sp G U g ws) (checkUgfLeaf2 N G U B L ws)
              | _ => "err not a one-leaf NC4 text"
          else
            match PS with
            | none => s!"err {kind} request but the circuit defines no pmSpec"
            | some P =>
              match parsePMCert text with
              | some (.leaf L g ws mus) =>
                if kind == "pm" then
                  fin L g (checkPMLeaf2 N B L Sp G P g ws mus) (pmLeafOk2 N G P B L ws mus)
                else match XS with
                  | none => "err pmx request but the circuit defines no xSpec"
                  | some X =>
                    fin L g (checkPMXLeaf N B L Sp G P X g ws mus) (pmxLeafOk N G P X B L ws mus)
              | _ => "err not a one-leaf NC5 text"
      -- all DC states v2 (§14.14), v3 (§14.15) and confinement, reference records; no windows
      -- in the reply
      else if kind == "states2" || kind == "states3" || kind == "confine" then
        match BX with
        | none => s!"err {kind} request but the circuit defines no box"
        | some bx =>
          let Bs := bx.map States.ivFix
          let pre := States.leafPre N B
          let es := Dev.prepG Dev.level1tS N B (leafTheta N B)
          let dOk := Dev.devsOkG Dev.level1tS es
          let fin (all : Bool) (st : String) : String :=
            match all, st with
            | true, "" => "ok"
            | false, "" => "err stage chain disagrees with the checker"
            | false, st => s!"fail {st}"
            | true, _ => "err stage chain disagrees with the checker"
          if kind == "confine" then
            match RGN with
            | none => "err confine request but the circuit defines no region"
            | some rg =>
              match parseCCert text with
              | some (.leaf t) =>
                let Rg := rg.map States.ivFix
                fin (Dev.checkCLeafG Dev.level1tS Dev.level1t true N Rg Bs B t)
                  (if !pre then "pre" else if !dOk then "devs" else
                   if !States3.checkXT n (Dev.cleafOk Dev.level1tS Dev.level1t true N B es Rg)
                     Parse.maxSplits t Bs then "ntree" else "")
              | _ => "err not a one-leaf NCF text"
          else
          match WN with
          | none => s!"err {kind} request but the circuit defines no windows"
          | some wn =>
            let W := wn.map fun w => w.map States.ivFix
            if kind == "states2" then
              match parseSCert2 text with
              | some (.leaf recs x) =>
                fin (Dev.checkSLeaf2G Dev.level1tS N W Bs B recs x)
                  (if !(pre && recs.length == W.length) then "pre" else if !dOk then "devs" else
                   match Dev.checkRecs2G Dev.level1tS N B es recs W [] with
                   | none => "recs"
                   | some hs =>
                     if !Dev.checkNTreeG Dev.level1tS N B es hs Parse.maxSplits x Bs then "ntree"
                     else "")
              | _ => "err not a one-leaf NS2 text"
            else
              match parseSCert3 text with
              | some (.leaf d) =>
                let all := Dev.checkSLeaf3G Dev.level1tS Dev.level1t true N W Bs B d
                fin all (if !(pre && d.recs.length == W.length && d.tts.length == W.length &&
                    d.extLo.length == W.length && d.extHi.length == W.length) then "pre"
                  else if !dOk then "devs" else if all then "" else "states")
              | _ => "err not a one-leaf NS3 text"
      else
      let (kd, k) := kindOf kind
      match kd, F, FP with
      | .pvt, none, _ => "err pvt- request but the circuit defines no coordinate fits"
      | .fit, _, none => "err fit- request but the circuit defines no FitTable fits"
      | _, _, _ =>
      let fits := F.getD []
      let fitsP := FP.getD []
      let stages (L : LeafData) := match kd with
        | .pvt => pvtLeaf fits N B L Sp
        | .fit => fitLeaf fitsP N B L Sp
        | .ref => refLeaf N B L Sp
      let dcOk (L : LeafData) := match kd with
        | .pvt => Dev.FitPVT.checkLeaf fits N B L Sp
        | .fit => Dev.Fit.checkLeaf fitsP N B L Sp
        | .ref => checkLeaf N B L Sp
      if k == "dc" then
        match parseCert text with
        | some (.leaf L) => verdict (dcOk L) (stages L)
        | _ => "err not a one-leaf NC1 text"
      else if k == "gain" then
        match G with
        | none => "err gain request but the circuit defines no gainSpec"
        | some G =>
          match parseGCert text with
          | some (.leaf L g) =>
            let all := match kd with
              | .pvt => Dev.FitPVT.checkGLeaf fits N B L Sp G g
              | .fit => Dev.Fit.checkGLeaf fitsP N B L Sp G g
              | .ref => checkGLeaf N B L Sp G g
            let gOk := match kd with
              | .pvt => Dev.FitPVT.checkGainLeaf fits N G B L g
              | .fit => Dev.Fit.checkGainLeaf fitsP N G B L g
              | .ref => checkGainLeaf N G B L g
            -- the dc part is the checker's own `checkLeaf`; the gain conjunct its own
            -- `checkGainLeaf`; the verdict is `checkGLeaf`'s
            if all != (dcOk L && gOk) then "err gain verdict disagrees with its conjuncts" else
            verdict (dcOk L) (stages L) gOk
          | _ => "err not a one-leaf NC2 text"
      else if k == "forced" then
        match kd, G, SV with
        | .ref, some G, some S =>
          match parseFCert text with
          | some (.leaf L g) =>
            let ok := checkForcedLeaf N Sp G S B L g
            match ok, forcedLeaf N Sp G S B L g with
            | true, .ok w => reply (.ok w)
            | false, .error st => s!"fail {st}"
            | _, _ => "err stage chain disagrees with the checker"
          | _ => "err not a one-leaf NC3 text"
        | .ref, _, _ => "err forced request but the circuit defines no gainSpec / solveSpec"
        | _, _, _ => s!"err no forced check for kind {kind}"
      else s!"err unknown LEAF kind {kind}"

/-- Answer one CERT request. -/
def cert (c : Circ) (kind : String) (text : String) : String :=
  let ⟨_, _, _, N, R, Sp, G, F, FP, SV, DW, SG, BWS, US, PS, XS, BX, WN, RGN, CD⟩ := c
  let b : Except String Bool :=
    match kind, G, F, FP with
    | "ns2", _, _, _ => match BX, WN with
      | some bx, some wn => .ok (checkSCert2 N R bx wn text)
      | _, _ => .error "err CERT ns2 but the circuit defines no box / windows"
    | "ncf", _, _, _ => match BX, RGN with
      | some bx, some rg => .ok (checkCCert N R bx rg text)
      | _, _ => .error "err CERT ncf but the circuit defines no box / region"
    | "dead", _, _, _ => match CD with
      | some cd => .ok (Dead.checkDead N R cd)
      | none => .error "err CERT dead but the circuit defines no cand"
    | "deadx", _, _, _ => match CD with
      | some cd => .ok (Dev.checkDeadX Dev.level1tD Dev.shockleyDio N R cd)
      | none => .error "err CERT deadx but the circuit defines no cand"
    | "nc4", some G, _, _ => match US with
      | some U => .ok (checkUCert N R Sp G U text)
      | none => .error "err CERT nc4 but the circuit defines no ugfSpec"
    | "nc4-2", some G, _, _ => match US with
      | some U => .ok (checkUCert2 N R Sp G U text)
      | none => .error "err CERT nc4-2 but the circuit defines no ugfSpec"
    | "nc5", some G, _, _ => match PS with
      | some P => .ok (checkPMCert2 N R Sp G P text)
      | none => .error "err CERT nc5 but the circuit defines no pmSpec"
    | "nc5x", some G, _, _ => match PS, XS with
      | some P, some X => .ok (checkPMXCert N R Sp G P X text)
      | _, _ => .error "err CERT nc5x but the circuit defines no pmSpec / xSpec"
    | "nc6", _, _, _ => match SG with
      | some sg => .ok (Dev.checkStabCert Dev.level1t N R Sp sg text)
      | none => .error "err CERT nc6 but the circuit defines no stabSpec"
    | "nc7", _, _, _ => match SG, BWS with
      | some sg, some W => .ok (Dev.checkBWCert Dev.level1t N R Sp sg W text)
      | _, _ => .error "err CERT nc7 but the circuit defines no stabSpec / bwSpec"
    | "xnc1", _, _, _ => .ok (Dev.checkCertX Dev.level1t Dev.shockleyDio N R Sp text)
    | "xwnc1", _, _, _ => match DW with
      | some W => .ok (Dev.checkCertXW Dev.level1t Dev.shockleyDio N R Sp W text)
      | none => .error "err CERT xwnc1 but the circuit defines no wins"
    | "xnc2", some G, _, _ => .ok (Dev.checkGCertX Dev.level1t N R Sp G text)
    | "nc3", some G, _, _ => match SV with
      | some S => .ok (checkFCert N R Sp G S text)
      | none => .error "err CERT nc3 but the circuit defines no solveSpec"
    | "nc1", _, _, _ => .ok (checkCert N R Sp text)
    | "nc2", some G, _, _ => .ok (checkGCert N R Sp G text)
    | "pvt-nc1", _, some fits, _ => .ok (Dev.FitPVT.checkCertC fits N R Sp text)
    | "pvt-nc2", some G, some fits, _ => .ok (Dev.FitPVT.checkGCertC fits N R Sp G text)
    | "fit-nc1", _, _, some fits => .ok (Dev.Fit.checkCertF fits N R Sp text)
    | "fit-nc2", some G, _, some fits => .ok (Dev.Fit.checkGCert fits N R Sp G text)
    | _, _, _, _ => .error s!"err CERT {kind} does not fit the circuit (gainSpec / fits)"
  match b with
  | .ok true => "ok"
  | .ok false => "fail"
  | .error e => e

/-- EVAL: the payload is `import NetCheck…` lines, then a generated module's definitions ending
with `def gateVerdict : Bool := …` (the left-hand sides of its checked theorems). The tail is
elaborated in `namespace ns` on the base environment (every NetCheck module; any other import is
an error) and `gateVerdict` is evaluated. -/
unsafe def eval (env : Environment) (ns : String) (payload : String) : IO String := do
  let lines := payload.splitOn "\n"
  let isHead (l : String) := l.startsWith "import " || l.trimAscii.isEmpty
  let head := lines.takeWhile isHead
  let tail := "\n".intercalate (lines.drop head.length)
  for l in head do
    if l.startsWith "import " then
      let m := (l.drop 7).trimAscii.toString
      if !(m == "NetCheck" || m.startsWith "NetCheck.") then
        return s!"err import {m}: only NetCheck modules"
      if (env.getModuleIdx? m.toName).isNone then
        return s!"err import {m}: no such NetCheck module"
  let (env', msgs) ← Elab.process s!"namespace {ns}\n{tail}\nend {ns}\n" env {} "<eval>"
  let errs := msgs.toList.filter fun m => m.severity == .error
  if !errs.isEmpty then
    let es ← (errs.take 3).mapM fun m => m.toString
    return s!"err {((" ".intercalate es).replace "\n" " ")}"
  match env'.evalConst Bool {} (ns.toName ++ `gateVerdict) with
  | .ok true => return "ok"
  | .ok false => return "fail"
  | .error e => return s!"err {e.replace "\n" " "}"

/-- The request loop (iterative: one process answers any number of requests). -/
unsafe def loop (env : Environment) (inp : IO.FS.Stream) (out : IO.FS.Stream) : IO Unit := do
  let mut c : Option Circ := none
  repeat
    let line ← inp.getLine
    if line.isEmpty then return
    let clean := String.mk (line.toList.filter fun ch => ch != '\n' && ch != '\r')
    let ws := (clean.splitOn " ").filter (· ≠ "")
    let some nb := ws.getLast?.bind String.toNat?
      | out.putStrLn "err bad request line"; out.flush; continue
    let bytes ← readN inp nb
    let payload := String.fromUTF8! bytes
    let r ← match ws with
      | ["QUIT", _] => return
      | ["CIRCUIT", name, _] =>
        match ← loadCirc env name payload with
        | .ok c' => c := some c'; pure "ok"
        | .error e => pure s!"err {e}"
      | ["LEAF", kind, _] => pure (match c with
        | none => "err no CIRCUIT yet"
        | some c => leaf c kind payload)
      | ["CERT", kind, _] => pure (match c with
        | none => "err no CIRCUIT yet"
        | some c => cert c kind payload)
      | ["EVAL", ns, _] => eval env ns payload
      | _ => pure "err unknown request"
    out.putStrLn r
    out.flush

end NetCheckExe

open Lean in
unsafe def main (_args : List String) : IO Unit := do
  -- search path: Lean's own library and this package's build (the executable sits in
  -- `.lake/build/bin`, the oleans in `.lake/build/lib/lean`); NetCheck is core only.
  -- the sysroot is the package's toolchain: `lean --print-prefix` run in the package root
  -- (`.lake/build/bin/netcheck` → three levels up), so elan reads its `lean-toolchain`
  -- whatever the caller's working directory; `LEAN_SYSROOT` overrides
  let exe ← IO.appPath
  let build := exe.parent.bind (·.parent)
  let lib := build.map (· / "lib" / "lean")
  let root := build.bind (·.parent) |>.bind (·.parent)
  let sysroot ← match (← IO.getEnv "LEAN_SYSROOT") with
    | some r => pure (System.FilePath.mk r)
    | none => do
      let out ← IO.Process.output { cmd := "lean", args := #["--print-prefix"], cwd := root }
      if out.exitCode != 0 then
        throw (IO.userError s!"netcheck: `lean --print-prefix` failed in {root}: {out.stderr}")
      pure (System.FilePath.mk out.stdout.trimAscii.toString)
  initSearchPath sysroot (lib.toList)
  enableInitializersExecution
  let env ← importModules (NetCheckExe.allModules.map fun m => { module := m }) {} (loadExts := true)
  NetCheckExe.loop env (← IO.getStdin) (← IO.getStdout)
