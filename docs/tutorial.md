# Your first proof

A ten-minute tutorial. You will read a small amplifier's netlist and its ranges file, prove
that it meets its specification over the whole range, read the theorem, and then change one
requirement so that the proof fails and see what the tool reports. You need a finished setup
(`./analog setup`, see the [README](../README.md)). Terms are defined in the
[glossary](glossary.md).

Contents:

- [1. The circuit](#1-the-circuit)
- [2. The ranges and the requirement](#2-the-ranges-and-the-requirement)
- [3. Prove it](#3-prove-it)
- [4. Read the result](#4-read-the-result)
- [Make it fail](#make-it-fail)
- [Next steps](#next-steps)

## 1. The circuit

The example is a five-transistor amplifier (an OTA) with its output tied to its inverting
input, so the output follows the input. Its netlist is `specs/net/ota5_unity.sp`:

```
M1   A   vcm P   0   nfet_01v8 W=8   L=1
M2   OUT OUT P   0   nfet_01v8 W=8   L=1
M3   A   A   vdd vdd pfet_01v8 W=12  L=1
M4   OUT A   vdd vdd pfet_01v8 W=12  L=1
M5   P   VBN 0   0   nfet_01v8 W=16  L=1
MB1  VBN VBN 0   0   nfet_01v8 W=16  L=1

vdd  vdd 0   1.8
vcm  vcm 0   0.9
iref vdd VBN 20u
```

Line by line:

- `M1` and `M2` are the input pair. `M1`'s gate is the input `vcm`. `M2`'s gate is the
  output `OUT`: that connection is the feedback.
- `M3` and `M4` are the PMOS current mirror that loads the pair.
- `M5` is the tail current source. `MB1` is a diode-connected device that sets `M5`'s gate
  voltage from the reference current.
- Each `M` line reads: drain, gate, source, bulk, model name, width and length in
  micrometres.
- `vdd` is the supply, `vcm` the input voltage, `iref` the reference current. The values
  here (1.8 V, 0.9 V, 20 µA) are nominal only. The ranges file replaces them by ranges.

The circuit has four unknown node voltages: `A`, `P`, `OUT` and `VBN`.

## 2. The ranges and the requirement

The ranges file is `specs/net/ota5_unity.toml`. It says over which conditions the circuit
must work, and what "work" means.

```toml
[temperature]
lo_c = -40
hi_c = 125
ref_c = 27
```

Every temperature from −40 °C to 125 °C. `ref_c` is the temperature at which the threshold
voltages below are given.

```toml
[process.n]
mucox = [270, 330]        # µA/V²
vt0 = [0.40, 0.45]        # V at ref_c
eta = [0.15, 0.25]        # body-effect slope of the threshold
kappa = 0.001             # V/K
lambda0 = 0.08            # µm/V; lambda = lambda0 / L
```

The NMOS transistors. Three quantities vary from chip to chip and are given as ranges: the
gain factor `mucox`, the threshold voltage `vt0` and the body-effect slope `eta`. Two are
fixed: the threshold's temperature coefficient `kappa` and the channel-length modulation
`lambda0`. The file has the same table for the PMOS transistors, `[process.p]`.

These numbers were entered by hand for this example. They describe the project's square-law
transistor model, not a real process.

```toml
[sources.vdd]
value = [1.75, 1.85]      # V

[sources.vcm]
value = [0.80, 1.00]      # V, input common mode

[sources.iref]
value = [19, 21]          # µA
```

The supply, the input voltage and the reference current, each as a range.

```toml
[spec]
margin = 0.02             # required vds - vdsat, V
d_min = 0.02              # required overdrive vgs - vt, V
triode_by_design = []
```

The requirement. Every transistor must be in saturation with 20 mV to spare (`margin`), and
must be turned on by at least 20 mV (`d_min`). No transistor is exempt.

Together these ranges form a box with ten dimensions: three process values for each of the
two polarities, the temperature, and the three sources. The theorem will hold at every point
of that box.

## 3. Prove it

`./analog example` runs the proof of this example. The stored run below used the equivalent
full command, with one search worker and an explicit output file:

```
$ ./analog prove specs/net/ota5_unity.sp specs/net/ota5_unity.toml --jobs 1 -o <out>/QuickStart.lean
== search and certificate (untrusted search; each sub-box judged by the gate named below)
prove: silk cross-check: passed (second reader agrees)
search specs/net/ota5_unity.sp specs/net/ota5_unity.toml T=[-40.00, 125.00] C rule=tight theta_column=True aux=True quad=True target margin +1.0 mV jobs=1
search: 1 tasks after 0 boxes in the main process
search done: leaves 34, boxes tried 67, open 0, covered 100.0000 %, wall 1.5 s, cpu 0.6 s (of which Lean gate (wall) 0.9 s)
  total ops 0, ops/leaf 0
  splits: region 12 (of which ambiguous on the centre forms 0), contraction 21, self-map 0, spec 0, no-solve 0; float-accepted leaves rejected by the gate (lean): 0
  certificate written to /tmp/tmpt4m578x9/cert.json
  claim written to /tmp/tmpt4m578x9/cert.json.claim.json (Lean checker: certificate accepted with it)
prove: gate: Lean checker accepts the certificate (nc1, 34 leaves) with the claim
  gate: Lean checker EVAL of the module's checked expressions: ok
prove: wrote <out>/QuickStart.lean (27045 bytes, 34 leaves, search 2.2 s, total 3.1 s)
  A      window [0.9908, 1.2899] V  isolation radius 0.000168 V
  P      window [0.1548, 0.5261] V  isolation radius 0.000340 V
  OUT    window [0.7874, 1.0172] V  isolation radius 0.000317 V
  VBN    window [0.3992, 0.5995] V  isolation radius 0.000028 V
  spec: every MOS not exempt has vds - vdsat >= 0.02 V and vgs - vt >= 0.02 V; exempt (triode_by_design): none
  model: level1t (the reference level-1 model), hand-entered ranges (ota5_unity.toml); not fitted to a PDK, not a statement about silicon
== Lean check and audit of <out>/QuickStart.lean
   building what the file imports: NetCheck AnalogLean.Net.Sound

/-- The ranges contain a parameter point, and for every parameter point in the ranges the circuit
has a DC solution that meets the spec, isolated within the claimed radius at every node.
Other DC solutions outside the isolation radius are not excluded (a self-biased circuit may have dead states).
Devices exempt from the saturation requirement (declared triode by design): none. -/
theorem dc :
    (∃ p : Net.Params 3, p.In ranges) ∧
    ∀ p : Net.Params 3, p.In ranges → ∃ v : Fin 4 → ℝ,
      Net.IsDCSolution netlist p v ∧ Net.MeetsSpec netlist spec p v ∧
      ∀ v' : Fin 4 → ℝ, Net.IsDCSolution netlist p v' →
        (∀ i, |v' i - v i| ≤ (spec.rad i : ℝ)) → v' = v

PROVEN in Lean for every parameter point of the ranges: <out>/QuickStart.lean
Result: theorem dc; device model level1t.
Audited: generated-file shape, statement template, and axioms: the three standard ones plus
this file's own native_decide axioms, 1 (one per compiled check of a certificate or of a part of it).
Trust: the Lean kernel AND Lean's compiler, interpreter and runtime, which evaluate the
certificate checks under native_decide; here the checker's code is run by Lean's interpreter (NetCheck is not precompiled).
This run is not a kernel-only proof (./analog signoff <Name> is, for a committed module of a kind it supports).
Audit command: ./analog check <out>/QuickStart.lean
About: the project's transistor model (level1t) with the ranges of ota5_unity.toml
(hand-entered values, not fitted to a foundry model). Not a statement about silicon.
```

What happened, in order:

1. **Search.** The line `search done` reports 34 leaves: the search split the box into 34
   sub-boxes and found, for each, the data that shows the requirement holds on all of it.
   `covered 100.0000 %` means the sub-boxes cover the whole box.
2. **Gate.** `Lean checker accepts the certificate`: the checker program, which is written
   in Lean, accepted those 34 sub-boxes.
3. **Theorem file.** `prove: wrote <out>/QuickStart.lean`. Without `-o`, the file is
   `user_proofs/Ota5Unity.lean`.
4. **Windows.** The four `window` lines give, for each node, an interval that is proven to
   contain the node's voltage at every point of the box.
5. **Lean check.** Lean builds the theorem file and prints the theorem.
6. **Verdict.** `PROVEN in Lean for every parameter point of the ranges`, followed by what
   was audited and what is trusted.

The line `silk cross-check: passed` comes from an optional second netlist reader that is not
published. Without it the line says `skipped`, and the theorem file is the same.

## 4. Read the result

The theorem `dc` says, in one sentence:

> At every point of the ranges, the circuit has a DC operating point whose node voltages lie
> in the proven windows and at which every transistor meets the saturation margin and the
> overdrive; and no other DC solution lies within the stated small radius of it.

Three things to notice in the output:

- **The windows are results.** You did not supply them. For example, the output `OUT` is
  proven to lie in [0.7874, 1.0172] V whenever the input is anywhere in [0.80, 1.00] V and
  everything else is anywhere in its range.
- **The model is named.** `model: level1t (the reference level-1 model), hand-entered
  ranges`. The theorem is about that transistor model. It is not a statement about silicon.
- **The trust line is explicit.** The proof rests on the Lean kernel and on Lean's compiler,
  interpreter and runtime, which evaluate the certificate check. [trust.md](trust.md)
  explains this and how a kernel-only proof removes the second part.

`./analog check <file>` re-checks a theorem file at any time.

## Make it fail

Now ask for more than the circuit can give. Copy the ranges file and change one line of the
copy, the margin, from 20 mV to 100 mV:

```sh
cp specs/net/ota5_unity.toml /tmp/ota5_unity_m100.toml
sed -i 's/^margin = 0.02 /margin = 0.10 /' /tmp/ota5_unity_m100.toml
grep '^margin' /tmp/ota5_unity_m100.toml
```

The last command must print a line starting with `margin = 0.10`. Then run the proof on the
copy: type the first line of the block below with `/tmp` in place of `<dir>`. The stored run
used one worker and a one-second search limit:

```
$ ./analog prove specs/net/ota5_unity.sp <dir>/ota5_unity_m100.toml --jobs 1 --time-cap 1
== search and certificate (untrusted search; each sub-box judged by the gate named below)
prove: silk cross-check: passed (second reader agrees)
search specs/net/ota5_unity.sp <dir>/ota5_unity_m100.toml T=[-40.00, 125.00] C rule=tight theta_column=True aux=True quad=True target margin +1.0 mV jobs=1
search: 1 tasks after 0 boxes in the main process
search done: leaves 17, boxes tried 55, open 22, covered 0.7844 %, wall 1.0 s, cpu 0.3 s (of which Lean gate (wall) 0.7 s)
  total ops 0, ops/leaf 0
  splits: region 3 (of which ambiguous on the centre forms 0), contraction 2, self-map 0, spec 33, no-solve 0; float-accepted leaves rejected by the gate (lean): 0
  certificate written to /tmp/tmpavik0_kj/cert.json
prove: search did not cover the ranges (uncovered boxes remain) within 1 s; no Lean written
prove: covered 0.78 % with 17 leaves; splits by the check that failed: spec (windows, margin, overdrive) 33, region guard 3, contraction 2
prove: --time-cap raises the limit
prove: VIOLATED at p = {n.mucox=270, n.vt0=0.45, n.eta=0.221773, p.mucox=67.1669, p.vt0=0.528608, p.eta=0.225132, T=233.15, vdd=1.76222, vcm=0.8, iref=19.7458}: M5 vds - vdsat = 0.0931043 V vs >= 0.1 V (float model; ngspice at that point: 0.0931043 V)

NOT PROVEN (exit 3): no theorem file was written. The report above says why.
(Exit 3: a parameter point violating the spec was found on the float model.)
```

How to read it:

- `search did not cover the ranges` and `covered 0.78 %`: within one second the search
  proved the requirement on a small part of the box only. On its own that would be
  inconclusive.
- `splits by the check that failed: spec (windows, margin, overdrive) 33`: most sub-boxes
  failed on the requirement itself. That is a hint that the requirement is too strict.
- `prove: VIOLATED at p = {…}`: when the search stops, a falsifier looks for a point where
  the requirement is false. It found one, and prints every parameter value of it.
- `M5 vds - vdsat = 0.0931043 V vs >= 0.1 V`: at that point the tail transistor `M5` has
  93 mV of headroom, and 100 mV was asked. The value comes from the float model, and ngspice
  gives the same value at that point.
- `NOT PROVEN (exit 3)`: no theorem file was written.

So the tool did not only fail: it named the transistor and the value. Either relax the
margin, or give `M5` more headroom.

Exit status 3 means a violating point was found. Exit status 1 means the search did not
finish and no violating point was found; `--time-cap S` then gives the search more time.

The search figures in this transcript (leaves, boxes, coverage) depend on the machine's
speed under the one-second limit. The violation does not. Both transcripts on this page are
copies of real runs; only the paths are shortened.

## Next steps

- Your own circuit: [usage.md](usage.md#run-it-on-your-own-netlist).
- Ask for more than an operating point (gain, bandwidth, stability, mismatch):
  [usage.md](usage.md#what-you-can-ask-for).
- What the shipped theorems say: [theorems.md](theorems.md).
- What a proof rests on: [trust.md](trust.md).
