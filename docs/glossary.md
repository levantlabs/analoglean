# Glossary

Plain definitions of the terms the README and the reference pages use. Terms are grouped by
topic; within a group they build on one another.

Contents:

- [Inputs](#inputs)
- [What a theorem says](#what-a-theorem-says)
- [Device models](#device-models)
- [How a proof is made](#how-a-proof-is-made)
- [What a proof rests on](#what-a-proof-rests-on)
- [The envelope result](#the-envelope-result)

## Inputs

**Netlist (deck).** A SPICE file (`.sp`) that lists the transistors, resistors and sources of
a circuit and how they connect. "Deck" is the SPICE word for such a file.

**Ranges file.** A TOML file that goes with a netlist. It gives the range of every quantity
that may vary (temperature, process values, source values) and the specification to prove.

**Parameter point.** One choice of a value for every ranged quantity: one temperature, one
supply voltage, one value of each process parameter, and so on.

**Parameter box (the ranges).** The set of all parameter points allowed by the ranges file.
A theorem "over the ranges" holds at every point of this box, not at sampled points.

**Full ranges, point ranges.** "Full" ranges are the wide ranges of a circuit's base ranges
file, for example −40 to 125 °C. A "point" theorem uses ranges narrowed to a small
neighbourhood of one parameter point, and says nothing about the rest.

**Spec.** What the theorem must show at every parameter point: node voltages inside stated
windows, transistors in saturation with a margin, and optionally a gain, a frequency bound
or another property.

## What a theorem says

**DC solution.** Node voltages at which the circuit's DC equations hold: the currents into
every node sum to zero (Kirchhoff's current law), with each device's current given by the
device model.

**Operating point.** The DC solution the circuit is meant to work at.

**Node window.** A proven voltage interval for one node. The theorem says the operating
point lies inside the window of every node, at every parameter point.

**Isolation radius.** A small voltage per node, stated in the theorem. No second DC solution
lies within that distance of the proven one. Solutions farther away are not excluded.

**Saturation margin, overdrive.** The margin is how far a transistor's drain-source voltage
exceeds its saturation voltage (`vds − vdsat`). The overdrive is `vgs − vt`. The spec
requires a minimum of each.

**Triode by design.** A transistor the ranges file exempts from the saturation requirement
because the circuit runs it in the triode region on purpose.

**Loop gain (return ratio).** The gain around a feedback loop, measured by breaking the loop
at the gate of one named transistor. See "Which loop gain is proven" in
[theorems.md](theorems.md).

**Unity-gain frequency.** The frequency up to which the magnitude of the loop gain is at
least 1.

**Phase margin.** How far the phase of the loop gain is from −180° wherever its magnitude is
at least 1.

**Natural frequency.** A pole of the circuit linearised at its operating point. A stability
theorem bounds the real part of every natural frequency below a negative number.

**DC state, states theorem.** A DC state is a DC solution. A states theorem counts them: it
says that the circuit has exactly K DC solutions with every node voltage inside a stated
search box, each in its own window. It does not say which solutions are stable.

**Search box.** The box of node voltages inside which a states theorem counts DC solutions.
Nothing is claimed about node voltages outside it.

**Dead state.** A DC solution in which the circuit carries no current, for example a
self-biased reference that has not started.

**Confinement.** A weaker statement than a states theorem: every DC solution inside the
search box has one node voltage in a stated interval. It does not say how many solutions
there are, or that one exists.

## Device models

**Device model.** The equations that give a transistor's current from its terminal voltages.
Every theorem is about one stated device model.

**Square-law model (`level1t`).** The project's reference transistor model: the textbook
square law with channel-length modulation, a linear body effect and temperature dependence.
Its parameter ranges are entered by hand. It is not a foundry model.

**Demonstration models (`level1lin`, `level1bd`).** Two variants of the square-law model.
They exist to show that the device model can be swapped; they do not describe a process.

**BSIM4, Sky130.** BSIM4 is the industry transistor model that circuit simulators use.
Sky130 is an open 130 nm process whose design kit provides BSIM4 parameters.

**Fitted devices, device family.** A fitted theorem does not use one device law. It holds
for every device law (the "family") whose current and derivatives stay within stated bands
of a polynomial, on a small window of bias voltages around each transistor's operating bias.

**Fit band, fit window.** The band is the allowed distance between a device law and the
fitted polynomial. The window is the range of bias voltages on which the band applies.

**Band hypothesis.** The assumption, written in a fitted theorem, that the device law lies
within the fit bands. Lean does not prove that BSIM4 satisfies it. The evidence is a finite
number of ngspice samples.

**PVT.** Process, voltage (supply) and temperature: the three sources of variation a circuit
must tolerate.

**Corner.** One fixed combination of extreme process, voltage and temperature values. Corner
simulation checks a circuit at a list of corners.

**PVT box.** A continuous box of process, supply and temperature values. A PVT-box theorem
holds at every point of the box, including every point between its corners.

**Process coordinate.** One axis of the process part of a PVT box. In the shipped PVT-box
theorems each of ten coordinates runs from −1 to 1, which stands for ±3σ of one process
variable of the Sky130 Monte Carlo model.

**Mismatch box.** Ranges for per-device threshold and gain-factor offsets, here ±3σ per
device from Pelgrom's rule. A theorem over it is a worst case, not a yield figure.

**Sizing box.** Ranges for transistor widths. A theorem over it holds for every sizing in
the box.

## How a proof is made

**Search.** The Python program that looks for a certificate. It is not trusted: nothing it
does can make a false theorem pass.

**Sub-box, leaf.** The search splits the parameter box into smaller boxes. A sub-box on
which the check succeeds without further splitting is a leaf.

**Cover.** The set of leaves, arranged as a tree of splits. The checker verifies that the
leaves together cover the whole parameter box.

**Certificate.** The data the search hands to the checker: the cover and, for each leaf, an
approximate operating point and the numbers that let the checker confirm a true operating
point nearby that meets the spec on the whole leaf.

**Checker.** The program that validates a certificate (`NetCheck`). It is written in Lean,
uses only integer arithmetic, and does not depend on Mathlib.

**Soundness theorem.** A theorem, proven in Lean, that says: if the checker accepts a
certificate, then the spec holds at every parameter point of the ranges.

**Theorem file (module).** A generated Lean file under `AnalogLeanCerts/` or `user_proofs/`.
It contains the netlist, the ranges, the spec, the certificate and the theorem.

**Shard.** A part of a certificate that is too large for one Lean file. A sharded theorem
file checks each shard separately and joins the results.

**Float model.** A floating-point implementation of the same device equations, used by the
search and by the cross-checks. Results from it are measurements, not proofs.

**Cross-check.** A comparison of a theorem with the float model at sampled points
("sampling") or with the ngspice simulator at chosen points. A cross-check can find a
mistake; it proves nothing.

## What a proof rests on

**Lean kernel.** The small program inside Lean that checks every proof step. A proof checked
by the kernel alone depends on the least amount of software.

**`native_decide`.** A Lean tactic that proves a statement by running a program, here the
checker on a certificate, as compiled or interpreted code. The kernel accepts the result
without re-doing the computation. Lean's compiler, interpreter and runtime are therefore
trusted in addition to the kernel.

**Axiom.** A statement Lean accepts without proof. `#print axioms` lists the axioms a
theorem depends on. The three standard ones are `propext`, `Classical.choice` and
`Quot.sound`; each use of `native_decide` adds one more.

**Kernel-only proof (kernel sign-off).** A second proof of the same theorem in which the
kernel itself evaluates the checker, with no `native_decide`. It is slow, so it has been
done for some theorem files only.

**Stamp.** The record of one kernel-only proof: the file, its hash, the date and the
resources used. Stamps are stored in `docs/kernel-signoffs.tsv`.

**Audit.** A check run on a theorem file after Lean has built it: the file has the shape the
generator writes, its statement matches the fixed template for its kind, and its axioms are
exactly the expected ones.

**Trust anchor.** A definition that appears in a theorem statement, such as the meaning of
"DC solution". A proof cannot vouch for such definitions: a reader has to check that they
say what is meant.

**Front end.** The code that reads a netlist and a ranges file and writes them out as Lean
values. It is trusted: the theorem is about those values.

**silk.** An optional second netlist reader used during development to cross-check the
front end. It is not published; the tool runs without it.

## The envelope result

**Envelope.** A box of numbers that bounds a transistor's behaviour (current, saturation
voltage, small-signal parameters). In [envelopes.md](envelopes.md) the circuit proof uses
only the envelope, and each device model proves separately that it stays inside it.
