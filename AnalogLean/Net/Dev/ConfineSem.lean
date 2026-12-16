import AnalogLean.Net.Dev.Semantics
import AnalogLean.Net.States

/-!
# Confinement of the DC solutions to a region (trusted definition)

`Net.Confined N R B Rg`: over the whole parameter range `R`, every DC solution whose node voltages
lie in the search box `B` lies in the region `Rg`, a box inside `B` that is narrower than `B` at
some node. `Net.ConfinedM Md` is the same statement with each MOS's current given by the device
model `Md`; at the reference model the two are the same proposition (`confinedM_level1t`,
`Iff.rfl`).

Read the docstring of `Confined`; it is what a designer audits.
-/

namespace Net

open NetCheck

variable {n r nx : ℕ}

/-- **Every DC solution in the search box lies in the region, over the whole range `R`.**

Data:
* `R`: the parameter ranges (process values per polarity, temperature, ranged sources), exactly as
  in the operating-point theorem `dc`.
* `B`: the **search box**, one closed voltage interval per free node (V, rational ends). Nothing
  is claimed about node voltages outside `B`, so the result excludes a dead state only if `B`
  covers every voltage a dead state could take, for every parameter point in `R` (ranged rails
  included: `B` is fixed while the rail values vary over `R`). Typically every node from the
  lowest rail minus δ to the highest rail plus δ.
* `Rg`: the **region**, one closed voltage interval per free node, inside `B` and narrower than
  `B` at some node (for example the output node's operating range, with every other node's
  interval equal to its interval in `B`).

Claimed:
1. the ranges `R` contain a parameter point; every interval of `B` and of `Rg` has `lo ≤ hi`;
   `Rg` lies inside `B` node by node and differs from `B` at some node;
2. for every parameter point `p` in `R`, every DC solution (`IsDCSolution`, the same KCL semantics
   as the operating-point theorem) whose node voltages lie in `B` has its node voltages in `Rg`.
   Equivalently: no DC solution lies in `B` outside `Rg`.

Not claimed:
* that the circuit starts up. That also needs (1) a separate theorem that `Rg` contains a DC
  solution; (2) dynamics: nothing is claimed about the trajectory from power-on, a supply ramp,
  or the stability of the state in `Rg` (the rails are ideal sources held at a value in `R`, not
  ramping); (3) in silicon, a low-current state carried by subthreshold or leakage current,
  which this model cannot have (a MOS in cutoff carries exactly zero current), is not excluded;
* that `Rg` contains a DC solution, or how many it contains: it may contain more than one,
  including a metastable one;
* nothing about solutions outside `B`;
* everything `IsDCSolution` does not model (its docstring), e.g. subthreshold current, leakage,
  mismatch. -/
def Confined (N : Netlist n r nx) (R : Ranges nx) (B Rg : Fin n → Interval) : Prop :=
  (∃ p : Params nx, p.In R) ∧ (∀ i, (B i).lo ≤ (B i).hi) ∧ (∀ i, (Rg i).lo ≤ (Rg i).hi) ∧
    BoxSub Rg B ∧ (∃ i, Rg i ≠ B i) ∧
    ∀ p : Params nx, p.In R → ∀ v, InBox B v → IsDCSolution N p v → InBox Rg v

/-- **`Confined` under device model `Md`**: the same data and claims, with `IsDCSolutionM Md` in
place of `IsDCSolution`. -/
def ConfinedM (Md : DevModel) (N : Netlist n r nx) (R : Ranges nx) (B Rg : Fin n → Interval) :
    Prop :=
  (∃ p : Params nx, p.In R) ∧ (∀ i, (B i).lo ≤ (B i).hi) ∧ (∀ i, (Rg i).lo ≤ (Rg i).hi) ∧
    BoxSub Rg B ∧ (∃ i, Rg i ≠ B i) ∧
    ∀ p : Params nx, p.In R → ∀ v, InBox B v → IsDCSolutionM Md N p v → InBox Rg v

theorem confinedM_level1t (N : Netlist n r nx) (R : Ranges nx) (B Rg : Fin n → Interval) :
    ConfinedM level1tModel N R B Rg ↔ Confined N R B Rg :=
  Iff.rfl

/-- **Sliced confinement: each slice of the ranges with its own region.**

`S` is a list of slices `(R_k, Rg_k)`: parameter ranges `R_k` and a region `Rg_k` (as in
`Confined`).

Claimed:
1. the ranges `R` contain a parameter point;
2. the slices cover `R`: every parameter point in `R` lies in some `R_k`;
3. for every slice, `Confined N R_k B Rg_k`: for every parameter point `p` in `R_k`, every DC
   solution whose node voltages lie in the search box `B` has its node voltages in `Rg_k` (with
   `Confined`'s guards on `R_k`, `B` and `Rg_k`; read its docstring, including what it does not
   claim).

So at a parameter point `p` in `R`, the DC solutions in `B` lie in the region of every slice that
contains `p`. A slice may reach outside `R`; the claim then holds there too.

Not claimed:
* that the union, or the hull, of the regions is "the operating range": at a given `p` only the
  regions of the slices containing `p` apply;
* that a slice's region contains a DC solution: a narrow `Rg_k` does not show that the operating
  point tracks the slice (that needs an existence theorem per slice);
* that the slices are disjoint or inside `R`: at a parameter point shared by two slices the DC
  solutions in `B` lie in both regions (so where two slices' ranges touch and their regions do
  not overlap, the claim is that there is no DC solution in `B` there);
* everything `Confined` does not claim (its docstring). -/
def ConfinedSliced (N : Netlist n r nx) (R : Ranges nx) (B : Fin n → Interval)
    (S : List (Ranges nx × (Fin n → Interval))) : Prop :=
  (∃ p : Params nx, p.In R) ∧ (∀ p : Params nx, p.In R → ∃ s ∈ S, p.In s.1) ∧
    ∀ s ∈ S, Confined N s.1 B s.2

/-- **`ConfinedSliced` under device model `Md`**: the same data and claims, with `ConfinedM Md`
in place of `Confined`. -/
def ConfinedSlicedM (Md : DevModel) (N : Netlist n r nx) (R : Ranges nx) (B : Fin n → Interval)
    (S : List (Ranges nx × (Fin n → Interval))) : Prop :=
  (∃ p : Params nx, p.In R) ∧ (∀ p : Params nx, p.In R → ∃ s ∈ S, p.In s.1) ∧
    ∀ s ∈ S, ConfinedM Md N s.1 B s.2

theorem confinedSlicedM_level1t (N : Netlist n r nx) (R : Ranges nx) (B : Fin n → Interval)
    (S : List (Ranges nx × (Fin n → Interval))) :
    ConfinedSlicedM level1tModel N R B S ↔ ConfinedSliced N R B S :=
  Iff.rfl

end Net
