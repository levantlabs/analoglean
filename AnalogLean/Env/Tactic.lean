import Mathlib

/-!
# `env_side`: numeric side conditions

`env_side` proves goals that are conjunctions or structures (any depth) of polynomial
inequalities whose atoms are fields of records of numerals, such as `FCEnv.RegionSide` and
`FCEnv.GainSide` over concrete envelopes.  The goal may sit under binders, e.g.
`∀ T, Tlo ≤ T ∧ T ≤ Thi → …`, and some fields may depend on such a `T` (for instance
`c0 + c1 * T`); the conditions must then be linear in `T` (or close with `nlinarith`), and a
hypothesis `Tlo ≤ T ∧ T ≤ Thi` must be in context or among the binders.

Steps: introduce binders; split every conjunction among the hypotheses; unfold the registered
records once in the whole goal and the hypotheses (this keeps large records, such as one
configuration record holding every number, from being unfolded again in each field); split the
goal into its fields (only goals whose head is a structure, so inequalities are never split),
introducing the binders of fields that are themselves `∀ T, … → …` statements; then for each
field unfold the registered records and close by `norm_num`, falling back to `linarith` and
then `nlinarith`.

## Registering records

The records the goal mentions (`def E1 : Envelope := …`, record-building functions such as
`def nEnv (…) : Envelope := …`) must be unfolded before arithmetic.  Tag them with the simp
attribute `env_side_simps` in the file that defines them:

```
attribute [env_side_simps] nEnv E1 E3 R B G
```

`env_side` uses the whole attribute set; field projections of structure literals reduce
automatically.
-/

register_simp_attr env_side_simps

namespace EnvSide

open Lean Meta Elab Tactic

/-- Split the main goal by `constructor` when its head (up to reducible unfolding) is a
structure, such as `And` or a structure of side conditions; fail otherwise, so that atomic
inequalities are left alone. -/
elab "env_side_split" : tactic => do
  let g ← getMainGoal
  let t ← whnfR (← g.getType)
  let some n := t.getAppFn.constName? | throwError "env_side_split: goal head is not a constant"
  unless isStructure (← getEnv) n do
    throwError "env_side_split: {n} is not a structure"
  evalTactic (← `(tactic| constructor))

/-- Introduce the binders of the main goal when it is (up to reducible unfolding) a `∀` or an
implication, such as a field `∀ T, Tlo ≤ T ∧ T ≤ Thi → …` exposed by splitting, and split the
conjunctions among the hypotheses; fail otherwise. -/
elab "env_side_intro" : tactic => do
  let g ← getMainGoal
  let t ← whnfR (← g.getType)
  unless t.isForall do throwError "env_side_intro: goal is not a binder"
  evalTactic (← `(tactic| (intros; try casesm* _ ∧ _)))

end EnvSide

/-- Proves a conjunction / structure of polynomial inequalities over registered numeric records
(see the module docstring for how to register records). -/
macro "env_side" : tactic => `(tactic| (
  intros
  try casesm* _ ∧ _
  try simp only [env_side_simps] at *
  repeat' first | env_side_split | env_side_intro
  all_goals
    first
    | (norm_num [env_side_simps]; done)
    | ((try norm_num [env_side_simps] at *); linarith)
    | ((try simp only [env_side_simps] at *); nlinarith)))
