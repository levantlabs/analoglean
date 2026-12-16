import AnalogLean.Net.Dev.StatesV3Sound
import AnalogLean.Net.Dev.Level1T

/-!
# Union tags on the reference model (spec §14.15.3)

`NetSound.unionOK_level1t : UnionOK level1tContract`. Where `vds > 0` the symmetric channel
`chanCur` takes its unswapped branch, and `Level1T.device`'s `id` is defined by cases on
`d = vgs − vt`: `d ≤ 0` cutoff, `vds < d` triode, otherwise sat. That case split is
`actualTag`, so the current is the region current of the actual region, pointwise.
-/

namespace NetSound

open NetCheck Net

/-- **The reference model meets the union-tag fact.** -/
theorem unionOK_level1t : UnionOK level1tContract := by
  intro P pol T vd vg vs vb hv
  have hv' : 0 < sgn pol * vd - sgn pol * vs := by
    simpa [level1tContract, orientedBias, Env.Bias.vds] using hv
  show sgn pol * chanCur P T (sgn pol * vd) (sgn pol * vg) (sgn pol * vs) (sgn pol * vb) =
    sgn pol * regionId P T (orientedBias pol vd vg vs vb)
      (actualTag ((orientedBias pol vd vg vs vb).vgs -
        Level1T.vt P T (orientedBias pol vd vg vs vb).vsb, (orientedBias pol vd vg vs vb).vds))
  congr 1
  simp only [chanCur]
  rw [ite_eq_left (by linarith)]
  set b := orientedBias pol vd vg vs vb with hb
  change (Level1T.device P T).id b = _
  unfold actualTag
  by_cases h1 : b.vgs - Level1T.vt P T b.vsb ≤ 0
  · simp only [Level1T.device, h1, ↓reduceIte, regionId]
  · by_cases h2 : b.vds < b.vgs - Level1T.vt P T b.vsb
    · simp only [Level1T.device, h1, h2, ↓reduceIte, regionId]
    · simp only [Level1T.device, h1, h2, ↓reduceIte, regionId]

end NetSound
