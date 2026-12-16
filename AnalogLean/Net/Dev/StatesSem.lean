import AnalogLean.Net.Dev.Semantics
import AnalogLean.Net.States

/-!
# All DC states over a device model (trusted definition, generic)

`Net.AllStatesM Md N R B W`: `Net.AllStates` with each MOS's current the model's (`IsDCSolutionM
Md`, the KCL semantics of the DC theorem over a model). Everything else (the windows `W`, the
search box `B`, the non-vacuity clauses, "exactly one DC solution per window, none elsewhere in
`B`") is word for word `AllStates`; read `AllStates`' docstring for what is and is not claimed.
At the reference model the two are the same proposition (`allStatesM_level1t`, `Iff.rfl`).

The count is for the model as defined (`Md.cur`).
-/

namespace Net

open NetCheck

variable {n r nx : ℕ}

/-- **The circuit has exactly the DC states listed in `W`, over the whole range `R`, under device
model `Md`.** `AllStates` (same data, same claims, same exclusions) with `IsDCSolutionM Md` in
place of `IsDCSolution`. -/
def AllStatesM (Md : DevModel) (N : Netlist n r nx) (R : Ranges nx) (B : Fin n → Interval)
    (W : List (Fin n → Interval)) : Prop :=
  W.Pairwise BoxApart ∧ (∀ w ∈ W, BoxSub w B) ∧ (∃ p : Params nx, p.In R) ∧
    (∀ i, (B i).lo ≤ (B i).hi) ∧
    ∀ p : Params nx, p.In R →
      (∀ v, InBox B v → IsDCSolutionM Md N p v → ∃ w ∈ W, InBox w v) ∧
      (∀ w ∈ W, ∃! v, InBox w v ∧ IsDCSolutionM Md N p v)

theorem allStatesM_level1t (N : Netlist n r nx) (R : Ranges nx) (B : Fin n → Interval)
    (W : List (Fin n → Interval)) : AllStatesM level1tModel N R B W ↔ AllStates N R B W :=
  Iff.rfl

/-- "Exactly these states" under a device model (`AllStates.ncard` for `AllStatesM`): under `AllStatesM`, at every parameter point in the ranges, the DC
solutions inside the search box are finitely many, exactly `W.length` points. -/
theorem AllStatesM.ncard {Md : DevModel} {N : Netlist n r nx} {R : Ranges nx} {B : Fin n → Interval}
    {W : List (Fin n → Interval)} (h : AllStatesM Md N R B W) {p : Params nx} (hp : p.In R) :
    {v | InBox B v ∧ IsDCSolutionM Md N p v}.Finite ∧
      {v | InBox B v ∧ IsDCSolutionM Md N p v}.ncard = W.length := by
  obtain ⟨hdisj, hsub, -, -, hall⟩ := h
  obtain ⟨hcov, huniq⟩ := hall p hp
  have hex : ∀ k : Fin W.length, ∃ v, InBox W[k] v ∧ IsDCSolutionM Md N p v := fun k =>
    (huniq _ (List.getElem_mem k.isLt)).exists
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro a b hab
    have hb := (hf b).1
    rw [← hab] at hb
    exact Fin.ext (eq_of_inBox_getElem hdisj a.isLt b.isLt (hf a).1 hb)
  have hset : {v | InBox B v ∧ IsDCSolutionM Md N p v} = Set.range f := by
    ext v
    constructor
    · rintro ⟨hvB, hvs⟩
      obtain ⟨w, hw, hvw⟩ := hcov v hvB hvs
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hw
      refine ⟨⟨k, hk⟩, ?_⟩
      exact (huniq _ hw).unique (hf ⟨k, hk⟩) ⟨hvw, hvs⟩
    · rintro ⟨k, rfl⟩
      exact ⟨InBox.mono (hsub _ (List.getElem_mem k.isLt)) (hf k).1, (hf k).2⟩
  rw [hset]
  refine ⟨Set.finite_range f, ?_⟩
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

end Net
