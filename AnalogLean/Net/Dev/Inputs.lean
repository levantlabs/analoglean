import AnalogLean.Net.Dev.Region
import AnalogLean.Net.Sound.Device
import NetCheck.Dev.DC

/-!
# Device inputs from pass inputs

`devInOK_of_inputsOK`: where the pass inputs enclose the parameters, θ, the node voltages and
`T − T0` (`InputsOK`), the device inputs `devIn C ar N I M` of a well-formed MOS enclose the
model's data (`DevInOK`): its terminal voltages, its polarity's process slots, θ, `T − T0`, `T`,
its tech constants, and positive geometry. The process slots sit at `polBase pol + j`, which
is the fixed layout (three slots per polarity, `[µCox, vt0, η]`).
-/

namespace NetSound

open NetCheck Net NetCheck.Dev

variable {n r nx : ℕ} {Md : DevModel} {Cd : DevCheck}

theorem pvec_procSlots (p : Params nx) (pol : Pol) {j : ℕ} (hj : j < 3) :
    pvec p (polBase pol + j) = procSlots p pol j := by
  interval_cases j
  · exact pvec_mu p pol
  · exact pvec_vt0 p pol
  · exact pvec_eta p pol

theorem devInOK_of_inputsOK (Kt : Contract Md Cd) {α : Type} {ar : Ar α}
    {σ : ℕ → ℝ} {Lb : ℕ} {G : α → ℝ → Prop} (hok : ArOK ar σ Lb G) {I : Inputs α}
    {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ} (hI : InputsOK ar G I N p v)
    {M : Mos n r} (hM : mosOk M = true) :
    DevInOK Md ar G (devIn Cd ar N I M) (procSlots p M.pol) (techVals Md.nq N p M.pol)
      ((N.T0 : ℚ) : ℝ) p.T (volt N p v M.d) (volt N p v M.g) (volt N p v M.s)
      (volt N p v M.b) := by
  have hx := nodeForm_ok hok hI
  obtain ⟨hl, hw, -⟩ := mosOk_spec hM
  refine ⟨hx M.d, hx M.g, hx M.s, hx M.b, ?_, hI.TH, hI.Tm, ?_, ?_, Rat.num_pos.mp hl,
    Rat.num_pos.mp hw⟩
  · intro j hj
    have key : ∀ m base : ℕ, j < m →
        ((List.range m).map fun j => I.P.getD (base + j) ar.zero).getD j ar.zero =
          I.P.getD (base + j) ar.zero := by
      intro m base h; simp [List.getD_eq_getElem?_getD, h]
    simp only [devIn]
    rw [key _ _ (by omega)]
    have h0 := G_congr (hI.P (polBase M.pol + j)) (pvec_procSlots p M.pol hj)
    cases hp : M.pol <;> simp only [hp] at h0 ⊢ <;> simpa [polBase] using h0
  · exact G_congr (hI.P tIdx) (pvec_T p)
  · have hsv : ∀ sv : SrcVal nx, TechValOK G (techVal ar I.P sv) (srcVal p sv) := by
      intro sv
      cases sv with
      | const c => simp [techVal, TechValOK, srcVal]
      | ext k =>
        simp only [techVal, TechValOK, srcVal]
        exact G_congr (hI.P _) (pvec_ext p k)
    simp only [devIn, techVals, Kt.nq_eq, List.cons_append]
    refine List.Forall₂.cons rfl (List.Forall₂.cons (hsv _) ?_)
    simp only [List.nil_append, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun x _ => hsv x

end NetSound
