import Mathlib

/-!
# Device envelopes (model-independent core)

A `Device` is a drain current and a saturation voltage as functions of the bias
`(vgs, vds, vsb)`.  An `Envelope` is a box of numbers; `Device.Sat` says that inside the
region it describes, the device is differentiable and its small-signal parameters obey
the envelope's ratios.  Nothing here mentions a specific transistor model.
-/

namespace Env

abbrev Bias := ℝ × ℝ × ℝ

def Bias.vgs (b : Bias) : ℝ := b.1
def Bias.vds (b : Bias) : ℝ := b.2.1
def Bias.vsb (b : Bias) : ℝ := b.2.2

structure Device where
  id : Bias → ℝ
  vdsat : Bias → ℝ

noncomputable def Device.gm (d : Device) (b : Bias) : ℝ := fderiv ℝ d.id b (1, 0, 0)
noncomputable def Device.gds (d : Device) (b : Bias) : ℝ := fderiv ℝ d.id b (0, 1, 0)
noncomputable def Device.gmb (d : Device) (b : Bias) : ℝ := -(fderiv ℝ d.id b (0, 0, 1))

structure Envelope where
  iLo : ℝ
  iHi : ℝ
  vdsHi : ℝ
  vsbLo : ℝ
  vsbHi : ℝ
  margin : ℝ
  vtLo : ℝ
  vtHi : ℝ
  vtSlopeLo : ℝ
  vtSlopeHi : ℝ
  kLo : ℝ
  kHi : ℝ
  a : ℝ
  b : ℝ
  rLo : ℝ
  rHi : ℝ
  eLo : ℝ
  eHi : ℝ

structure Envelope.Stat (E : Envelope) (b : Bias) (I d : ℝ) : Prop where
  d_pos : 0 < d
  vt_lo : E.vtLo + E.vtSlopeLo * b.vsb ≤ b.vgs - d
  vt_hi : b.vgs - d ≤ E.vtHi + E.vtSlopeHi * b.vsb
  cur_lo : E.kLo * (d * d) ≤ 2 * I
  cur_hi : 2 * I ≤ E.kHi * (d * d)

structure Envelope.InRegion (E : Envelope) (b : Bias) (I d : ℝ) : Prop where
  stat : E.Stat b I d
  head : d + E.margin < b.vds
  vds_hi : b.vds < E.vdsHi
  vsb_lo : E.vsbLo ≤ b.vsb
  vsb_hi : b.vsb ≤ E.vsbHi
  i_lo : E.iLo < I
  i_hi : I < E.iHi

structure Envelope.SS (E : Envelope) (I gm gds gmb : ℝ) : Prop where
  gm_nonneg : 0 ≤ gm
  gm_lo : E.a * I ≤ gm * gm
  gm_hi : gm * gm ≤ E.b * I
  gds_lo : E.rLo * I ≤ gds
  gds_hi : gds ≤ E.rHi * I
  gmb_lo : E.eLo * gm ≤ gmb
  gmb_hi : gmb ≤ E.eHi * gm

def Device.Sat (dev : Device) (E : Envelope) : Prop :=
  ∀ b : Bias, E.InRegion b (dev.id b) (dev.vdsat b) →
    DifferentiableAt ℝ dev.id b ∧ E.SS (dev.id b) (dev.gm b) (dev.gds b) (dev.gmb b)

theorem Device.sat_of_hasFDerivAt (dev : Device) (E : Envelope)
    (h : ∀ b : Bias, E.InRegion b (dev.id b) (dev.vdsat b) →
      ∃ f' : Bias →L[ℝ] ℝ, HasFDerivAt dev.id f' b ∧
        E.SS (dev.id b) (f' (1, 0, 0)) (f' (0, 1, 0)) (-(f' (0, 0, 1)))) :
    dev.Sat E := by
  intro b hb
  obtain ⟨f', hf, hss⟩ := h b hb
  refine ⟨hf.differentiableAt, ?_⟩
  simpa [Device.gm, Device.gds, Device.gmb, hf.fderiv] using hss

end Env
