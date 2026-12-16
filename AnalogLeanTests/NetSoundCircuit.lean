import AnalogLean.Net.Sound.Jacobian

/-!
Tests of the circuit-form soundness lemmas (`AnalogLean/Net/Sound/Theta.lean`, …) on the
two-element netlist of `AnalogLeanTests/NetSemantics.lean` (diode-connected NMOS `M1` from the
free node `X` to ground, resistor `R1` from the rail `vdd` to `X`) and a hand-made leaf.
-/

namespace NetSoundCircuitTest

open NetCheck Net NetSound

/-- The netlist of `NetSemantics.lean`. -/
def tnet : Netlist 1 1 1 where
  nodeNames := ["X"]
  rails := [⟨"vdd", "V1", .ext 0⟩]
  techN := ⟨.const (8 / 100), 1 / 1000⟩
  techP := ⟨.const (1 / 10), 1 / 1000⟩
  T0 := 30015 / 100
  elems :=
    [ .mos "M1" .level1t .n (.free 0) (.free 0) .gnd .gnd 10 1,
      .res "R1" (.rail 0) (.free 0) 10 ]

/-- `10^12`. -/
def u : Int := 1000000000000

/-- A leaf box: µCox_n ∈ [100, 120], vt0_n ∈ [0.4, 0.5], η_n ∈ [0, 0.1], the PMOS values
fixed, `T ∈ [300, 310]` K, `vdd ∈ [1.8, 1.8]` V. -/
def tbox : NetCheck.Box :=
  [(100 * u, 120 * u), (4 * u / 10, 5 * u / 10), (0, u / 10), (40 * u, 40 * u),
   (4 * u / 10, 4 * u / 10), (0, 0), (300 * u, 310 * u), (18 * u / 10, 18 * u / 10)]

/-- A leaf: centre 0.9 V with sensitivity `0.01` to µCox_n and `0.2` to θ, tube 10 mV. -/
def tleaf : LeafData where
  c0 := [9 * u / 10]
  S := [[u / 100, 0, 0, 0, 0, 0, 0, 0, 2 * u / 10]]
  C := [[u]]
  w := [u / 100]
  regions := [.sat]

/-- The structure facts hold (kernel evaluation, including the θ certificate). -/
theorem tleaf_ok : LeafOK tnet tbox tleaf := by
  unfold LeafOK; decide +kernel

/-- The θ certificate: `theta(300.15, T)` lies in the checker's bounds on `[300, 310]`. -/
example (T : ℝ) (hT : ofFx (300 * u) ≤ T ∧ T ≤ ofFx (310 * u)) :
    ofFx (leafTheta tnet tbox).1 ≤ Temp.theta ((tnet.T0 : ℚ) : ℝ) T ∧
      Temp.theta ((tnet.T0 : ℚ) : ℝ) T ≤ ofFx (leafTheta tnet tbox).2 :=
  leafTheta_sound tleaf_ok.2.2.1 tleaf_ok.t0Ok hT

/-- The checker's θ bounds, evaluated: `[0.9527…, 1.0007…]` at `D = 10^12`. -/
example : leafTheta tnet tbox = (952719338670, 1000750093743) := by decide +kernel

/-- The θ certificate on bare integers: `theta(1, T) ∈ [1/2, 1]` on `[1, 1.5]`. -/
example (T : ℝ) (hT : ofFx u ≤ T ∧ T ≤ ofFx (15 * u / 10)) :
    ofFx (u / 2) ≤ Temp.theta (ofFx u) T ∧ Temp.theta (ofFx u) T ≤ ofFx u :=
  thetaBounds_sound (by decide +kernel) hT

/-- `T0` is exact at `D`. -/
example : ofFx (t0Fx tnet) = ((tnet.T0 : ℚ) : ℝ) := t0Fx_eq tleaf_ok.t0Ok

/-- `const_q(1/3)` encloses `1/3`. -/
example (σ : ℕ → ℝ) : Form.Encl (NetCheck.Form.constQ (1 / 3) 2) σ ((1 / 3 : ℚ) : ℝ) :=
  Form.constQ_encl _ _ σ

/-- The tube-pass node form of `X` encloses `c(p) + y` for every `p` in the box and every `y`
in the tube; the base valuation is a valuation. -/
example (p : Params 1) (hp : InBox tbox p) (y : Fin 1 → ℝ)
    (hy : y ∈ tube (leafCert tnet tbox tleaf).w) :
    Val (tubeVal tnet tbox tleaf p y) ∧
      Form.Encl ((circuitForms tnet tbox tleaf).X.getD 0 (tubeAr (tubeL0 1 1) 0).zero)
        (tubeVal tnet tbox tleaf p y) ((leafCert tnet tbox tleaf).centre ((tnet.T0 : ℚ) : ℝ) p 0 + y 0) :=
  ⟨tubeVal_val tleaf_ok hp hy, ((tubeInputs_ok tleaf_ok hp hy (tubeL0 1 1 + 3 * 1)).X 0).1⟩

/-- The residual-pass `T − T0` form encloses `T − T0`. -/
example (p : Params 1) (hp : InBox tbox p) :
    QForm.Encl (resK 1)
      (mkInputs (resAr (resK 1) (resK 1 + 1)) tnet (resK 1) 8 (leafSyms tnet tbox) tleaf
        (fun _ => [])).Tm (resVal tnet tbox p) (p.T - ((tnet.T0 : ℚ) : ℝ)) :=
  (resInputs_ok tleaf_ok hp _).Tm.1

/-- The centre of the leaf certificate, by the checker's node-form arithmetic: `0.9 V` plus
the sensitivities times the offsets from the box centre. -/
example (p : Params 1) :
    (leafCert tnet tbox tleaf).centre ((tnet.T0 : ℚ) : ℝ) p 0 =
      9 / 10 + 1 / 100 * (p.nmos.mucox - 110) +
        2 / 10 * (Temp.theta (30015 / 100) p.T - ofFx (leafSyms tnet tbox).thm) := by
  have h0 : p.toVec 0 = p.nmos.mucox := rfl
  simp [leafCert, LeafCert.centre, LeafCert.ofData, tleaf, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, ibox, tbox, IBox.mid, ofFx, u, h0, tnet]
  norm_num
  ring

/-! ## Devices -/

/-- `M1` as the checker sees it. -/
def M1 : Mos 1 1 := ⟨"M1", .n, .free 0, .free 0, .gnd, .gnd, 10, 1⟩

theorem M1_mem : M1 ∈ tnet.mosList := by
  rw [show tnet.mosList = [M1] from rfl]; exact List.mem_singleton_self _

/-- The checker's guard lower bounds of `M1` (saturation) on this leaf are positive (kernel
evaluation of the tube pass). -/
theorem M1_guards : ∀ x ∈ guardLos .sat (devDV (tubeAr (tubeL0 1 1) (tubeL0 1 1 + 3)) tnet
    (tubeInputs tnet tbox tleaf (tubeL0 1 1 + 3)) M1), 0 < x := by
  decide +kernel

/-- Hence `M1` is strictly saturated at every point of the tube, for every parameter point of
the box. -/
example (p : Params 1) (hp : InBox tbox p) (y : Fin 1 → ℝ)
    (hy : y ∈ tube (leafCert tnet tbox tleaf).w) :
    regionGuard (mosP tnet p M1) p.T
      (mosBias M1 (volt tnet p ((leafCert tnet tbox tleaf).centre ((tnet.T0 : ℚ) : ℝ) p + y)))
      .sat :=
  (device_encl tleaf_ok hp hy (tubeL0 1 1 + 3) M1_mem .sat).2.2.1 M1_guards

/-- The tube-pass `gm` form of `M1` encloses `∂ id / ∂ vgs` of the saturation polynomial, and
that polynomial has the stated derivative. -/
example (p : Params 1) (hp : InBox tbox p) (y : Fin 1 → ℝ)
    (hy : y ∈ tube (leafCert tnet tbox tleaf).w) :
    let β := mosBias M1 (volt tnet p ((leafCert tnet tbox tleaf).centre ((tnet.T0 : ℚ) : ℝ) p + y))
    let ar := tubeAr (tubeL0 1 1) (tubeL0 1 1 + 3)
    let I := tubeInputs tnet tbox tleaf (tubeL0 1 1 + 3)
    let dv := devDV ar tnet I M1
    Form.Encl (devG ar .sat (kForm ar (I.P.getD 0 ar.zero) I.TH 10) dv.1 dv.2
        (sForm ar dv.2 (lamOf ar tnet I M1)) (lamOf ar tnet I M1)).1 (tubeVal tnet tbox tleaf p y)
      (Level1T.kT (mosP tnet p M1) p.T * (β.vgs - Level1T.vt (mosP tnet p M1) p.T β.vsb) *
        (1 + (mosP tnet p M1).lam * β.vds)) ∧
    HasFDerivAt (fun x => regionId (mosP tnet p M1) p.T x .sat)
      (regionDeriv (mosP tnet p M1) p.T β .sat) β :=
  have h := device_encl tleaf_ok hp hy (tubeL0 1 1 + 3) M1_mem .sat
  ⟨(h.2.2.2.1 (by decide)).1.1, h.2.2.2.2⟩

/-- The derivative of the triode polynomial in the `vds` direction is `regionGds`. -/
example (P : Level1T.Params) (T : ℝ) (b : Env.Bias) :
    regionDeriv P T b .triode (0, 1, 0) = regionGds P T b .triode := by simp

/-- The residual-pass current of `M1` encloses the saturation polynomial at the centre. -/
example (p : Params 1) (hp : InBox tbox p) :
    let ar := resAr (resK 1) (resK 1 + 1)
    let I := resInputs tnet tbox tleaf (resK 1 + 1)
    let dv := devDV ar tnet I M1
    QForm.Encl (resK 1) (devI ar .sat (kForm ar (I.P.getD 0 ar.zero) I.TH 10) dv.1 dv.2
        (sForm ar dv.2 (lamOf ar tnet I M1))) (resVal tnet tbox p)
      (Level1T.satId (mosP tnet p M1) p.T
        (mosBias M1 (volt tnet p ((leafCert tnet tbox tleaf).centre ((tnet.T0 : ℚ) : ℝ) p)))) :=
  (deviceCur_encl tleaf_ok hp (resK 1 + 1) M1_mem (tag := .sat) (by decide)).1


/-! ## Assembly -/

/-- The region guards of the leaf pass (kernel evaluation of the tube pass). -/
theorem tleaf_guards : guardsOk tleaf (circuitForms tnet tbox tleaf) = true := by
  decide +kernel

/-- Every MOS is strictly in its tagged region on the whole tube, and at the centre the true
residual is the tagged one. -/
example (p : Params 1) (hp : InBox tbox p) :
    residual tnet p ((leafCert tnet tbox tleaf).centre ((tnet.T0 : ℚ) : ℝ) p) =
      residualTag tnet p tleaf.regions ((leafCert tnet tbox tleaf).centre ((tnet.T0 : ℚ) : ℝ) p) :=
  residual_eq_residualTag _ _ _ _ (by
    simpa using guards_encl tleaf_ok hp tleaf_guards (y := 0)
      (by intro i; simp [leafCert, LeafCert.ofData, tleaf, ofFx, u]; positivity))

/-- The Jacobian of the tagged residual of the two-element netlist in closed form: the MOS
entry plus the resistor's conductance `10 µS`. -/
example (p : Params 1) (x : Fin 1 → ℝ) :
    fderiv ℝ (residualTag tnet p [.sat]) x (Pi.single 0 1) 0 =
      mosJac tnet p (volt tnet p x) M1 .sat 0 0 + 10 := by
  rw [fderiv_residualTag_eq tnet p [.sat] x (by
    rw [show tnet.mosList = [M1] from rfl]; simp [M1, Node.idx]) 0 0]
  rw [show tnet.mosList = [M1] from rfl]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  congr 1
  simp [tnet, linJac, ind, Node.idx]

/-- The checker's `J` entries enclose that Jacobian on the tube, and its `F` entries enclose the
tagged residual at the centre. -/
example (p : Params 1) (hp : InBox tbox p) :
    (∀ y ∈ tube (leafCert tnet tbox tleaf).w,
      ∃ σ' : ℕ → ℝ, Val σ' ∧ JOK (tubeLt tnet) σ' (circuitForms tnet tbox tleaf).jac
        (fun i k => fderiv ℝ (residualTag tnet p tleaf.regions)
          ((leafCert tnet tbox tleaf).centre ((tnet.T0 : ℚ) : ℝ) p + y) (Pi.single k 1) i)) ∧
    ∃ σ' : ℕ → ℝ, Val σ' ∧ FOK (resK 1) (resK 1 + 1) σ' (residualForms tnet tbox tleaf)
      (residualTag tnet p tleaf.regions
        ((leafCert tnet tbox tleaf).centre ((tnet.T0 : ℚ) : ℝ) p)) := by
  obtain ⟨hJ, σ', hv, -, hF⟩ := forms_encl tleaf_ok hp
  exact ⟨fun y hy => (hJ y hy).elim fun σ h => ⟨σ, h.1, h.2.2⟩, σ', hv, hF⟩

/-- The checker's entry lists of this leaf: `J` has `M1`'s gate and drain columns of its drain
row (its source is ground) and the resistor's diagonal entry (its other end is a rail), all at
`(0, 0)`; `F` has `M1`'s drain current and the resistor current, both in row 0. -/
example : ((circuitForms tnet tbox tleaf).jac.map (fun e => (e.1, e.2.1))) =
      [(0, 0), (0, 0), (0, 0)] ∧
    ((residualForms tnet tbox tleaf).map (·.1)) = [0, 0] := by
  decide +kernel

end NetSoundCircuitTest
