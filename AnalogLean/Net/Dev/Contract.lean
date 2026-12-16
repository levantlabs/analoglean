import AnalogLean.Net.Dev.Model
import AnalogLean.Net.Sound.Device
import NetCheck.Dev.Level1T

/-!
# The device contract (`NetSound.Contract M C`)

The soundness obligations of a checker record `C : NetCheck.Dev.DevCheck` against a trusted
model `M : Net.DevModel`. They are the DC obligations; with them the DC, gain (both forms),
forced and UGF S1 checks are proven generic (`checkCert_soundM`, `checkGCert_soundM`,
`checkFCert_soundM`, `checkUCert_soundM`). The other paths have their own contracts (listed at
the end of this comment). The generic soundness proofs use a device only through these fields;
a model instance proves them once
(`Dev/Level1T.lean` for `level1t`, `Dev/Level1LinContract.lean` for `level1lin`,
`Dev/Level1BDContract.lean` for `level1bd`).

Data fields (proof-side, not trusted): the real values the region forms enclose (`rv`), the
strict region guard (`guard`), the smooth current of each region (`br`) and its three partial
derivatives with respect to `(vgs, vds, vsb)` (`gm`, `gds`, `gsb`). Obligations:

* `br_cutoff`, `gm_cutoff`, …: the cutoff tag carries no current (the generic assembly drops a
  cutoff device);
* `br_deriv`: each region's current has the stated derivative;
* `cur_eventuallyEq`: where a guard holds strictly, the model's current (sign-normalised as the
  semantics does) equals the region's current near the point;
* `forms_ok`: over any pass arithmetic (`ArOK`), inputs that enclose the device's terminal
  voltages, process slots, θ, `T − T0` and tech constants give forms enclosing the region
  values, and for a conducting tag the current and its derivatives;
* `guards_ok`: positive guard lower bounds give the strict guard;
* `spec_ok`: a passing spec check gives `dmin ≤ vdsat` and `vdsat + margin ≤ vds`.

Not in this structure, each in a contract of its own: the capacitance obligations of the S2
and S3 checks (the `meyer` table against the admissible set; `ContractC`,
`Dev/ContractC.lean`), the interval obligations of the states checker (current and slope
intervals; `ContractS`, `Sound/States2.lean`), and the off rule of the dead-state check (exact
zero channel current; `ContractD`, `Dev/DeadSound.lean`).
-/

namespace NetSound

open NetCheck NetCheck.Dev Net Filter Topology

/-- The derivative `u ↦ a·u_gs + b·u_ds + c·u_sb` on a bias. -/
noncomputable def biasDeriv (a b c : ℝ) : Env.Bias →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    b • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
    c • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

@[simp] theorem biasDeriv_apply (a b c : ℝ) (u : Env.Bias) :
    biasDeriv a b c u = a * u.1 + b * u.2.1 + c * u.2.2 := by
  simp [biasDeriv]

/-- A tech value encloses a real: a rational equal to it, or a form enclosing it. -/
def TechValOK {α : Type} (G : α → ℝ → Prop) : TechVal α → ℝ → Prop
  | .q x, v => (x : ℝ) = v
  | .f F, v => G F v

/-- The inputs of a device function enclose the device's data: terminal voltages, process slots
`s`, `θ(T0, T)`, `T − T0`, `T`, tech constants `tc`; and the geometry is positive. -/
structure DevInOK (M : DevModel) {α : Type} (ar : Ar α) (G : α → ℝ → Prop) (di : DevIn α)
    (s : ℕ → ℝ) (tc : List ℝ) (T0 T vd vg vs vb : ℝ) : Prop where
  xd : G di.xd vd
  xg : G di.xg vg
  xs : G di.xs vs
  xb : G di.xb vb
  P : ∀ j < 3, G (di.P.getD j ar.zero) (s j)
  th : G (di.Dv.getD 0 ar.zero) (Temp.theta T0 T)
  tm : G (di.Dv.getD 1 ar.zero) (T - T0)
  tT : G (di.Dv.getD 2 ar.zero) T
  tc : List.Forall₂ (TechValOK G) di.tc tc
  l_pos : 0 < di.l
  wl_pos : 0 < di.wl

/-- The device contract of `C` against `M` (DC, gain, forced and frequency paths). -/
structure Contract (M : DevModel) (C : DevCheck) where
  /-- the checker and the model read the same number of model parameters -/
  nq_eq : C.nq = M.nq
  rv : M.P → ℝ → Env.Bias → ℝ × ℝ
  guard : M.P → ℝ → Env.Bias → Region → Prop
  br : M.P → ℝ → Env.Bias → Region → ℝ
  gm : M.P → ℝ → Env.Bias → Region → ℝ
  gds : M.P → ℝ → Env.Bias → Region → ℝ
  gsb : M.P → ℝ → Env.Bias → Region → ℝ
  br_cutoff : ∀ P T b, br P T b .cutoff = 0
  gm_cutoff : ∀ P T b, gm P T b .cutoff = 0
  gds_cutoff : ∀ P T b, gds P T b .cutoff = 0
  gsb_cutoff : ∀ P T b, gsb P T b .cutoff = 0
  br_deriv : ∀ P T b tag,
    HasFDerivAt (fun x => br P T x tag) (biasDeriv (gm P T b tag) (gds P T b tag) (gsb P T b tag)) b
  cur_eventuallyEq : ∀ {X : Type} [TopologicalSpace X] (P : M.P) (pol : Pol) (tag : Region)
    (T : ℝ) (fd fg fs fb : X → ℝ), Continuous fd → Continuous fg → Continuous fs →
    Continuous fb → ∀ x0 : X,
    guard P T (orientedBias pol (fd x0) (fg x0) (fs x0) (fb x0)) tag →
    (fun x => mosDrainCurM M P pol T (fd x) (fg x) (fs x) (fb x)) =ᶠ[𝓝 x0]
      fun x => sgn pol * br P T (orientedBias pol (fd x) (fg x) (fs x) (fb x)) tag
  forms_ok : ∀ {α : Type} {ar : Ar α} {σ : ℕ → ℝ} {Lb : ℕ} {G : α → ℝ → Prop},
    ArOK ar σ Lb G → ∀ {di : DevIn α} {s : ℕ → ℝ} {tc : List ℝ} {T0 T vd vg vs vb : ℝ},
    DevInOK M ar G di s tc T0 T vd vg vs vb →
    let P := M.bind s tc di.wl di.l T0
    let b := orientedBias di.pol vd vg vs vb
    let dv := C.dv ar di
    G dv.1 (rv P T b).1 ∧ G dv.2 (rv P T b).2 ∧
      ∀ tag, tag ≠ .cutoff →
        G (C.cur ar di tag dv) (br P T b tag) ∧ G (C.der ar di tag dv).1 (gm P T b tag) ∧
          G (C.der ar di tag dv).2.1 (gds P T b tag) ∧ G (C.der ar di tag dv).2.2 (gsb P T b tag)
  guards_ok : ∀ {σ : ℕ → ℝ}, Val σ → ∀ {L0 : ℕ} {dv : NetCheck.Form × NetCheck.Form}
    {P : M.P} {T : ℝ} {b : Env.Bias} {tag : Region},
    TubeG σ L0 dv.1 (rv P T b).1 → TubeG σ L0 dv.2 (rv P T b).2 →
    (∀ x ∈ C.guards tag dv, 0 < x) → guard P T b tag
  spec_ok : ∀ {σ : ℕ → ℝ}, Val σ → ∀ {L0 : ℕ} {dv : NetCheck.Form × NetCheck.Form}
    {P : M.P} {T : ℝ} {b : Env.Bias} {dmin margin : ℤ},
    TubeG σ L0 dv.1 (rv P T b).1 → TubeG σ L0 dv.2 (rv P T b).2 →
    C.spec dmin margin dv = true →
    ofFx dmin ≤ M.vdsat P T b ∧ M.vdsat P T b + ofFx margin ≤ b.vds

end NetSound
