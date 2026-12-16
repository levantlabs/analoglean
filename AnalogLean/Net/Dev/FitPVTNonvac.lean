import AnalogLean.Net.Dev.LocalFit
import NetCheck.Dev.FitPVT

/-!
# Non-vacuity of the PVT-box hypothesis (proof side; not trusted)

With one window per card name, nonnegative bands, every `.ext k` coordinate of a
card's fit in the model list of the polarity of every element with that name (`OwnOk`), and the
elements of one name of one polarity (`PolCons`), the family of the fitted polynomials
themselves (`polyFamC`) satisfies `FitsAllFP` with zero error.

The witness reads the point back from the process values: `ptOf N pol T π` has temperature `T`
and, for each external `k`, the entry of `π` at the first position of `.ext k` in `N.model pol`
(`readAt`); at `π = procVals N pol p` that is `p.ext k` whenever `.ext k` occurs in the list
(`readAt_procVals`). A fit at a point reads the point only through its coordinates
(`atPt_congr`), so the witness is `w.atPt p` at every point.
-/

namespace Net

open NetCheck
open NetCheck.Dev.FitPVT (polOf)

variable {n r nx : ℕ}

/-- The entry of `π` at the first position of `.ext k` in `L` (0 if none). -/
def readAt : List (SrcVal nx) → List ℝ → Fin nx → ℝ
  | [], _, _ => 0
  | s :: ss, π, k => if s = .ext k then π.headD 0 else readAt ss π.tail k

theorem readAt_procVals (L : List (SrcVal nx)) (p : Params nx) (k : Fin nx)
    (hk : SrcVal.ext k ∈ L) : readAt L (L.map (srcVal p)) k = p.ext k := by
  induction L with
  | nil => simp at hk
  | cons s ss ih =>
      by_cases hs : s = .ext k
      · simp [readAt, hs, srcVal]
      · simp only [readAt, hs, if_false, List.map_cons, List.tail_cons]
        rcases List.mem_cons.1 hk with h | h
        · exact absurd h.symm hs
        · exact ih h

/-- A parameter point with temperature `T` whose externals are read back from `π`. -/
def ptOf (N : Netlist n r nx) (pol : Pol) (T : ℝ) (π : List ℝ) : Params nx :=
  { nmos := ⟨0, 0, 0⟩, pmos := ⟨0, 0, 0⟩, T := T, ext := fun k => readAt (N.model pol) π k }

/-- The fitted polynomial family: each name's single window at the point read back from the
process values of the name's polarity (`0` for a name with no or several windows). -/
noncomputable def polyFamC (N : Netlist n r nx) (fits : FitTableC nx) : DevFamP :=
  fun nm T π u => match fitsOfC fits nm with
    | [w] => (w.atPt (ptOf N (polOf N nm) T π)).poly u
    | _ => 0

/-- Every `.ext k` coordinate of a card's fit occurs in the model list of the polarity of every
MOS element with that name. -/
def OwnOk (N : Netlist n r nx) (fits : FitTableC nx) : Prop :=
  ∀ e ∈ N.elems, match e with
    | .mos nm _ pol _ _ _ _ _ _ =>
        ∀ w ∈ fitsOfC fits nm, ∀ c ∈ w.coords, ∀ k : Fin nx, c.1 = .ext k →
          SrcVal.ext k ∈ N.model pol
    | _ => True

/-- Every MOS element's polarity is the polarity of the first element with its name. -/
def PolCons (N : Netlist n r nx) : Prop :=
  ∀ e ∈ N.elems, match e with
    | .mos nm _ pol _ _ _ _ _ _ => polOf N nm = pol
    | _ => True

theorem atPt_congr (w : FitDataC nx) (p q : Params nx)
    (h : ∀ c ∈ w.coords, coordVal p c.1 = coordVal q c.1) : w.atPt p = w.atPt q := by
  have hs : w.coords.map (normCoord p) = w.coords.map (normCoord q) := by
    apply List.map_congr_left
    intro c hc
    simp only [normCoord, h c hc]
  simp only [FitDataC.atPt, hs]

theorem differentiable_list_sum {ι : Type*} (L : List ι) (f : ι → ℝ × ℝ × ℝ → ℝ)
    (hf : ∀ i ∈ L, Differentiable ℝ (f i)) :
    Differentiable ℝ (fun u => (L.map fun i => f i u).sum) := by
  induction L with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hf a (by simp)).add (ih fun i hi => hf i (by simp [hi]))

theorem atPt_poly_differentiable (w : FitDataC nx) (p : Params nx) :
    Differentiable ℝ (w.atPt p).poly := by
  simp only [FitDataC.atPt]
  apply differentiable_list_sum
  intro t _
  fun_prop

/-- The loop break keeps the process values: `breakAt` lifts the model lists, `snocExt` keeps
the old externals. -/
theorem procVals_breakAt (N : Netlist n r nx) (dev : String) (pol : Pol) (p : Params nx)
    (vt : ℝ) : procVals (N.breakAt dev) pol (p.snocExt vt) = procVals N pol p := by
  cases pol <;>
    simp [procVals, Netlist.model, Netlist.breakAt, Function.comp_def, srcVal_liftExt]

theorem fitsAllFP_poly (R : Ranges nx) (N : Netlist n r nx) (fits : FitTableC nx)
    (h1 : ∀ nm, (fitsOfC fits nm).length ≤ 1)
    (h0 : ∀ nm, ∀ w ∈ fitsOfC fits nm,
      0 ≤ w.epsI ∧ 0 ≤ w.epsGm ∧ 0 ≤ w.epsGds ∧ 0 ≤ w.epsGmb)
    (hown : OwnOk N fits) (hpol : PolCons N) :
    FitsAllFP R N fits (polyFamC N fits) := by
  intro p _ e he
  have ho := hown e he
  have hp := hpol e he
  cases e with
  | mos nm m pol d g s b wl l =>
      simp only at ho hp
      intro w hw
      have hone : fitsOfC fits nm = [w] := by
        match hl : fitsOfC fits nm, h1 nm, hw with
        | [], _, hw' => simp at hw'
        | [w'], _, hw' => simp at hw'; simp [hw']
        | _ :: _ :: _, hlen, _ => simp at hlen
      have hpt : w.atPt (ptOf N pol p.T (procVals N pol p)) = w.atPt p := by
        apply atPt_congr
        intro c hc
        rcases hc1 : c.1 with _ | k
        · rfl
        · have hk := ho w hw c hc k hc1
          simp only [coordVal, ptOf, procVals]
          exact readAt_procVals _ p k hk
      have hf : polyFamC N fits nm p.T (procVals N pol p) = (w.atPt p).poly := by
        funext u
        simp only [polyFamC, hone, hp, hpt]
      obtain ⟨e0, e1, e2, e3⟩ := h0 nm w hw
      rw [hf]
      refine ⟨⟨Set.univ, isOpen_univ, Set.subset_univ _,
        (atPt_poly_differentiable w p).differentiableOn⟩, ?_⟩
      intro u _
      simp only [sub_self, abs_zero]
      exact ⟨by simp only [FitDataC.atPt]; exact_mod_cast e0,
        by simp only [FitDataC.atPt]; exact_mod_cast e1,
        by simp only [FitDataC.atPt]; exact_mod_cast e2,
        by simp only [FitDataC.atPt]; exact_mod_cast e3⟩
  | res => trivial
  | isrc => trivial
  | cap => trivial

end Net
