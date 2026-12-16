import AnalogLean.Net.Dev.FreqS2Sem
import AnalogLean.Net.Dev.Region
import AnalogLean.Net.Dev.Level1T
import AnalogLean.Net.Sound.FreqS2
import NetCheck.Dev.Freq

/-!
# The capacitance contract (`NetSound.ContractC Kt Mc`, proof side)

The obligations of a checker record `Cd` (its Meyer table `Cd.meyer`, read by the S2 and S3
checks) against a capacitance model `Mc : CapModel Md`, on top of the device contract
`Kt : Contract Md Cd` (whose guards select the tags):

* `shape`: the model's data shape is the one the semantics gives today (`ncv = 1`: `[cox]`;
  `ndv = 0`), so `capGeoOf` succeeds and the admissible set can be non-empty (with another
  shape `ElemAdmM` is false at every MOS, so for a netlist with at least one MOS every
  statement over the model is false); used for non-emptiness and in the box step
  (`elem_boxM`); the model cannot read past its shape (`CapGeo ncv ndv`);
* `meyer_len`: the table has three rows per tag (the checker zips `[s, d, b]` with it);
* `guard_fwd`: a guard forces `vds > 0` (the checker stamps in the labelled orientation, the
  semantics in the acting one; with `vds > 0` they agree);
* `meyer_box`: under the guard of `tag`, every admissible terminal matrix is Meyer's matrix of a
  triple `(cgs, cgd, cgb)` within the table's centre ± radius (times `X`);
* `adm_nonempty`: for `X ≥ 0` the admissible set is non-empty.

The table is a constant per tag (times `X`): a model whose capacitances vary within a region
must give a box covering the whole region. A charge-based or junction model needs a record with
per-leaf enclosures of the 16 entries, and this structure changes (proof side only).

From it: `capCR_okM` (the checker's `(Cc, Cr)` are `capCcD`, `capCrD` of the tags),
`capAdmM_boxM` (under `GuardsM`, every admissible `C` lies in that box), `capAdmM_nonemptyM`.
Instances: `level1tContractC`.
-/

namespace NetSound

open NetCheck NetCheck.Dev Net Matrix

variable {n r nx : ℕ} {Md : DevModel} {Cd : DevCheck}

/-- The gate-capacitance scale of the data, `cvals 0·wl·l·l` (F; `0·…` without a constant). -/
noncomputable def capX {ncv ndv : ℕ} (g : CapGeo ncv ndv) : ℝ :=
  (if h : 0 < ncv then g.cvals ⟨0, h⟩ else 0) * (g.wl : ℝ) * (g.l : ℝ) * (g.l : ℝ)

/-- Row `j` (`0`: `(g, s)`, `1`: `(g, d)`, `2`: `(g, b)`) of the record's table for `tag`. -/
def tabC (Cd : DevCheck) (tag : Region) (j : ℕ) : ℚ × ℚ := (Cd.meyer tag).getD j (0, 0)

/-- **The capacitance contract** of `Cd` against `Mc`, over the device contract `Kt`. -/
structure ContractC (Kt : Contract Md Cd) (Mc : CapModel Md) : Prop where
  shape : Mc.ncv = 1 ∧ Mc.ndv = 0
  meyer_len : ∀ tag, (Cd.meyer tag).length = 3
  guard_fwd : ∀ P T b tag, Kt.guard P T b tag → 0 < b.vds
  meyer_box : ∀ P T b tag g M, Kt.guard P T b tag → Mc.adm P T b g M →
    ∃ c : ℝ × ℝ × ℝ, M = meyerTerm c ∧
      |c.1 - ((tabC Cd tag 0).1 : ℝ) * capX g| ≤ ((tabC Cd tag 0).2 : ℝ) * capX g ∧
      |c.2.1 - ((tabC Cd tag 1).1 : ℝ) * capX g| ≤ ((tabC Cd tag 1).2 : ℝ) * capX g ∧
      |c.2.2 - ((tabC Cd tag 2).1 : ℝ) * capX g| ≤ ((tabC Cd tag 2).2 : ℝ) * capX g
  adm_nonempty : ∀ P T b g, 0 ≤ capX g → ∃ M, Mc.adm P T b g M

/-! ## The checker's box in real numbers -/

/-- Centre of the record's box for `tag`, scale `X`. -/
noncomputable def meyerCtrD (Cd : DevCheck) (tag : Region) (X : ℝ) : ℝ × ℝ × ℝ :=
  (((tabC Cd tag 0).1 : ℝ) * X, ((tabC Cd tag 1).1 : ℝ) * X, ((tabC Cd tag 2).1 : ℝ) * X)

/-- Radius of the record's box for `tag`, scale `X`. -/
noncomputable def meyerRadD (Cd : DevCheck) (tag : Region) (X : ℝ) : ℝ × ℝ × ℝ :=
  (((tabC Cd tag 0).2 : ℝ) * X, ((tabC Cd tag 1).2 : ℝ) * X, ((tabC Cd tag 2).2 : ℝ) * X)

/-- Centre stamps of element `e` under tag `ρ` (labelled orientation). -/
noncomputable def ctrMD (Cd : DevCheck) (N : Netlist n r nx) :
    Elem n r nx → Region → Matrix (Fin n) (Fin n) ℝ
  | .mos _ _ pol d g s b wl l, ρ =>
      stampM g s (meyerCtrD Cd ρ (meyerX N pol wl l)).1 +
        stampM g d (meyerCtrD Cd ρ (meyerX N pol wl l)).2.1 +
        stampM g b (meyerCtrD Cd ρ (meyerX N pol wl l)).2.2
  | _, _ => 0

/-- Radius stamps of element `e` under tag `ρ`. -/
noncomputable def radMD (Cd : DevCheck) (N : Netlist n r nx) :
    Elem n r nx → Region → Matrix (Fin n) (Fin n) ℝ
  | .mos _ _ pol d g s b wl l, ρ =>
      rstampM g s (meyerRadD Cd ρ (meyerX N pol wl l)).1 +
        rstampM g d (meyerRadD Cd ρ (meyerX N pol wl l)).2.1 +
        rstampM g b (meyerRadD Cd ρ (meyerX N pol wl l)).2.2
  | _, _ => 0

/-- The checker's centre matrix, in real numbers. -/
noncomputable def capCcD (Cd : DevCheck) (N : Netlist n r nx) (regs : List Region) :
    Matrix (Fin n) (Fin n) ℝ :=
  capM N + ((N.elems.zip (expandTags N.elems regs)).map fun et => ctrMD Cd N et.1 et.2).sum

/-- The checker's radius matrix, in real numbers. -/
noncomputable def capCrD (Cd : DevCheck) (N : Netlist n r nx) (regs : List Region) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((N.elems.zip (expandTags N.elems regs)).map fun et => radMD Cd N et.1 et.2).sum

theorem capX_geo {ncv ndv : ℕ} (hs : ncv = 1 ∧ ndv = 0) {N : Netlist n r nx} {pol : Pol}
    {wl l : ℚ} {g : CapGeo ncv ndv} (hg : capGeoOf ncv ndv wl l (capVals N pol) [] = some g) :
    capX g = meyerX N pol wl l := by
  obtain ⟨rfl, rfl⟩ := hs
  rw [capGeoOf_cox] at hg
  cases Option.some.inj hg
  simp [capX, meyerX]

theorem capGeoOf_some {ncv ndv : ℕ} (hs : ncv = 1 ∧ ndv = 0) (N : Netlist n r nx) (pol : Pol)
    (wl l : ℚ) : ∃ g, capGeoOf ncv ndv wl l (capVals N pol) [] = some g := by
  obtain ⟨rfl, rfl⟩ := hs
  exact ⟨_, capGeoOf_cox N pol wl l⟩

section
variable {Kt : Contract Md Cd} {Mc : CapModel Md} (Kc : ContractC Kt Mc)
include Kc

/-- One element: an admissible choice under the guard of its tag lies within the radius stamps
of the centre stamps. -/
theorem elem_boxM (N : Netlist n r nx) (p : Params nx) (x : Fin n → ℝ) (e : Elem n r nx)
    (M : Matrix (Fin 4) (Fin 4) ℝ) (ρ : Region) (hc : ElemAdmM Md Mc N p x e M)
    (hg : elemGuardM Kt N p (volt N p x) ρ e) (i k : Fin n) :
    |elemStampM N p x e M i k - ctrMD Cd N e ρ i k| ≤ radMD Cd N e ρ i k := by
  cases e with
  | mos nm md pol d g s b wl l =>
    have hvds := Kc.guard_fwd _ _ _ _ hg
    simp only [orientedBias, Env.Bias.vds] at hvds
    have hfwd : sgn pol * volt N p x s ≤ sgn pol * volt N p x d := by linarith
    simp only [ElemAdmM, actBias, hfwd, ↓reduceIte] at hc
    obtain ⟨cg, hcg, hc⟩ := hc
    obtain ⟨c, rfl, h1, h2, h3⟩ := Kc.meyer_box _ _ _ _ _ _ hg hc
    rw [capX_geo Kc.shape hcg] at h1 h2 h3
    simp only [elemStampM, actNodes, hfwd, ↓reduceIte, termStampM_meyerTerm, ctrMD, radMD,
      Matrix.add_apply]
    have t1 := stamp_diff g s (c0 := (meyerCtrD Cd ρ (meyerX N pol wl l)).1)
      (rr := (meyerRadD Cd ρ (meyerX N pol wl l)).1) h1 i k
    have t2 := stamp_diff g d (c0 := (meyerCtrD Cd ρ (meyerX N pol wl l)).2.1)
      (rr := (meyerRadD Cd ρ (meyerX N pol wl l)).2.1) h2 i k
    have t3 := stamp_diff g b (c0 := (meyerCtrD Cd ρ (meyerX N pol wl l)).2.2)
      (rr := (meyerRadD Cd ρ (meyerX N pol wl l)).2.2) h3 i k
    calc |stampM g s c.1 i k + stampM g d c.2.1 i k + stampM g b c.2.2 i k -
          (stampM g s (meyerCtrD Cd ρ (meyerX N pol wl l)).1 i k +
            stampM g d (meyerCtrD Cd ρ (meyerX N pol wl l)).2.1 i k +
            stampM g b (meyerCtrD Cd ρ (meyerX N pol wl l)).2.2 i k)|
        = |(stampM g s c.1 i k - stampM g s (meyerCtrD Cd ρ (meyerX N pol wl l)).1 i k) +
            (stampM g d c.2.1 i k - stampM g d (meyerCtrD Cd ρ (meyerX N pol wl l)).2.1 i k) +
            (stampM g b c.2.2 i k - stampM g b (meyerCtrD Cd ρ (meyerX N pol wl l)).2.2 i k)| := by
          ring_nf
      _ ≤ _ := (abs_add_three _ _ _).trans (add_le_add (add_le_add t1 t2) t3)
  | res => simp only [ElemAdmM] at hc; subst hc; simp [elemStampM, ctrMD, radMD]
  | isrc => simp only [ElemAdmM] at hc; subst hc; simp [elemStampM, ctrMD, radMD]
  | cap => simp only [ElemAdmM] at hc; subst hc; simp [elemStampM, ctrMD, radMD]

/-- **Admissible capacitances lie in the checker's box** (under the guards of the tags). -/
theorem capAdmM_boxM (N : Netlist n r nx) (p : Params nx) (regs : List Region) (x : Fin n → ℝ)
    (hG : GuardsM Kt N p regs x) (C : Matrix (Fin n) (Fin n) ℝ) (hC : CapAdmM Md Mc N p x C) :
    InCapBox (capCcD Cd N regs) (capCrD Cd N regs) C := by
  obtain ⟨Ms, hF, rfl⟩ := hC
  intro i k
  have e : (capM N + ((N.elems.zip Ms).map fun eM => elemStampM N p x eM.1 eM.2).sum) i k -
      capCcD Cd N regs i k =
      ((N.elems.zip Ms).map fun eM => elemStampM N p x eM.1 eM.2).sum i k -
        ((N.elems.zip (expandTags N.elems regs)).map fun et => ctrMD Cd N et.1 et.2).sum i k := by
    simp only [capCcD, Matrix.add_apply]
    ring
  rw [e]
  exact sum_box (R := ElemAdmM Md Mc N p x) (Q := fun e t => elemGuardM Kt N p (volt N p x) t e)
    (elemStampM N p x) (ctrMD Cd N) (radMD Cd N) i k
    (fun e M t hc hq => elem_boxM Kc N p x e M t hc hq i k) hF _ (length_expandTags _ _)
    (fun et het => hG et het)

/-- **The admissible set is non-empty** when every device scale is nonnegative. -/
theorem capAdmM_nonemptyM (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ)
    (hX : ∀ e ∈ N.elems, XNonneg N e) : ∃ C, CapAdmM Md Mc N p v C := by
  have pick : ∀ e ∈ N.elems, ∃ M, ElemAdmM Md Mc N p v e M := by
    intro e he
    cases e with
    | mos nm md pol d g s b wl l =>
      obtain ⟨cg, hcg⟩ := capGeoOf_some Kc.shape N pol wl l
      have hx : 0 ≤ capX cg := by rw [capX_geo Kc.shape hcg]; exact hX _ he
      obtain ⟨M, hM⟩ := Kc.adm_nonempty _ _ _ _ hx
      exact ⟨M, cg, hcg, hM⟩
    | res => exact ⟨0, rfl⟩
    | isrc => exact ⟨0, rfl⟩
    | cap => exact ⟨0, rfl⟩
  obtain ⟨Ms, hMs⟩ := forall₂_exists N.elems pick
  exact ⟨_, Ms, hMs, rfl⟩

/-- One element: the checker's capacitors under tag `t` stamp the S1 capacitors plus the
centre stamps, and the radius stamps. -/
theorem elemCapsR_sumD (N : Netlist n r nx) (e : Elem n r nx) (t : Region) (i k : Fin n) :
    ((Dev.elemCapsR Cd N e t).map fun c => svC c i k).sum =
        ((elemCaps N e).map fun c => sv1 c i k).sum + ctrMD Cd N e t i k ∧
      ((Dev.elemCapsR Cd N e t).map fun c => rvC c i k).sum = radMD Cd N e t i k := by
  cases e with
  | mos nm md pol d g s b wl l =>
    simp only [Dev.elemCapsR, elemCaps, ctrMD, radMD, ovCaps]
    obtain ⟨m0, m1, m2, hm⟩ : ∃ m0 m1 m2, Cd.meyer t = [m0, m1, m2] := by
      have hl := Kc.meyer_len t
      match h : Cd.meyer t, hl with
      | [a0, a1, a2], _ => exact ⟨a0, a1, a2, rfl⟩
    by_cases hX : N.cox pol * (wl * l) * l = 0
    · have hX' : meyerX N pol wl l = 0 := by rw [← meyerX_cast, hX]; simp
      rw [if_pos hX, hX']
      simp [svC, rvC, sv1, stampM, rstampM, meyerCtrD, meyerRadD]
    · rw [if_neg hX, ← meyerX_cast]
      simp [hm, tabC, svC, rvC, sv1, stampM, rstampM, meyerCtrD, meyerRadD, Matrix.add_apply]
      constructor <;> (push_cast; ring)
  | res => simp [Dev.elemCapsR, elemCaps, ctrMD, radMD]
  | isrc => simp [Dev.elemCapsR, elemCaps, ctrMD, radMD]
  | cap nm a b c =>
    simp [Dev.elemCapsR, elemCaps, ctrMD, radMD, svC, rvC, sv1]

/-- All elements, the tags consumed as `expandTags` does. -/
theorem capsR_sumD (N : Netlist n r nx) (i k : Fin n) :
    ∀ (es : List (Elem n r nx)) (ts : List Region),
      ((Dev.capsR Cd N es ts).map fun c => svC c i k).sum =
          ((es.flatMap (elemCaps N)).map fun c => sv1 c i k).sum +
            ((es.zip (expandTags es ts)).map fun et => ctrMD Cd N et.1 et.2 i k).sum ∧
        ((Dev.capsR Cd N es ts).map fun c => rvC c i k).sum =
          ((es.zip (expandTags es ts)).map fun et => radMD Cd N et.1 et.2 i k).sum
  | [], _ => by simp [Dev.capsR, expandTags]
  | e :: es, ts => by
    cases e with
    | mos nm md pol d g s b wl l =>
      obtain ⟨h1, h2⟩ := capsR_sumD N i k es ts.tail
      obtain ⟨e1, e2⟩ := elemCapsR_sumD Kc N (.mos nm md pol d g s b wl l) (ts.headD .cutoff) i k
      simp only [Dev.capsR, expandTags, isMos, if_true, List.map_append, List.sum_append,
        List.flatMap_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [e1, e2, h1, h2]
      constructor <;> ring
    | res nm a b g =>
      obtain ⟨h1, h2⟩ := capsR_sumD N i k es ts
      obtain ⟨e1, e2⟩ := elemCapsR_sumD Kc N (.res nm a b g) .cutoff i k
      simp only [Dev.capsR, expandTags, isMos, Bool.false_eq_true, if_false, List.map_append,
        List.sum_append, List.flatMap_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [e1, e2, h1, h2]
      constructor <;> ring
    | isrc nm a b v =>
      obtain ⟨h1, h2⟩ := capsR_sumD N i k es ts
      obtain ⟨e1, e2⟩ := elemCapsR_sumD Kc N (.isrc nm a b v) .cutoff i k
      simp only [Dev.capsR, expandTags, isMos, Bool.false_eq_true, if_false, List.map_append,
        List.sum_append, List.flatMap_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [e1, e2, h1, h2]
      constructor <;> ring
    | cap nm a b c =>
      obtain ⟨h1, h2⟩ := capsR_sumD N i k es ts
      obtain ⟨e1, e2⟩ := elemCapsR_sumD Kc N (.cap nm a b c) .cutoff i k
      simp only [Dev.capsR, expandTags, isMos, Bool.false_eq_true, if_false, List.map_append,
        List.sum_append, List.flatMap_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [e1, e2, h1, h2]
      constructor <;> ring

/-- The checker's `(Cc, Cr)` (exact rationals) are `capCcD`, `capCrD`, entry by entry. -/
def CapOK2D (Cd : DevCheck) (N : Netlist n r nx) (regs : List Region) (Cc Cr : List (List ℚ)) :
    Prop :=
  ∀ i k : Fin n, (((Cc.getD i.val []).getD k.val 0 : ℚ) : ℝ) = capCcD Cd N regs i k ∧
    (((Cr.getD i.val []).getD k.val 0 : ℚ) : ℝ) = capCrD Cd N regs i k

/-- **The record's capacitance box is `capCcD ± capCrD`.** -/
theorem capCR_okM (N : Netlist n r nx) (regs : List Region) :
    CapOK2D Cd N regs (Dev.capCR Cd N regs).1 (Dev.capCR Cd N regs).2 := by
  intro i k
  have h1 : ((Dev.capCR Cd N regs).1.getD i.val []).getD k.val 0 =
      capEntry ((Dev.capsR Cd N N.elems regs).map fun e => (e.1, e.2.1, e.2.2.1)) i.val k.val := by
    simp [Dev.capCR, List.getD_eq_getElem?_getD, i.isLt, k.isLt]
  have h2 : ((Dev.capCR Cd N regs).2.getD i.val []).getD k.val 0 =
      capEntryR (Dev.capsR Cd N N.elems regs) i.val k.val := by
    simp [Dev.capCR, List.getD_eq_getElem?_getD, i.isLt, k.isLt]
  obtain ⟨s1, s2⟩ := capsR_sumD Kc N i k N.elems regs
  refine ⟨?_, ?_⟩
  · rw [h1, capEntry_cast, List.map_map]
    have e : ((Dev.capsR Cd N N.elems regs).map
        ((fun c => sv1 c i k) ∘ fun e => (e.1, e.2.1, e.2.2.1))) =
        (Dev.capsR Cd N N.elems regs).map fun c => svC c i k := by
      apply List.map_congr_left; intro c _; rfl
    rw [e, s1]
    simp only [capCcD, Matrix.add_apply, capM, capList, lsum_apply, List.map_map]
    rfl
  · rw [h2, capEntryR_cast, s2]
    simp only [capCrD, lsum_apply, List.map_map]
    rfl

end

/-! ## The reference instance -/

/-- Where the strict guard of `ρ` holds at a bias, `ρ` is `regionOf` of that bias. -/
theorem regionOf_of_guard (P : Level1T.Params) (T : ℝ) (b : Env.Bias) (ρ : Region)
    (h : regionGuard P T b ρ) : regionOf (b.vgs - Level1T.vt P T b.vsb) b.vds = ρ := by
  simp only [regionOf]
  cases ρ with
  | cutoff =>
    obtain ⟨h1, -⟩ := h
    simp [h1.le]
  | triode =>
    obtain ⟨h1, h2⟩ := h
    have h3 : ¬ (b.vgs - Level1T.vt P T b.vsb ≤ 0) := by intro h'; linarith
    simp [h3, h2]
  | sat =>
    obtain ⟨h1, h2⟩ := h
    have h3 : ¬ (b.vgs - Level1T.vt P T b.vsb ≤ 0) := by intro h'; linarith
    have h4 : ¬ (b.vds < b.vgs - Level1T.vt P T b.vsb) := by intro h'; linarith
    simp [h3, h4]

/-- `capX` on Level1T's data shape `(1, 0)`: `cvals 0·wl·l·l`. -/
theorem capX_one (g : CapGeo 1 0) :
    capX g = g.cvals 0 * (g.wl : ℝ) * (g.l : ℝ) * (g.l : ℝ) := by
  simp only [capX, Nat.lt_one_iff, dite_true]
  rfl

/-- Level1T's admissible set is non-empty for `X ≥ 0`. -/
theorem level1tCap_nonempty (P : level1tModel.P) (T : ℝ) (b : Env.Bias) (g : CapGeo 1 0)
    (hx : 0 ≤ capX g) : ∃ M, level1tCap.adm P T b g M := by
  rw [capX_one] at hx
  set X := g.cvals 0 * (g.wl : ℝ) * (g.l : ℝ) * (g.l : ℝ) with hXd
  generalize hρ : regionOf (b.vgs - Level1T.vt P T b.vsb) b.vds = ρ
  cases ρ with
  | cutoff =>
    exact ⟨meyerTerm (0, 0, 0), (0, 0, 0), by
      show MeyerAdm (regionOf _ _) X _ _ _ ∧ _
      rw [hρ, MeyerAdm]; exact ⟨⟨le_rfl, by linarith, rfl, le_rfl, hx⟩, rfl⟩⟩
  | triode =>
    exact ⟨meyerTerm (X / 2, 0, 0), (X / 2, 0, 0), by
      show MeyerAdm (regionOf _ _) X _ _ _ ∧ _
      rw [hρ, MeyerAdm]
      refine ⟨⟨le_rfl, ?_, le_rfl, ?_, rfl⟩, rfl⟩ <;> dsimp only <;> linarith⟩
  | sat =>
    exact ⟨meyerTerm (2 / 3 * X, 0, 0), (2 / 3 * X, 0, 0), by
      show MeyerAdm (regionOf _ _) X _ _ _ ∧ _
      rw [hρ]; simp [MeyerAdm]⟩

/-- Level1T's Meyer table meets the capacitance contract. -/
theorem level1tContractC : ContractC level1tContract level1tCap where
  shape := ⟨rfl, rfl⟩
  meyer_len := by intro tag; cases tag <;> rfl
  guard_fwd := fun _ _ _ _ h => regionGuard.vds_pos h
  meyer_box := by
    intro P T b tag g M hg hM
    obtain ⟨c, hc, rfl⟩ := hM
    rw [show capX g = _ from capX_one g]
    have hreg := regionOf_of_guard P T b tag hg
    rw [hreg] at hc
    obtain ⟨h1, h2, h3⟩ := meyerAdm_in hc
    refine ⟨c, rfl, ?_, ?_, ?_⟩ <;>
      cases tag <;> simp_all [tabC, level1t, meyerTab, meyerCtr, meyerRad] <;>
      first | (convert ‹_› using 2 <;> push_cast <;> ring) | linarith
  adm_nonempty P T b g hx := level1tCap_nonempty P T b g hx

end NetSound
