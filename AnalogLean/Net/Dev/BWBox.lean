import AnalogLean.Net.Dev.BWBridge
import AnalogLean.Net.Dev.ContractC
import NetCheck.Dev.BW

/-!
# The source-coupling box of the bandwidth check (spec §20.4, proof side)

The checker's `(cuc, cur) = Dev.cuCR Cd N k regs` are, entry by entry, `cucD` and `curD`
(`cuCR_okM`): `capU N k` plus the source-coupling stamps of the record's Meyer centres, and the
radius stamps. Under the guards of the tags, every admissible pair `(C, c_u)` (`CapAdmUM`) has
`|c_u − cucD| ≤ curD` (`capAdmUM_cuBoxM`, as `capAdmM_boxM` for `C`); its `C` is admissible
alone (`capAdmUM_capAdmM`), and the pairs are non-empty when every device scale is nonnegative
(`capAdmUM_nonemptyM`).
-/

namespace NetSound

open NetCheck NetCheck.Dev Net Matrix

variable {n r nx : ℕ} {Md : DevModel} {Cd : DevCheck}

/-- The radius stamp of one capacitor's source coupling (as `rstampM`). -/
noncomputable def rstampU (N : Netlist n r nx) (k : Fin nx) (a b : Node n r) (rr : ℝ) :
    Fin n → ℝ := fun i =>
  10 ^ 6 * rr * |nodeW a i - nodeW b i| * |railW N k a - railW N k b|

theorem stampU_diff (N : Netlist n r nx) (k : Fin nx) (a b : Node n r) {c c0 rr : ℝ}
    (h : |c - c0| ≤ rr) (i : Fin n) :
    |stampU N k a b c i - stampU N k a b c0 i| ≤ rstampU N k a b rr i := by
  have e : stampU N k a b c i - stampU N k a b c0 i =
      10 ^ 6 * (c - c0) * (nodeW a i - nodeW b i) * (railW N k a - railW N k b) := by
    simp only [stampU]; ring
  rw [e, abs_mul, abs_mul, abs_mul]
  simp only [rstampU, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 6)]
  have hw := mul_nonneg (abs_nonneg (nodeW a i - nodeW b i))
    (abs_nonneg (railW N k a - railW N k b))
  nlinarith [mul_le_mul_of_nonneg_right h hw]

/-- Centre source-coupling stamps of element `e` under tag `ρ` (labelled orientation). -/
noncomputable def ctrUD (Cd : DevCheck) (N : Netlist n r nx) (k : Fin nx) :
    Elem n r nx → Region → Fin n → ℝ
  | .mos _ _ pol d g s b wl l, ρ =>
      stampU N k g s (meyerCtrD Cd ρ (meyerX N pol wl l)).1 +
        stampU N k g d (meyerCtrD Cd ρ (meyerX N pol wl l)).2.1 +
        stampU N k g b (meyerCtrD Cd ρ (meyerX N pol wl l)).2.2
  | _, _ => 0

/-- Radius source-coupling stamps of element `e` under tag `ρ`. -/
noncomputable def radUD (Cd : DevCheck) (N : Netlist n r nx) (k : Fin nx) :
    Elem n r nx → Region → Fin n → ℝ
  | .mos _ _ pol d g s b wl l, ρ =>
      rstampU N k g s (meyerRadD Cd ρ (meyerX N pol wl l)).1 +
        rstampU N k g d (meyerRadD Cd ρ (meyerX N pol wl l)).2.1 +
        rstampU N k g b (meyerRadD Cd ρ (meyerX N pol wl l)).2.2
  | _, _ => 0

/-- The checker's source-coupling centre, in real numbers. -/
noncomputable def cucD (Cd : DevCheck) (N : Netlist n r nx) (k : Fin nx) (regs : List Region) :
    Fin n → ℝ :=
  capU N k + ((N.elems.zip (expandTags N.elems regs)).map fun et => ctrUD Cd N k et.1 et.2).sum

/-- The checker's source-coupling radius, in real numbers. -/
noncomputable def curD (Cd : DevCheck) (N : Netlist n r nx) (k : Fin nx) (regs : List Region) :
    Fin n → ℝ :=
  ((N.elems.zip (expandTags N.elems regs)).map fun et => radUD Cd N k et.1 et.2).sum

/-- `c_u` in the box `cc ± cr`. -/
def InCuBox (cc cr cu : Fin n → ℝ) : Prop := ∀ i, |cu i - cc i| ≤ cr i

theorem vsum_apply (L : List (Fin n → ℝ)) (i : Fin n) : L.sum i = (L.map fun v => v i).sum := by
  induction L with
  | nil => simp
  | cons v L ih => simp [List.sum_cons, ih]

/-- Sum over aligned lists of the element bounds (vectors; as `sum_box`). -/
theorem sum_boxU {E γ τ : Type*} {R : E → γ → Prop} {Q : E → τ → Prop}
    (f : E → γ → Fin n → ℝ) (g h : E → τ → Fin n → ℝ)
    (i : Fin n) (hb : ∀ e c t, R e c → Q e t → |f e c i - g e t i| ≤ h e t i) :
    ∀ {l : List E} {cs : List γ}, List.Forall₂ R l cs → ∀ ts : List τ, ts.length = l.length →
      (∀ et ∈ l.zip ts, Q et.1 et.2) →
      |((l.zip cs).map fun ec => f ec.1 ec.2).sum i -
          ((l.zip ts).map fun et => g et.1 et.2).sum i| ≤
        ((l.zip ts).map fun et => h et.1 et.2).sum i
  | [], [], .nil, ts, hl, _ => by
      have : ts = [] := List.eq_nil_of_length_eq_zero hl
      subst this
      simp
  | _ :: _, _ :: _, .cons _ _, [], hl, _ => by simp at hl
  | e :: l, c :: cs, .cons hr hrest, t :: ts, hl, hq => by
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, Pi.add_apply]
      have h1 := hb e c t hr (hq (e, t) (by simp))
      have h2 := sum_boxU f g h i hb hrest ts (by simpa using hl)
        (fun et het => hq et (by simp [het]))
      calc |f e c i + ((l.zip cs).map fun ec => f ec.1 ec.2).sum i -
            (g e t i + ((l.zip ts).map fun et => g et.1 et.2).sum i)|
          = |(f e c i - g e t i) + (((l.zip cs).map fun ec => f ec.1 ec.2).sum i -
              ((l.zip ts).map fun et => g et.1 et.2).sum i)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)

section
variable {Kt : Contract Md Cd} {Mc : CapModel Md} (Kc : ContractC Kt Mc)
include Kc

/-- One element: an admissible choice under the guard of its tag has its source-coupling stamp
within the radius stamps of the centre stamps. -/
theorem elemU_boxM (N : Netlist n r nx) (p : Params nx) (x : Fin n → ℝ) (k : Fin nx)
    (e : Elem n r nx) (M : Matrix (Fin 4) (Fin 4) ℝ) (ρ : Region) (hc : ElemAdmM Md Mc N p x e M)
    (hg : elemGuardM Kt N p (volt N p x) ρ e) (i : Fin n) :
    |elemStampU N p x k e M i - ctrUD Cd N k e ρ i| ≤ radUD Cd N k e ρ i := by
  cases e with
  | mos nm md pol d g s b wl l =>
    have hvds := Kc.guard_fwd _ _ _ _ hg
    simp only [orientedBias, Env.Bias.vds] at hvds
    have hfwd : sgn pol * volt N p x s ≤ sgn pol * volt N p x d := by linarith
    simp only [ElemAdmM, actBias, hfwd, ↓reduceIte] at hc
    obtain ⟨cg, hcg, hc⟩ := hc
    obtain ⟨c, rfl, h1, h2, h3⟩ := Kc.meyer_box _ _ _ _ _ _ hg hc
    rw [capX_geo Kc.shape hcg] at h1 h2 h3
    simp only [elemStampU, actNodes, hfwd, ↓reduceIte, termStampU_meyerTerm, ctrUD, radUD,
      Pi.add_apply]
    have t1 := stampU_diff N k g s (c0 := (meyerCtrD Cd ρ (meyerX N pol wl l)).1)
      (rr := (meyerRadD Cd ρ (meyerX N pol wl l)).1) h1 i
    have t2 := stampU_diff N k g d (c0 := (meyerCtrD Cd ρ (meyerX N pol wl l)).2.1)
      (rr := (meyerRadD Cd ρ (meyerX N pol wl l)).2.1) h2 i
    have t3 := stampU_diff N k g b (c0 := (meyerCtrD Cd ρ (meyerX N pol wl l)).2.2)
      (rr := (meyerRadD Cd ρ (meyerX N pol wl l)).2.2) h3 i
    calc |stampU N k g s c.1 i + stampU N k g d c.2.1 i + stampU N k g b c.2.2 i -
          (stampU N k g s (meyerCtrD Cd ρ (meyerX N pol wl l)).1 i +
            stampU N k g d (meyerCtrD Cd ρ (meyerX N pol wl l)).2.1 i +
            stampU N k g b (meyerCtrD Cd ρ (meyerX N pol wl l)).2.2 i)|
        = |(stampU N k g s c.1 i - stampU N k g s (meyerCtrD Cd ρ (meyerX N pol wl l)).1 i) +
            (stampU N k g d c.2.1 i - stampU N k g d (meyerCtrD Cd ρ (meyerX N pol wl l)).2.1 i) +
            (stampU N k g b c.2.2 i -
              stampU N k g b (meyerCtrD Cd ρ (meyerX N pol wl l)).2.2 i)| := by
          ring_nf
      _ ≤ _ := (abs_add_three _ _ _).trans (add_le_add (add_le_add t1 t2) t3)
  | res => simp only [ElemAdmM] at hc; subst hc; simp [elemStampU, ctrUD, radUD]
  | isrc => simp only [ElemAdmM] at hc; subst hc; simp [elemStampU, ctrUD, radUD]
  | cap => simp only [ElemAdmM] at hc; subst hc; simp [elemStampU, ctrUD, radUD]

/-- **Admissible source couplings lie in the checker's box** (under the guards of the tags). -/
theorem capAdmUM_cuBoxM (N : Netlist n r nx) (p : Params nx) (regs : List Region)
    (x : Fin n → ℝ) (k : Fin nx) (hG : GuardsM Kt N p regs x) (C : Matrix (Fin n) (Fin n) ℝ)
    (cu : Fin n → ℝ) (hC : CapAdmUM Md Mc N p x k C cu) :
    InCuBox (cucD Cd N k regs) (curD Cd N k regs) cu := by
  obtain ⟨Ms, hF, -, rfl⟩ := hC
  intro i
  have e : (capU N k + ((N.elems.zip Ms).map fun eM => elemStampU N p x k eM.1 eM.2).sum) i -
      cucD Cd N k regs i =
      ((N.elems.zip Ms).map fun eM => elemStampU N p x k eM.1 eM.2).sum i -
        ((N.elems.zip (expandTags N.elems regs)).map fun et => ctrUD Cd N k et.1 et.2).sum i := by
    simp only [cucD, Pi.add_apply]
    ring
  rw [e]
  exact sum_boxU (R := ElemAdmM Md Mc N p x) (Q := fun e t => elemGuardM Kt N p (volt N p x) t e)
    (elemStampU N p x k) (ctrUD Cd N k) (radUD Cd N k) i
    (fun e M t hc hq => elemU_boxM Kc N p x k e M t hc hq i) hF _ (length_expandTags _ _)
    (fun et het => hG et het)

end

/-- The `C` of an admissible pair is admissible. -/
theorem capAdmUM_capAdmM {Mc : CapModel Md} {N : Netlist n r nx} {p : Params nx}
    {v : Fin n → ℝ} {k : Fin nx} {C : Matrix (Fin n) (Fin n) ℝ} {cu : Fin n → ℝ}
    (h : CapAdmUM Md Mc N p v k C cu) : CapAdmM Md Mc N p v C := by
  obtain ⟨Ms, hF, hC, -⟩ := h
  exact ⟨Ms, hF, hC⟩

/-- An admissible `C` has an admissible pair. -/
theorem capAdmUM_of_capAdmM {Mc : CapModel Md} {N : Netlist n r nx} {p : Params nx}
    {v : Fin n → ℝ} (k : Fin nx) {C : Matrix (Fin n) (Fin n) ℝ} (h : CapAdmM Md Mc N p v C) :
    ∃ cu, CapAdmUM Md Mc N p v k C cu := by
  obtain ⟨Ms, hF, hC⟩ := h
  exact ⟨_, Ms, hF, hC, rfl⟩

/-! ## The checker's box in real numbers -/

/-- `1` if `a` is a rail driven by external parameter `k`, as an integer: `railW`. -/
theorem railWI_cast (N : Netlist n r nx) (k : Fin nx) (a : Node n r) :
    ((BW.railWI N k.val a : ℤ) : ℝ) = railW N k a := by
  cases a with
  | gnd => simp [BW.railWI, railW]
  | free j => simp [BW.railWI, railW]
  | rail j =>
    simp only [BW.railWI, railW]
    by_cases h : N.railVal j = .ext k
    · have h' : (N.railVal j).isExt k.val = true := (isExt_iff _ k).mpr h
      rw [if_pos h', if_pos h]; simp
    · have h' : ¬ (N.railVal j).isExt k.val = true := fun h'' => h ((isExt_iff _ k).mp h'')
      rw [if_neg h', if_neg h]; simp

/-- Centre source-coupling value of a checker capacitor `(a, b, centre, radius)`. -/
noncomputable def svU (N : Netlist n r nx) (k : Fin nx) (e : Node n r × Node n r × ℚ × ℚ)
    (i : Fin n) : ℝ :=
  10 ^ 6 * (e.2.2.1 : ℝ) * (nodeW e.1 i - nodeW e.2.1 i) * (railW N k e.1 - railW N k e.2.1)

/-- Radius source-coupling value of a checker capacitor. -/
noncomputable def rvU (N : Netlist n r nx) (k : Fin nx) (e : Node n r × Node n r × ℚ × ℚ)
    (i : Fin n) : ℝ :=
  10 ^ 6 * (e.2.2.2 : ℝ) * |nodeW e.1 i - nodeW e.2.1 i| * |railW N k e.1 - railW N k e.2.1|

/-- Source-coupling value of an S1 capacitor `(a, b, c)` (as in `capU`). -/
noncomputable def sv1U (N : Netlist n r nx) (k : Fin nx) (c : Node n r × Node n r × ℚ)
    (i : Fin n) : ℝ :=
  10 ^ 6 * (c.2.2 : ℝ) * (nodeW c.1 i - nodeW c.2.1 i) * (railW N k c.1 - railW N k c.2.1)

theorem cuEntry_cast (N : Netlist n r nx) (k : Fin nx)
    (caps : List (Node n r × Node n r × ℚ × ℚ)) (i : Fin n) :
    ((BW.cuEntry N k.val caps i.val : ℚ) : ℝ) = (caps.map fun e => svU N k e i).sum := by
  unfold BW.cuEntry
  rw [foldr_add_cast, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply, svU]
  push_cast
  rw [nodeWI_cast, nodeWI_cast, railWI_cast, railWI_cast]
  ring

theorem cuEntryR_cast (N : Netlist n r nx) (k : Fin nx)
    (caps : List (Node n r × Node n r × ℚ × ℚ)) (i : Fin n) :
    ((BW.cuEntryR N k.val caps i.val : ℚ) : ℝ) = (caps.map fun e => rvU N k e i).sum := by
  unfold BW.cuEntryR
  rw [foldr_add_cast, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply, rvU]
  rw [Rat.cast_mul, Rat.cast_mul, Nat.cast_mul, Rat.cast_mul, natAbs_cast_real, natAbs_cast_real]
  push_cast
  rw [nodeWI_cast, nodeWI_cast, railWI_cast, railWI_cast]
  ring

section
variable {Kt : Contract Md Cd} {Mc : CapModel Md} (Kc : ContractC Kt Mc)
include Kc

/-- One element: the checker's capacitors under tag `t` give the S1 source couplings plus the
centre stamps, and the radius stamps. -/
theorem elemCapsR_sumU (N : Netlist n r nx) (k : Fin nx) (e : Elem n r nx) (t : Region)
    (i : Fin n) :
    ((Dev.elemCapsR Cd N e t).map fun c => svU N k c i).sum =
        ((elemCaps N e).map fun c => sv1U N k c i).sum + ctrUD Cd N k e t i ∧
      ((Dev.elemCapsR Cd N e t).map fun c => rvU N k c i).sum = radUD Cd N k e t i := by
  cases e with
  | mos nm md pol d g s b wl l =>
    simp only [Dev.elemCapsR, elemCaps, ctrUD, radUD, ovCaps]
    obtain ⟨m0, m1, m2, hm⟩ : ∃ m0 m1 m2, Cd.meyer t = [m0, m1, m2] := by
      have hl := Kc.meyer_len t
      match h : Cd.meyer t, hl with
      | [a0, a1, a2], _ => exact ⟨a0, a1, a2, rfl⟩
    by_cases hX : N.cox pol * (wl * l) * l = 0
    · have hX' : meyerX N pol wl l = 0 := by rw [← meyerX_cast, hX]; simp
      rw [if_pos hX, hX']
      simp [svU, rvU, sv1U, stampU, rstampU, meyerCtrD, meyerRadD]
    · rw [if_neg hX, ← meyerX_cast]
      simp [hm, tabC, svU, rvU, sv1U, stampU, rstampU, meyerCtrD, meyerRadD]
      constructor <;> (push_cast; ring)
  | res => simp [Dev.elemCapsR, elemCaps, ctrUD, radUD]
  | isrc => simp [Dev.elemCapsR, elemCaps, ctrUD, radUD]
  | cap nm a b c =>
    simp [Dev.elemCapsR, elemCaps, ctrUD, radUD, svU, rvU, sv1U]

/-- All elements, the tags consumed as `expandTags` does. -/
theorem capsR_sumU (N : Netlist n r nx) (k : Fin nx) (i : Fin n) :
    ∀ (es : List (Elem n r nx)) (ts : List Region),
      ((Dev.capsR Cd N es ts).map fun c => svU N k c i).sum =
          ((es.flatMap (elemCaps N)).map fun c => sv1U N k c i).sum +
            ((es.zip (expandTags es ts)).map fun et => ctrUD Cd N k et.1 et.2 i).sum ∧
        ((Dev.capsR Cd N es ts).map fun c => rvU N k c i).sum =
          ((es.zip (expandTags es ts)).map fun et => radUD Cd N k et.1 et.2 i).sum
  | [], _ => by simp [Dev.capsR, expandTags]
  | e :: es, ts => by
    cases e with
    | mos nm md pol d g s b wl l =>
      obtain ⟨h1, h2⟩ := capsR_sumU N k i es ts.tail
      obtain ⟨e1, e2⟩ := elemCapsR_sumU Kc N k (.mos nm md pol d g s b wl l) (ts.headD .cutoff) i
      simp only [Dev.capsR, expandTags, isMos, if_true, List.map_append, List.sum_append,
        List.flatMap_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [e1, e2, h1, h2]
      constructor <;> ring
    | res nm a b g =>
      obtain ⟨h1, h2⟩ := capsR_sumU N k i es ts
      obtain ⟨e1, e2⟩ := elemCapsR_sumU Kc N k (.res nm a b g) .cutoff i
      simp only [Dev.capsR, expandTags, isMos, Bool.false_eq_true, if_false, List.map_append,
        List.sum_append, List.flatMap_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [e1, e2, h1, h2]
      constructor <;> ring
    | isrc nm a b v =>
      obtain ⟨h1, h2⟩ := capsR_sumU N k i es ts
      obtain ⟨e1, e2⟩ := elemCapsR_sumU Kc N k (.isrc nm a b v) .cutoff i
      simp only [Dev.capsR, expandTags, isMos, Bool.false_eq_true, if_false, List.map_append,
        List.sum_append, List.flatMap_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [e1, e2, h1, h2]
      constructor <;> ring
    | cap nm a b c =>
      obtain ⟨h1, h2⟩ := capsR_sumU N k i es ts
      obtain ⟨e1, e2⟩ := elemCapsR_sumU Kc N k (.cap nm a b c) .cutoff i
      simp only [Dev.capsR, expandTags, isMos, Bool.false_eq_true, if_false, List.map_append,
        List.sum_append, List.flatMap_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [e1, e2, h1, h2]
      constructor <;> ring

/-- **The checker's source-coupling box is `cucD ± curD`.** -/
theorem cuCR_okM (N : Netlist n r nx) (k : Fin nx) (regs : List Region) (i : Fin n) :
    (((Dev.cuCR Cd N k.val regs).1.getD i.val 0 : ℚ) : ℝ) = cucD Cd N k regs i ∧
      (((Dev.cuCR Cd N k.val regs).2.getD i.val 0 : ℚ) : ℝ) = curD Cd N k regs i := by
  have h1 : (Dev.cuCR Cd N k.val regs).1.getD i.val 0 =
      BW.cuEntry N k.val (Dev.capsR Cd N N.elems regs) i.val := by
    simp [Dev.cuCR, List.getD_eq_getElem?_getD, i.isLt]
  have h2 : (Dev.cuCR Cd N k.val regs).2.getD i.val 0 =
      BW.cuEntryR N k.val (Dev.capsR Cd N N.elems regs) i.val := by
    simp [Dev.cuCR, List.getD_eq_getElem?_getD, i.isLt]
  obtain ⟨s1, s2⟩ := capsR_sumU Kc N k i N.elems regs
  refine ⟨?_, ?_⟩
  · rw [h1, cuEntry_cast, s1]
    simp only [cucD, Pi.add_apply, capU, capList, vsum_apply, List.map_map]
    rfl
  · rw [h2, cuEntryR_cast, s2]
    simp only [curD, vsum_apply, List.map_map]
    rfl

end

end NetSound
