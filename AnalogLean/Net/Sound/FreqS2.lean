import Mathlib
import AnalogLean.Net.Sound.Freq
import AnalogLean.Net.FreqS2Lemmas

/-!
# Soundness of the UGF checker, stage S2 (Meyer gate capacitance)

`checkUCert2 N R Sp G U s = true` gives, at every parameter point of the ranges, a DC solution
meeting the spec, unique near itself, with the gain and `MeetsUGF2` (the unity-gain frequency for
every admissible capacitance matrix, spec §13.10).

Layout (each piece the S2 counterpart of `Sound/Freq.lean`):
* `capCR_ok`: the checker's `(Cc, Cr)` are `capCc`/`capCr` of the leaf's tags;
* `capW2_encl`: an `ωC` entry with the radius remainder encloses `ω·C` for every `C` with
  `|C − Cc| ≤ Cr` (`0 ≤ ω ≤ ω_hi`);
* `sliceA2_jok`, `sliceOk2_sound`: a passing S2 slice meets `FreqLeafSem2` with that box;
* `checkULeaf2_sound`, `gain_ugf2_of_leaf` (with `capAdm_box`, `capAdm_nonempty`);
* `checkCoverUgf2_sound`, `checkUCert2_sound`.
-/

namespace NetSound

open NetCheck Net Matrix

variable {n r nx : ℕ}

/-! ## §13.10 The capacitance box -/

/-- The checker's `(Cc, Cr)` (exact rationals) are `capCc N regs`, `capCr N regs`, entry by
entry. -/
def CapOK2 (N : Netlist n r nx) (regs : List Region) (Cc Cr : List (List ℚ)) : Prop :=
  ∀ i k : Fin n, (((Cc.getD i.val []).getD k.val 0 : ℚ) : ℝ) = capCc N regs i k ∧
    (((Cr.getD i.val []).getD k.val 0 : ℚ) : ℝ) = capCr N regs i k

/-- Centre stamp value of a checker capacitor `(a, b, centre, radius)`. -/
noncomputable def svC (e : Node n r × Node n r × ℚ × ℚ) (i k : Fin n) : ℝ :=
  10 ^ 6 * (e.2.2.1 : ℝ) * (nodeW e.1 i - nodeW e.2.1 i) * (nodeW e.1 k - nodeW e.2.1 k)

/-- Radius stamp value of a checker capacitor. -/
noncomputable def rvC (e : Node n r × Node n r × ℚ × ℚ) (i k : Fin n) : ℝ :=
  10 ^ 6 * (e.2.2.2 : ℝ) * |nodeW e.1 i - nodeW e.2.1 i| * |nodeW e.1 k - nodeW e.2.1 k|

/-- Stamp value of an S1 capacitor `(a, b, c)` (as in `capM`). -/
noncomputable def sv1 (c : Node n r × Node n r × ℚ) (i k : Fin n) : ℝ :=
  10 ^ 6 * (c.2.2 : ℝ) * (nodeW c.1 i - nodeW c.2.1 i) * (nodeW c.1 k - nodeW c.2.1 k)

theorem lsum_apply (L : List (Matrix (Fin n) (Fin n) ℝ)) (i k : Fin n) :
    L.sum i k = (L.map fun M => M i k).sum := by
  induction L with
  | nil => simp
  | cons M L ih => simp [List.sum_cons, Matrix.add_apply, ih]

theorem sum_flatMap_map {α β : Type} (f : α → List β) (g : β → ℝ) :
    ∀ l : List α, ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum
  | [] => by simp
  | a :: l => by simp [List.flatMap_cons, List.sum_append, sum_flatMap_map f g l]

theorem capEntry_cast (caps : List (Node n r × Node n r × ℚ)) (i k : Fin n) :
    ((capEntry caps i.val k.val : ℚ) : ℝ) = (caps.map fun c => sv1 c i k).sum := by
  unfold capEntry
  rw [foldr_add_cast, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply, sv1]
  push_cast
  rw [nodeWI_cast, nodeWI_cast, nodeWI_cast, nodeWI_cast]
  ring

theorem natAbs_cast_real (x : ℤ) : (((x.natAbs : ℕ) : ℚ) : ℝ) = |(x : ℝ)| := by
  rw [Rat.cast_natCast, Nat.cast_natAbs, Int.cast_abs]

theorem capEntryR_cast (caps : List (Node n r × Node n r × ℚ × ℚ)) (i k : Fin n) :
    ((capEntryR caps i.val k.val : ℚ) : ℝ) = (caps.map fun e => rvC e i k).sum := by
  unfold capEntryR
  rw [foldr_add_cast, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply, rvC]
  rw [Rat.cast_mul, Rat.cast_mul, Nat.cast_mul, Rat.cast_mul, natAbs_cast_real, natAbs_cast_real]
  push_cast
  rw [nodeWI_cast, nodeWI_cast, nodeWI_cast, nodeWI_cast]
  ring

theorem stampM_zero' (a b : Node n r) : stampM a b 0 = 0 := by
  funext i k; simp [stampM]

theorem rstampM_zero (a b : Node n r) : rstampM a b 0 = 0 := by
  funext i k; simp [rstampM]

theorem meyerCtr_zero (ρ : Region) : meyerCtr ρ 0 = (0, 0, 0) := by
  cases ρ <;> simp [meyerCtr]

theorem meyerRad_zero (ρ : Region) : meyerRad ρ 0 = (0, 0, 0) := by
  cases ρ <;> simp [meyerRad]

theorem meyerX_cast (N : Netlist n r nx) (pol : Pol) (wl l : ℚ) :
    ((N.cox pol * (wl * l) * l : ℚ) : ℝ) = meyerX N pol wl l := by
  simp only [meyerX]; push_cast; ring

/-- One element: the checker's capacitors under tag `t` stamp the S1 capacitors plus the centre
stamps, and the radius stamps. -/
theorem elemCapsR_sum (N : Netlist n r nx) (e : Elem n r nx) (t : Region) (i k : Fin n) :
    ((elemCapsR N e t).map fun c => svC c i k).sum =
        ((elemCaps N e).map fun c => sv1 c i k).sum + ctrM N e t i k ∧
      ((elemCapsR N e t).map fun c => rvC c i k).sum = radM N e t i k := by
  cases e with
  | mos nm md pol d g s b wl l =>
    simp only [elemCapsR, elemCaps, ctrM, radM, ovCaps]
    by_cases hX : N.cox pol * (wl * l) * l = 0
    · have hX' : meyerX N pol wl l = 0 := by rw [← meyerX_cast, hX]; simp
      rw [if_pos hX, hX', meyerCtr_zero, meyerRad_zero]
      simp [svC, rvC, sv1, stampM_zero', rstampM_zero]
    · rw [if_neg hX, ← meyerX_cast]
      cases t <;>
        simp [meyerTab, svC, rvC, sv1, stampM, rstampM, meyerCtr, meyerRad, Matrix.add_apply] <;>
        push_cast <;> ring
  | res => simp [elemCapsR, elemCaps, ctrM, radM]
  | isrc => simp [elemCapsR, elemCaps, ctrM, radM]
  | cap nm a b c =>
    simp [elemCapsR, elemCaps, ctrM, radM, svC, rvC, sv1]

/-- All elements, the tags consumed as `expandTags` does. -/
theorem capsR_sum (N : Netlist n r nx) (i k : Fin n) :
    ∀ (es : List (Elem n r nx)) (ts : List Region),
      ((capsR N es ts).map fun c => svC c i k).sum =
          ((es.flatMap (elemCaps N)).map fun c => sv1 c i k).sum +
            ((es.zip (expandTags es ts)).map fun et => ctrM N et.1 et.2 i k).sum ∧
        ((capsR N es ts).map fun c => rvC c i k).sum =
          ((es.zip (expandTags es ts)).map fun et => radM N et.1 et.2 i k).sum
  | [], _ => by simp [capsR, expandTags]
  | e :: es, ts => by
    cases e with
    | mos nm md pol d g s b wl l =>
      obtain ⟨h1, h2⟩ := capsR_sum N i k es ts.tail
      obtain ⟨e1, e2⟩ := elemCapsR_sum N (.mos nm md pol d g s b wl l) (ts.headD .cutoff) i k
      simp only [capsR, expandTags, isMos, if_true, List.map_append, List.sum_append,
        List.flatMap_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [e1, e2, h1, h2]
      constructor <;> ring
    | res nm a b g =>
      obtain ⟨h1, h2⟩ := capsR_sum N i k es ts
      obtain ⟨e1, e2⟩ := elemCapsR_sum N (.res nm a b g) .cutoff i k
      simp only [capsR, expandTags, isMos, Bool.false_eq_true, if_false, List.map_append,
        List.sum_append, List.flatMap_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [e1, e2, h1, h2]
      constructor <;> ring
    | isrc nm a b v =>
      obtain ⟨h1, h2⟩ := capsR_sum N i k es ts
      obtain ⟨e1, e2⟩ := elemCapsR_sum N (.isrc nm a b v) .cutoff i k
      simp only [capsR, expandTags, isMos, Bool.false_eq_true, if_false, List.map_append,
        List.sum_append, List.flatMap_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [e1, e2, h1, h2]
      constructor <;> ring
    | cap nm a b c =>
      obtain ⟨h1, h2⟩ := capsR_sum N i k es ts
      obtain ⟨e1, e2⟩ := elemCapsR_sum N (.cap nm a b c) .cutoff i k
      simp only [capsR, expandTags, isMos, Bool.false_eq_true, if_false, List.map_append,
        List.sum_append, List.flatMap_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [e1, e2, h1, h2]
      constructor <;> ring

/-- **The checker's capacitance box is `capCc ± capCr`.** -/
theorem capCR_ok (N : Netlist n r nx) (regs : List Region) :
    CapOK2 N regs (capCR N regs).1 (capCR N regs).2 := by
  intro i k
  have h1 : ((capCR N regs).1.getD i.val []).getD k.val 0 =
      capEntry ((capsR N N.elems regs).map fun e => (e.1, e.2.1, e.2.2.1)) i.val k.val := by
    simp [capCR, List.getD_eq_getElem?_getD, i.isLt, k.isLt]
  have h2 : ((capCR N regs).2.getD i.val []).getD k.val 0 =
      capEntryR (capsR N N.elems regs) i.val k.val := by
    simp [capCR, List.getD_eq_getElem?_getD, i.isLt, k.isLt]
  obtain ⟨s1, s2⟩ := capsR_sum N i k N.elems regs
  refine ⟨?_, ?_⟩
  · rw [h1, capEntry_cast, List.map_map]
    have e : ((capsR N N.elems regs).map ((fun c => sv1 c i k) ∘ fun e => (e.1, e.2.1, e.2.2.1))) =
        (capsR N N.elems regs).map fun c => svC c i k := by
      apply List.map_congr_left; intro c _; rfl
    rw [e, s1]
    simp only [capCc, Matrix.add_apply, capM, capList, lsum_apply, List.map_map]
    rfl
  · rw [h2, capEntryR_cast, s2]
    simp only [capCr, lsum_apply, List.map_map]
    rfl

/-! ## §13.10 The `ωC` entries with the radius -/

/-- The S2 `ωC` entry form of `(c, cr)` (the checker's `W`). -/
def capW2 (Lt : ℕ) (wc wr c cr : ℚ) (wb : ℕ) : NetCheck.Form :=
  if cr = 0 then capW Lt wc wr c
  else ⟨(capW Lt wc wr c).c, (capW Lt wc wr c).a,
    (capW Lt wc wr c).r + ceilDiv ((wb : ℤ) * cr.num * NetCheck.D) (cr.den : ℤ)⟩

/-- `capW2` encloses `ω·x` for every `x` with `|x − c| ≤ cr`, when `0 ≤ ω ≤ wb`. -/
theorem capW2_encl (c cr wc wr : ℚ) (wb Lt : ℕ) {σ : ℕ → ℝ} {ω x : ℝ} (hwr : (0 : ℝ) < wr)
    (hσ : σ Lt = (ω - wc) / wr) (h1 : |σ Lt| ≤ 1) (hω0 : 0 ≤ ω) (hωb : ω ≤ wb)
    (hx : |x - c| ≤ cr) :
    Form.Encl (capW2 Lt wc wr c cr wb) σ (ω * x) ∧ Form.WF (Lt + 1) (capW2 Lt wc wr c cr wb) := by
  obtain ⟨hE, hW⟩ := capW_encl c wc wr Lt hwr hσ h1
  unfold capW2
  split_ifs with hcr
  · have : x = c := by
      rw [hcr] at hx; simp only [Rat.cast_zero] at hx
      have := abs_nonneg (x - c)
      have h0 : |x - (c : ℝ)| = 0 := le_antisymm hx this
      rw [abs_eq_zero, sub_eq_zero] at h0; exact h0
    rw [this]
    exact ⟨hE, hW⟩
  · refine ⟨?_, hW⟩
    unfold Form.Encl at hE ⊢
    simp only
    rw [ofFx_add]
    have hcr0 : (0 : ℝ) ≤ cr := (abs_nonneg _).trans hx
    have hden : (0 : ℤ) < (cr.den : ℤ) := by exact_mod_cast cr.den_pos
    have hceil := NetSound.div_le_ceilDiv ((wb : ℤ) * cr.num * NetCheck.D) hden
    have hcrv : (cr : ℝ) = (cr.num : ℝ) / (cr.den : ℝ) := by rw [Rat.cast_def]
    have hwbcr : (wb : ℝ) * cr ≤ ofFx (ceilDiv ((wb : ℤ) * cr.num * NetCheck.D) (cr.den : ℤ)) := by
      rw [ofFx]
      rw [le_div_iff₀ (by norm_num)]
      refine le_trans (le_of_eq ?_) hceil
      rw [hcrv]; push_cast; rw [D_cast]; ring
    have hdev : |ω * x - ω * c| ≤ (wb : ℝ) * cr := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hω0]
      exact mul_le_mul hωb hx (abs_nonneg _) (by positivity)
    calc |ω * x - (ofFx (capW Lt wc wr c).c + lin (capW Lt wc wr c).a σ / 10 ^ 12)|
        ≤ |ω * x - ω * c| + |ω * c - (ofFx (capW Lt wc wr c).c +
            lin (capW Lt wc wr c).a σ / 10 ^ 12)| := abs_sub_le _ _ _
      _ ≤ (wb : ℝ) * cr + ofFx (capW Lt wc wr c).r := add_le_add hdev hE
      _ ≤ _ := by linarith

/-! ## §13.4 The S2 slice system encloses the block matrix of any `C` in the box -/

/-- A real matrix read at natural indices (`0` outside). -/
noncomputable def matN (Cm : Matrix (Fin n) (Fin n) ℝ) (i k : ℕ) : ℝ :=
  if h : i < n ∧ k < n then Cm ⟨i, h.1⟩ ⟨k, h.2⟩ else 0

/-- The S2 `ωC` entries of one `(i, k)`, with their values `±ω·Cm i k`. -/
noncomputable def capEnt2 (n Lt : ℕ) (Cc Cr : List (List ℚ)) (wc wr : ℚ) (wb : ℕ) (ω : ℝ)
    (Cm : Matrix (Fin n) (Fin n) ℝ) (i k : ℕ) : List (ℕ × ℕ × NetCheck.Form × ℝ) :=
  let c := (Cc.getD i []).getD k 0
  let cr := (Cr.getD i []).getD k 0
  if c = 0 ∧ cr = 0 then []
  else [(n + i, k, capW2 Lt wc wr c cr wb, ω * matN Cm i k),
    (i, n + k, (capW2 Lt wc wr c cr wb).neg, -(ω * matN Cm i k))]

theorem capEnt2_map (n Lt : ℕ) (Cc Cr : List (List ℚ)) (wc wr : ℚ) (wb : ℕ) (ω : ℝ)
    (Cm : Matrix (Fin n) (Fin n) ℝ) :
    ((List.range n).flatMap fun i => (List.range n).flatMap fun k =>
        capEnt2 n Lt Cc Cr wc wr wb ω Cm i k).map (fun e => (e.1, e.2.1, e.2.2.1)) =
      capEntries2 n Lt Cc Cr wc wr wb := by
  simp only [capEntries2, List.map_flatMap]
  congr 1; funext i; congr 1; funext k
  unfold capEnt2 capW2 capW
  dsimp only
  split_ifs <;> rfl

theorem capEnt2_val (n Lt : ℕ) (Cc Cr : List (List ℚ)) (wc wr : ℚ) (wb : ℕ) (ω : ℝ)
    (Cm : Matrix (Fin n) (Fin n) ℝ) (i k a b : ℕ)
    (hz : (Cc.getD i []).getD k 0 = 0 ∧ (Cr.getD i []).getD k 0 = 0 → matN Cm i k = 0) :
    ((capEnt2 n Lt Cc Cr wc wr wb ω Cm i k).map
        (fun e => if e.1 = a ∧ e.2.1 = b then e.2.2.2 else 0)).sum =
      (if n + i = a ∧ k = b then ω * matN Cm i k else 0) +
        (if i = a ∧ n + k = b then -(ω * matN Cm i k) else 0) := by
  unfold capEnt2
  dsimp only
  by_cases hc : (Cc.getD i []).getD k 0 = 0 ∧ (Cr.getD i []).getD k 0 = 0
  · rw [if_pos hc, hz hc]; simp
  · rw [if_neg hc]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem matN_fin (Cm : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) : matN Cm i.val k.val = Cm i k := by
  simp [matN, i.isLt, k.isLt]

/-- **`sliceA2` encloses `blkF J' Cm ω`** for every `Cm` in the box `Cc ± Cr`. -/
theorem sliceA2_jok {Lt : ℕ} {σ' σ'' : ℕ → ℝ} {M : List (ℕ × ℕ × NetCheck.Form)}
    {Mv : Matrix (Fin n) (Fin n) ℝ} (hJ : JOK Lt σ' M Mv) {Cc Cr : List (List ℚ)}
    {Ccr Crr Cm : Matrix (Fin n) (Fin n) ℝ}
    (hCc : ∀ i k : Fin n, (((Cc.getD i.val []).getD k.val 0 : ℚ) : ℝ) = Ccr i k)
    (hCr : ∀ i k : Fin n, (((Cr.getD i.val []).getD k.val 0 : ℚ) : ℝ) = Crr i k)
    (hbox : InCapBox Ccr Crr Cm) (wa wb : ℕ) (hab : wa < wb) (ω : ℝ)
    (hag : ∀ i < Lt, σ'' i = σ' i)
    (hε : σ'' Lt = (ω - (((((wa + wb : ℕ) : ℚ) / 2 : ℚ)) : ℝ)) / (((((wb - wa : ℕ) : ℚ) / 2 : ℚ)) : ℝ))
    (h1 : |σ'' Lt| ≤ 1) :
    JOK (n := n + n) (Lt + 1) σ'' (sliceA2 n Lt M Cc Cr wa wb) (blkF Mv Cm ω) := by
  obtain ⟨ent, hmap, hent, hsum⟩ := hJ
  set wc : ℚ := ((wa + wb : ℕ) : ℚ) / 2
  set wr : ℚ := ((wb - wa : ℕ) : ℚ) / 2
  have hwr : (0 : ℝ) < (wr : ℝ) := by
    simp only [wr]; push_cast
    have : (wa : ℝ) < wb := by exact_mod_cast hab
    rw [Nat.cast_sub hab.le]; linarith
  -- `ω ∈ [wa, wb]`
  have hωr : (wa : ℝ) ≤ ω ∧ ω ≤ wb := by
    rw [hε, abs_le, le_div_iff₀ hwr, div_le_iff₀ hwr] at h1
    simp only [wc, wr] at h1; push_cast at h1; rw [Nat.cast_sub hab.le] at h1
    constructor <;> linarith [h1.1, h1.2]
  have hω0 : 0 ≤ ω := le_trans (Nat.cast_nonneg wa) hωr.1
  -- the box at natural indices
  have hboxN : ∀ i < n, ∀ k < n, |matN Cm i k - (((Cc.getD i []).getD k 0 : ℚ) : ℝ)| ≤
      (((Cr.getD i []).getD k 0 : ℚ) : ℝ) := fun i hi k hk => by
    have := hbox ⟨i, hi⟩ ⟨k, hk⟩
    rw [matN_fin Cm ⟨i, hi⟩ ⟨k, hk⟩, hCc ⟨i, hi⟩ ⟨k, hk⟩, hCr ⟨i, hi⟩ ⟨k, hk⟩]
    exact this
  have hzN : ∀ i < n, ∀ k < n, (Cc.getD i []).getD k 0 = 0 ∧ (Cr.getD i []).getD k 0 = 0 →
      matN Cm i k = 0 := fun i hi k hk hc => by
    have h := hboxN i hi k hk
    rw [hc.1, hc.2] at h
    simp only [Rat.cast_zero, sub_zero] at h
    exact abs_nonpos_iff.mp h
  let e1 := ent.map fun e => (e.1, e.2.1, lift1 e.2.2.1 (Lt + 1), e.2.2.2)
  let e2 := ent.map fun e => (n + e.1, n + e.2.1, lift1 e.2.2.1 (Lt + 1), e.2.2.2)
  let e3 := (List.range n).flatMap fun i => (List.range n).flatMap fun k =>
    capEnt2 n Lt Cc Cr wc wr wb ω Cm i k
  refine ⟨e1 ++ e2 ++ e3, ?_, ?_, ?_⟩
  · simp only [sliceA2, List.map_append, e1, e2, e3, List.map_map, ← hmap]
    rw [capEnt2_map]
    rfl
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
        obtain ⟨hi, hk, hE, hW⟩ := hent e0 he0
        exact ⟨by simp only; omega, by simp only; omega, lift1_encl hE hW hag⟩
      · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
        obtain ⟨hi, hk, hE, hW⟩ := hent e0 he0
        exact ⟨by simp only; omega, by simp only; omega, lift1_encl hE hW hag⟩
    · obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp he
      obtain ⟨k, hk, he⟩ := List.mem_flatMap.mp he
      have hi := List.mem_range.mp hi
      have hk := List.mem_range.mp hk
      unfold capEnt2 at he
      simp only at he
      split_ifs at he with hc
      · simp at he
      · have hW := capW2_encl ((Cc.getD i []).getD k 0) ((Cr.getD i []).getD k 0) wc wr wb Lt
          hwr hε h1 hω0 hωr.2 (hboxN i hi k hk)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨by simp only; omega, by simp only; omega, hW⟩
        · exact ⟨by simp only; omega, by simp only; omega, Form.neg_encl hW.1, Form.neg_wf hW.2⟩
  · intro I K
    have hz : ∀ (P : ℕ × ℕ × NetCheck.Form × ℝ → Prop) [DecidablePred P],
        (∀ e ∈ ent, ¬ P e) → (ent.map fun e => if P e then e.2.2.2 else 0).sum = 0 := by
      intro P _ hP
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      simp [hP e he]
    have hsplit : ∀ a b : ℕ,
        ((e1 ++ e2 ++ e3).map fun e => if e.1 = a ∧ e.2.1 = b then e.2.2.2 else 0).sum =
          (ent.map fun e => if e.1 = a ∧ e.2.1 = b then e.2.2.2 else 0).sum +
          (ent.map fun e => if n + e.1 = a ∧ n + e.2.1 = b then e.2.2.2 else 0).sum +
          ((List.range n).map fun i => ((List.range n).map fun k =>
            (if n + i = a ∧ k = b then ω * matN Cm i k else 0) +
            (if i = a ∧ n + k = b then -(ω * matN Cm i k) else 0)).sum).sum := by
      intro a b
      simp only [List.map_append, List.sum_append, e1, e2, e3, List.map_map]
      congr 1
      refine sum_flatMap_range_eq _ _ _ n fun i hi => ?_
      refine sum_flatMap_range_eq _ _ _ n fun k hk => ?_
      exact capEnt2_val n Lt Cc Cr wc wr wb ω Cm i k a b (hzN i hi k hk)
    rw [hsplit]
    induction I using Fin.addCases with
    | left i =>
      induction K using Fin.addCases with
      | left k =>
        simp only [Fin.val_castAdd]
        rw [blkF_ll, hz (fun e => n + e.1 = i.val ∧ n + e.2.1 = k.val) (fun e _ h => by omega),
          sum2_zero _ (fun i' _ k' _ => by
            rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]), hsum i k]
        ring
      | right k =>
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        rw [blkF_lr, hz (fun e => e.1 = i.val ∧ e.2.1 = n + k.val) (fun e he h => by
            have := (hent e he).2.1; omega),
          hz (fun e => n + e.1 = i.val ∧ n + e.2.1 = n + k.val) (fun e _ h => by omega),
          sum2_single _ i.val k.val i.isLt k.isLt (-(ω * matN Cm i.val k.val))
            (fun i' _ k' _ => by
              rw [ite_eq_right (by omega)]
              by_cases h : i' = i.val ∧ k' = k.val
              · obtain ⟨rfl, rfl⟩ := h; rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩]; ring
              · rw [ite_eq_right (by omega), ite_eq_right h]; ring),
          matN_fin]
        ring
    | right i =>
      induction K using Fin.addCases with
      | left k =>
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        rw [blkF_rl, hz (fun e => e.1 = n + i.val ∧ e.2.1 = k.val) (fun e he h => by
            have := (hent e he).1; omega),
          hz (fun e => n + e.1 = n + i.val ∧ n + e.2.1 = k.val) (fun e _ h => by omega),
          sum2_single _ i.val k.val i.isLt k.isLt (ω * matN Cm i.val k.val)
            (fun i' _ k' _ => by
              rw [ite_eq_right (show ¬(i' = n + i.val ∧ n + k' = k.val) by omega)]
              by_cases h : i' = i.val ∧ k' = k.val
              · obtain ⟨rfl, rfl⟩ := h; rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩]; ring
              · rw [ite_eq_right (by omega), ite_eq_right h]; ring),
          matN_fin]
        ring
      | right k =>
        simp only [Fin.val_natAdd]
        rw [blkF_rr, hz (fun e => e.1 = n + i.val ∧ e.2.1 = n + k.val) (fun e he h => by
            have := (hent e he).1; omega),
          sum2_zero _ (fun i' _ k' _ => by
            rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero])]
        have hsh : (ent.map fun e => if n + e.1 = n + i.val ∧ n + e.2.1 = n + k.val then e.2.2.2
            else 0) = (ent.map fun e => if e.1 = i.val ∧ e.2.1 = k.val then e.2.2.2 else 0) := by
          apply List.map_congr_left
          intro e _
          congr 1
          apply propext; omega
        rw [hsh, hsum i k]
        ring

/-! ## One slice, S2 -/

/-- The checker's data of one S2 slice. -/
def sliceData2 (n Lt : ℕ) (M : List (ℕ × ℕ × NetCheck.Form)) (r : List (ℕ × NetCheck.Form))
    (Cc Cr : List (List ℚ)) (wa wb : ℕ) : GainData :=
  let m := n + n
  let A := sliceA2 n Lt M Cc Cr wa wb
  let b := sliceB Lt r
  match gaussJordan m (centreMat m A) with
  | none => ⟨[], [], []⟩
  | some K =>
    let x := xTilde m K b
    match tubeU m (boundBOf m (Lt + 1) K A) (gainRg m (Lt + 1) ⟨K, x, []⟩ A b) with
    | none => ⟨K, x, []⟩
    | some u => ⟨K, x, u⟩

/-- The real slice certificate of the checker's S2 data. -/
noncomputable def sliceCert2 (n Lt : ℕ) (M : List (ℕ × ℕ × NetCheck.Form))
    (r : List (ℕ × NetCheck.Form)) (Cc Cr : List (List ℚ)) (wa wb : ℕ) : FreqCert n :=
  let gd := sliceData2 n Lt M r Cc Cr wa wb
  { C := (GainCert.ofData (n := n + n) gd).C, xt := (GainCert.ofData (n := n + n) gd).xt,
    w := (GainCert.ofData (n := n + n) gd).w, q := 9 / 10, lo := wa, hi := wb }

theorem sliceOk2_spec {n Lt o : ℕ} {σ : ℤ} {M : List (ℕ × ℕ × NetCheck.Form)}
    {r : List (ℕ × NetCheck.Form)} {Cc Cr : List (List ℚ)} {wa wb : ℕ}
    (h : sliceOk2 n Lt o σ M r Cc Cr wa wb = true) :
    let gd := sliceData2 n Lt M r Cc Cr wa wb
    let A := sliceA2 n Lt M Cc Cr wa wb
    gd.w.length = n + n ∧ (∀ i < n + n, 0 < gd.w.getD i 0) ∧
      gainRowsOk (n + n) (boundBOf (n + n) (Lt + 1) gd.C A)
        (gainRg (n + n) (Lt + 1) gd A (sliceB Lt r)) gd.w = true ∧
      ugfOk n o σ gd.x gd.w = true := by
  intro gd A
  simp only [sliceOk2] at h
  simp only [gd, sliceData2]
  split at h
  · exact absurd h (by simp)
  · rename_i K hK
    rw [hK]
    simp only
    split at h
    · exact absurd h (by simp)
    · rename_i u hu
      rw [hu]
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hl, hpos⟩, hrows⟩, hugf⟩ := h
      refine ⟨hl, fun i hi => ?_, hrows, hugf⟩
      have hi' : i < u.length := hl ▸ hi
      rw [List.getD_eq_getElem _ _ hi']
      exact hpos _ (List.getElem_mem hi')

/-- **S2 slice soundness.** A passing S2 slice `[wa, wb]` with the checker's `(Cc, Cr)` equal to
`(Ccr, Crr)` meets `FreqLeafSem2` with the box `Ccr ± Crr`. -/
theorem sliceOk2_sound {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData}
    (hL : LeafOK N B L) {dev : String} {g : Fin n} (hb : N.brkGate dev = some g)
    {Cc Cr : List (List ℚ)} {Ccr Crr : Matrix (Fin n) (Fin n) ℝ}
    (hCc : ∀ i k : Fin n, (((Cc.getD i.val []).getD k.val 0 : ℚ) : ℝ) = Ccr i k)
    (hCr : ∀ i k : Fin n, (((Cr.getD i.val []).getD k.val 0 : ℚ) : ℝ) = Crr i k)
    {wa wb : ℕ} (hab : wa < wb)
    (h : sliceOk2 n (tubeLt N) g.val (-1) (brkJac N dev g.val B L) (brkR N dev g.val B L) Cc Cr
      wa wb = true) :
    FreqLeafSem2 N dev (ibox (7 + nx) B).toBox (leafCert N B L)
      (sliceCert2 n (tubeLt N) (brkJac N dev g.val B L) (brkR N dev g.val B L) Cc Cr wa wb)
      Ccr Crr := by
  set Lt := tubeLt N
  set M := brkJac N dev g.val B L
  set R := brkR N dev g.val B L
  set gd := sliceData2 n Lt M R Cc Cr wa wb with hgd
  set A := sliceA2 n Lt M Cc Cr wa wb
  obtain ⟨hwl, hwp, hrows, hugf⟩ := sliceOk2_spec h
  have hrow := gainRowsOk_spec hrows
  obtain ⟨hBq, hself⟩ := gainRows_sound (n := n + n) (Lt + 1) gd A _ hwl hrow
  refine ⟨gainW_pos (n := n + n) gd hwp, by show (9 / 10 : ℝ) < 1; norm_num,
    bmOf (n + n) (Lt + 1) gd.C A, rOf (gainRg (n + n) (Lt + 1) gd A (sliceB Lt R)), hBq, hself,
    g, hb, ?_, ?_⟩
  · have hu0 : 0 ≤ gd.w.getD g.val 0 := (hwp g.val (by omega)).le
    have hu1 : 0 ≤ gd.w.getD (n + g.val) 0 := (hwp (n + g.val) (by omega)).le
    have := ugfOk_sound hu0 hu1 hugf
    simp only [sliceCert2, GainCert.ofData, reIx, imIx, Fin.val_castAdd, Fin.val_natAdd]
    exact this
  · intro p hp y hy ω hlo hhi Cm hCm
    obtain ⟨σ', hσ', -, hJ, hP⟩ := brkJac_encl hL hp hy dev g
    have hRk := extR_ok hP (Fin.last nx) (lamExt_breakAt_last N dev)
    set wc : ℚ := ((wa + wb : ℕ) : ℚ) / 2
    set wr : ℚ := ((wb - wa : ℕ) : ℚ) / 2
    have hlo' : (wa : ℝ) ≤ ω := by simpa [sliceCert2] using hlo
    have hhi' : ω ≤ (wb : ℝ) := by simpa [sliceCert2] using hhi
    have hwr : (0 : ℝ) < (wr : ℝ) := by
      simp only [wr]; push_cast
      have : (wa : ℝ) < wb := by exact_mod_cast hab
      rw [Nat.cast_sub hab.le]; linarith
    set ε : ℝ := (ω - (wc : ℝ)) / (wr : ℝ)
    have hε1 : |ε| ≤ 1 := by
      rw [abs_le, le_div_iff₀ hwr, div_le_iff₀ hwr]
      simp only [wc, wr]; push_cast; rw [Nat.cast_sub hab.le]
      constructor <;> linarith
    set σ'' := Function.update σ' Lt ε
    have hσ'' : Val σ'' := by
      intro i
      by_cases hi : i = Lt
      · subst hi; simp [σ'', hε1]
      · simp [σ'', hi, hσ' i]
    have hag : ∀ i < Lt, σ'' i = σ' i := fun i hi => by simp [σ'', hi.ne]
    have hσL : σ'' Lt = ε := Function.update_self Lt ε σ'
    have hJA := sliceA2_jok hJ hCc hCr hCm wa wb hab ω hag hσL (by rw [hσL]; exact hε1)
    have hRB := sliceB_rok hRk hag
    refine ⟨fun i k => ?_, fun i => ?_⟩
    · exact bm_bound (n := n + n) hσ'' gd hJA i k
    · exact gainRg_sound (n := n + n) hσ'' gd hJA hRB i

/-! ## The slice list, S2 -/

theorem slicesPass2_all {n Lt o : ℕ} {σ : ℤ} {M : List (ℕ × ℕ × NetCheck.Form)}
    {r : List (ℕ × NetCheck.Form)} {Cc Cr : List (List ℚ)} :
    ∀ (p : ℕ) (ws : List ℕ), slicesPass2 n Lt o σ M r Cc Cr p ws = true →
      ∀ pr ∈ slicePairs p ws, sliceOk2 n Lt o σ M r Cc Cr pr.1 pr.2 = true
  | _, [], _, pr, hpr => by simp [slicePairs] at hpr
  | p, w :: ws, h, pr, hpr => by
    simp only [slicesPass2, Bool.and_eq_true] at h
    simp only [slicePairs, List.mem_cons] at hpr
    rcases hpr with rfl | hpr
    · exact h.1
    · exact slicesPass2_all w ws h.2 pr hpr

/-! ## The leaf, S2 -/

/-- **S2 UGF leaf soundness**: the DC and gain contracts and S2 slice contracts with the box
`capCc ± capCr` of the leaf's tags. -/
theorem checkULeaf2_sound {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {Sp : Spec n}
    {G : GainSpec n} {U : UgfSpec} {gd : GainData} {ws : List ℕ} {dev : String}
    (hk : G.kind = .loop dev) (hinv : G.inverting = false)
    (h : checkULeaf2 N B L Sp G U gd ws = true) :
    LeafSem N Sp (ibox (7 + nx) B).toBox (leafCert N B L) ∧
      GainLeafSem N G (ibox (7 + nx) B).toBox (leafCert N B L) (GainCert.ofData gd) ∧
      ∃ (S : List (FreqCert n)) (ωe : ℝ),
        (∀ Fc ∈ S, FreqLeafSem2 N dev (ibox (7 + nx) B).toBox (leafCert N B L) Fc
          (capCc N L.regions) (capCr N L.regions)) ∧
        SliceChain 0 (S.map fun Fc => (Fc.lo, Fc.hi)) ωe ∧
        2 * (3.1416 : ℝ) * (U.f : ℝ) ≤ ωe := by
  simp only [checkULeaf2, checkUgfLeaf2, Bool.and_eq_true] at h
  obtain ⟨hg, hsl, hpass⟩ := h
  obtain ⟨hdc, hgain⟩ := checkGLeaf_sound hg
  have hst : structureOk N B L Sp = true := by
    simp only [checkGLeaf, checkLeaf, Bool.and_eq_true] at hg; exact hg.1.1
  have hL := LeafOK.of_structureOk hst
  have hspec : gainSpecOk N G = true := by
    simp only [checkGLeaf, checkGainLeaf, Bool.and_eq_true] at hg
    exact (gainStructureOk_spec hg.2.1.1).2.2
  obtain ⟨g, hb⟩ := gainSpecOk_loop hk hspec
  have hM : gainM N G B L = brkJac N dev g.val B L := by simp only [gainM, hk, hb]
  have hR : gainR N G B L = brkR N dev g.val B L := by simp only [gainR, hk, hb]
  have hO : gainOut N G = g.val := by simp only [gainOut, hk, hb]
  have hS : gainSg G = -1 := by simp [gainSg, hk, NetCheck.gainSign, hinv]
  rw [hM, hR, hO, hS] at hpass
  obtain ⟨w, ws', rfl, hrise, hend⟩ := slicesOk_spec hsl
  set Lt := tubeLt N
  have hCR := capCR_ok N L.regions
  refine ⟨hdc, hgain, (slicePairs 0 (w :: ws')).map (fun pr =>
      sliceCert2 n Lt (brkJac N dev g.val B L) (brkR N dev g.val B L)
        (capCR N L.regions).1 (capCR N L.regions).2 pr.1 pr.2),
    _, ?_, ?_, hend⟩
  · intro Fc hFc
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hFc
    exact sliceOk2_sound hL hb (fun i k => (hCR i k).1) (fun i k => (hCR i k).2)
      (risingFrom_lt 0 _ hrise pr hpr) (slicesPass2_all 0 _ hpass pr hpr)
  · rw [List.map_map]
    have := slicePairs_chain 0 w ws' _ (le_refl _)
    simpa [Function.comp_def, sliceCert2] using this

/-! ## The tree, the cover and the final theorems, S2 -/

theorem checkUTree2_allLeaves (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n) (U : UgfSpec) :
    ∀ (k : ℕ) (t : UTree) (B : NetCheck.Box), checkUTree2 N Sp G U k t B = true →
      B.length = 7 + nx →
      UTree.AllLeaves (fun IB d g ws => checkULeaf2 N (boxOf IB) d Sp G U g ws = true) t
        (ibox (7 + nx) B)
  | _, .leaf d g ws, B, h, hl => by
    simp only [UTree.AllLeaves, boxOf_ibox hl]
    simpa [checkUTree2] using h
  | 0, .split _ _ _ _, _, h, _ => by simp [checkUTree2] at h
  | k + 1, .split dim cut lo hi, B, h, hl => by
    simp only [checkUTree2, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    refine ⟨hl ▸ hd, ?_, ?_⟩
    · rw [← ibox_lowerBox B dim cut hd]
      exact checkUTree2_allLeaves N Sp G U k lo _ hlo (by rw [lowerBox_length, hl])
    · rw [← ibox_upperBox B dim cut hd]
      exact checkUTree2_allLeaves N Sp G U k hi _ hhi (by rw [upperBox_length, hl])

/-- One leaf: the DC solution of `gain_of_leaf` also meets the S2 UGF spec. -/
theorem gain_ugf2_of_leaf (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n) (dev : String)
    (B : Box (7 + nx)) (L : LeafCert n nx) (Gc : GainCert n) (h : LeafSem N Sp B L)
    (hg : GainLeafSem N G B L Gc) (S : List (FreqCert n))
    (hS : ∀ Fc ∈ S, FreqLeafSem2 N dev B L Fc (capCc N L.regs) (capCr N L.regs))
    (ωe f : ℝ) (hf : 0 < f) (hchain : SliceChain 0 (S.map fun Fc => (Fc.lo, Fc.hi)) ωe)
    (hend : 2 * (3.1416 : ℝ) * f ≤ ωe) (hX : ∀ e ∈ N.elems, XNonneg N e) (p : Params nx)
    (hp : B.Mem p.toVec) :
    ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ ((Sp.rad i : ℚ) : ℝ)) → v' = v) ∧
      MeetsGain N G p v ∧ MeetsUGF2 N p v dev f := by
  obtain ⟨y, hy, hsol, hin, huniq⟩ := leaf_unique_in_tube N Sp B L h p hp
  obtain ⟨-, -, -, -, hrad, Bm, ρ, -, -, hall⟩ := h
  have hty := (hall p hp).2 y hy
  refine ⟨L.centre N.T0 p + y, hsol, hty.2.1, fun v' hv' hnear => ?_,
    meetsGain_of_leaf N G B L Gc hg p hp y hy hty.1,
    meetsUGF2_of_slices N dev B L (capCc N L.regs) (capCr N L.regs) S hS ωe f hf hchain hend p hp
      y hy hty.1 (fun C hC => capAdm_box N p L.regs _ hty.1 C hC)
      (capAdm_nonempty N p _ hX)⟩
  have hy' : v' - L.centre N.T0 p ∈ tube L.w := by
    refine mem_tube_of_near L.w y (v' - L.centre N.T0 p) L.η hin fun i => ?_
    have := hnear i
    simp only [Pi.add_apply] at this
    simp only [Pi.sub_apply]
    calc |v' i - L.centre N.T0 p i - y i| = |v' i - (L.centre N.T0 p i + y i)| := by ring_nf
      _ ≤ ((Sp.rad i : ℚ) : ℝ) := this
      _ ≤ L.η * L.w i := hrad i
  have := huniq _ hy' (by simpa using hv')
  rw [← this]; simp

theorem ugfStructureOk2_spec {N : Netlist n r nx} {G : GainSpec n} {U : UgfSpec}
    (h : ugfStructureOk2 N G U = true) :
    G.inverting = false ∧ (0 : ℝ) < (U.f : ℝ) ∧ 0 ≤ N.coxN ∧ 0 ≤ N.coxP := by
  simp only [ugfStructureOk2, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, hn⟩, hp⟩ := h
  obtain ⟨hinv, hf⟩ := ugfStructureOk_spec h1
  exact ⟨hinv, hf, hn, hp⟩

/-- With `cox ≥ 0` and the leaf's MOS checks (`W/L > 0`, `L > 0`), every scale `X ≥ 0`. -/
theorem xNonneg_of_leaf {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} (hL : LeafOK N B L)
    (hn : 0 ≤ N.coxN) (hp : 0 ≤ N.coxP) : ∀ e ∈ N.elems, XNonneg N e := by
  intro e he
  cases e with
  | mos nm md pol d g s b wl l =>
    have hM : (⟨nm, pol, d, g, s, b, wl, l⟩ : Mos n r) ∈ N.mosList :=
      List.mem_filterMap.2 ⟨_, he, rfl⟩
    obtain ⟨hl, hwl, -⟩ := mosOk_spec (hL.mosOk hM)
    have hc : (0 : ℝ) ≤ (N.cox pol : ℝ) := by
      cases pol
      · simp only [Netlist.cox]; exact_mod_cast hn
      · simp only [Netlist.cox]; exact_mod_cast hp
    have hwl' : (0 : ℝ) < (wl : ℝ) := by exact_mod_cast Rat.num_pos.1 hwl
    have hl' : (0 : ℝ) < (l : ℝ) := by exact_mod_cast Rat.num_pos.1 hl
    show 0 ≤ meyerX N pol wl l
    unfold meyerX
    exact mul_nonneg (mul_nonneg (mul_nonneg hc hwl'.le) hl'.le) hl'.le
  | res => trivial
  | isrc => trivial
  | cap => trivial

theorem checkULeaf2_leafOK {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {Sp : Spec n}
    {G : GainSpec n} {U : UgfSpec} {gd : GainData} {ws : List ℕ}
    (h : checkULeaf2 N B L Sp G U gd ws = true) : LeafOK N B L := by
  simp only [checkULeaf2, checkGLeaf, checkLeaf, Bool.and_eq_true] at h
  exact LeafOK.of_structureOk h.1.1.1

/-- **The S2 UGF checker is sound** (cover form). -/
theorem checkCoverUgf2_sound (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (G : GainSpec n)
    (U : UgfSpec) (dev : String) (hk : G.kind = .loop dev)
    (t : UTree) (h : checkCoverUgf2 N R Sp G U t = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGain N G p v ∧ MeetsUGF2 N p v dev (U.f : ℝ) := by
  simp only [checkCoverUgf2, Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, hst⟩, hR⟩, ht⟩ := h
  obtain ⟨hinv, hf, hn, hcp⟩ := ugfStructureOk2_spec hst
  refine ⟨exists_in_of_rangesOk hR, fun p hp => ?_⟩
  obtain ⟨IB, d, g, ws, hc, hmem⟩ := UTree.cover _ t _
    (checkUTree2_allLeaves N Sp G U _ t _ ht (rootBox_length hR)) p.toVec (rootBox_mem hR p hp)
  have hX := xNonneg_of_leaf (checkULeaf2_leafOK hc) hn hcp
  obtain ⟨hL, hG, S, ωe, hS, hch, hend⟩ := checkULeaf2_sound hk hinv hc
  rw [ibox_boxOf] at hL hG hS
  exact gain_ugf2_of_leaf N Sp G dev IB.toBox _ _ hL hG S hS ωe _ hf hch hend hX p hmem

/-- **The S2 UGF checker is sound** (certificate text `NC4`). -/
theorem checkUCert2_sound (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (G : GainSpec n)
    (U : UgfSpec) (dev : String) (hk : G.kind = .loop dev)
    (s : String) (h : checkUCert2 N R Sp G U s = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGain N G p v ∧ MeetsUGF2 N p v dev (U.f : ℝ) := by
  unfold checkUCert2 at h
  split at h
  · exact checkCoverUgf2_sound N R Sp G U dev hk _ h
  · exact absurd h (by simp)

end NetSound
