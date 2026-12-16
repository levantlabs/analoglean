import Mathlib
import AnalogLean.Net.Sound.Jacobian
import AnalogLean.Net.Sound.Matrix
import AnalogLean.Net.Sound.Cover

/-!
# Soundness of the leaf check (spec §4.3, §6)

`checkLeaf N B L Sp = true` implies the leaf contract `Net.LeafSem` for the leaf's integer box
`ibox (7 + nx) B` and the certificate `leafCert N B L`. One lemma per stage of `checkLeaf`:

| `LeafSem` field | stage | lemma |
|---|---|---|
| `0 < w i` | `wPosOk`, `shapeOk` | `LeafOK.w_pos` |
| `q < 1`, `0 ≤ η` | constants `9/10`, `1/10` | (`norm_num`) |
| `0 ≤ rad i` | `claimShapeOk` | `claimShapeOk_rad` |
| `rad i ≤ η·w i` | `radiusAt` | `radiusAt_sound` |
| `(B·w)_i ≤ q·w_i` | `contractionAt` | `contractionAt_sound` |
| `ρ_i + (B·w)_i ≤ (1 − η)·w_i` | `selfMapAt` | `selfMapAt_sound` |
| `|(C·residual(c))_i| ≤ ρ_i` | `residualRho` | `residualRhoOf_sound`, guards at `y = 0` |
| guards on the tube | `guardsOk` | `guards_of_guardsOk` |
| windows on the tube | `windowAt` | `windowAt_sound` |
| headroom on the tube | `specsOk` | `headroom_of_specsOk` |
| `|δ_ik − (C·J)_ik| ≤ B_ik` | `boundBOf` | `boundBOf_sound` |

The two enclosure facts of the circuit forms (the `J` entries enclose the Jacobian of the tagged
residual on the tube, the `F` entries the tagged residual at the centre) are collected as
`LeafPasses`; `forms_encl` (`Sound/Jacobian.lean`, `Sound/Assembly.lean`) proves them from the
structure stage (`leafPasses_of_leafOK`). With them, `checkLeaf_sound` and the final theorem
`checkCover_sound` have no hypothesis beyond the checker's verdict.
-/

namespace NetSound

open NetCheck Net

variable {n r nx : ℕ}

/-! ## List lemmas -/

theorem getD_eq_of_lt {α : Type} {l : List α} {i : ℕ} (d1 d2 : α) (h : i < l.length) :
    l.getD i d1 = l.getD i d2 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem nodeForms_length {α : Type} (ar : Ar α) (rads : List ℤ) (extra : ℕ → List ℤ) :
    ∀ (k : ℕ) (cs : List ℤ) (rows : List (List ℤ)),
      (nodeForms ar rads extra k cs rows).length = min cs.length rows.length
  | _, [], _ => by simp [nodeForms]
  | _, _ :: _, [] => by simp [nodeForms]
  | k, c :: cs, row :: rows => by
    simp [nodeForms, nodeForms_length ar rads extra (k + 1) cs rows, Nat.succ_min_succ]

theorem specsAll_mem (ex : List String) (dm mg : ℤ) (f : Mos n r → NetCheck.Form × NetCheck.Form) :
    ∀ ms : List (Mos n r), specsAll ex dm mg ms (ms.map f) = true →
      ∀ M ∈ ms, specAt ex dm mg M (f M) = true
  | [], _ => by simp
  | M :: ms, h => by
    simp only [List.map_cons, specsAll, Bool.and_eq_true] at h
    intro M' hM'
    rcases List.mem_cons.mp hM' with rfl | hm
    · exact h.1
    · exact specsAll_mem ex dm mg f ms h.2 M' hm

theorem regionGuards_mem (f : Mos n r → NetCheck.Form × NetCheck.Form) :
    ∀ (ms : List (Mos n r)) (ts : List Region) (M : Mos n r) (t : Region), (M, t) ∈ ms.zip ts →
      ∀ x ∈ guardLos t (f M), x ∈ regionGuards ts (ms.map f)
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | M' :: ms, t' :: ts, M, t, h => by
    intro x hx
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    simp only [List.map_cons, regionGuards, List.mem_append]
    rcases h with ⟨rfl, rfl⟩ | h
    · exact Or.inl hx
    · exact Or.inr (regionGuards_mem f ms ts M t h x hx)

/-- A MOS element of `zip elems (expandTags elems ts)` carries the tag its `Mos` view has in
`zip mosList ts` (one tag per MOS, `ts` as long as the MOS list). -/
theorem mem_zip_expandTags :
    ∀ (es : List (Elem n r nx)) (ts : List Region),
      ts.length = (es.filterMap mosOf).length →
      ∀ et ∈ es.zip (expandTags es ts), ∀ M, mosOf et.1 = some M →
        (M, et.2) ∈ (es.filterMap mosOf).zip ts
  | [], _, _, et, h, _, _ => by simp [expandTags] at h
  | e :: es, ts, hl, et, h, M, hM => by
    cases e with
    | mos name model pol d g s b wl l =>
      cases ts with
      | nil => simp [mosOf] at hl
      | cons t ts =>
        simp only [expandTags, isMos, ↓reduceIte, List.headD_cons, List.tail_cons,
          List.zip_cons_cons, List.mem_cons] at h
        simp only [List.filterMap_cons, mosOf, List.zip_cons_cons, List.mem_cons]
        rcases h with rfl | h
        · simp only [mosOf, Option.some.injEq] at hM
          exact Or.inl (by rw [hM])
        · refine Or.inr (mem_zip_expandTags es ts ?_ et h M hM)
          simpa [mosOf] using hl
    | res name a b g =>
      simp only [expandTags, isMos, Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons,
        List.mem_cons] at h
      rcases h with rfl | h
      · simp [mosOf] at hM
      · have hf : (Elem.res name a b g :: es).filterMap mosOf = es.filterMap mosOf :=
          List.filterMap_cons_none rfl
        rw [hf] at hl ⊢
        exact mem_zip_expandTags es ts hl et h M hM
    | isrc name a b v =>
      simp only [expandTags, isMos, Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons,
        List.mem_cons] at h
      rcases h with rfl | h
      · simp [mosOf] at hM
      · have hf : (Elem.isrc name a b v :: es).filterMap mosOf = es.filterMap mosOf :=
          List.filterMap_cons_none rfl
        rw [hf] at hl ⊢
        exact mem_zip_expandTags es ts hl et h M hM
    | cap name a b c =>
      simp only [expandTags, isMos, Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons,
        List.mem_cons] at h
      rcases h with rfl | h
      · simp [mosOf] at hM
      · have hf : (Elem.cap name a b c :: es).filterMap mosOf = es.filterMap mosOf :=
          List.filterMap_cons_none rfl
        rw [hf] at hl ⊢
        exact mem_zip_expandTags es ts hl et h M hM

/-! ## The tube pass as the checker computes it -/

section Tube

variable {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {p : Params nx}

theorem leafTube_X : (circuitForms N B L).X = (tubeInputs N B L (tubeLt N)).X := rfl

theorem leafTube_dev : (circuitForms N B L).dev =
    N.mosList.map (devDV (tubeAr (tubeL0 n nx) (tubeLt N)) N (tubeInputs N B L (tubeLt N))) := rfl

theorem tubeX_length (hL : LeafOK N B L) : (tubeInputs N B L (tubeLt N)).X.length = n := by
  simp only [tubeInputs, mkInputs]
  rw [nodeForms_length, hL.c0_length, hL.S_length, min_self]

/-- The centre of the leaf certificate (`c(p)`). -/
noncomputable abbrev ctr (N : Netlist n r nx) (B : NetCheck.Box) (L : LeafData) (p : Params nx) :
    Fin n → ℝ :=
  (leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p

/-- §6.3 on any tube pass: if the inputs enclose `p₀`, `v` and the region guard lower bounds of
the device forms are positive, every MOS satisfies the strict guard of its tag at `v`. -/
theorem guards_of_inputs {N₀ : Netlist n r nx} {p₀ : Params nx} {v : Fin n → ℝ}
    {I : Inputs NetCheck.Form} {σ : ℕ → ℝ} {L0 Lt : ℕ} {regs : List Region} (hσ : Val σ)
    (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N₀ p₀ v)
    (hlen : regs.length = N₀.mosList.length)
    (hg : ∀ x ∈ regionGuards regs (N₀.mosList.map (devDV (tubeAr L0 Lt) N₀ I)), 0 < x) :
    Guards N₀ p₀ regs v := by
  intro et het
  rcases het' : et.1 with ⟨name, model, pol, d, g, s, b, wl, l⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩
  · set M : Mos n r := ⟨name, pol, d, g, s, b, wl, l⟩
    have hMt := mem_zip_expandTags N₀.elems regs hlen et het M (by rw [het']; rfl)
    obtain ⟨hd, hv⟩ := devDV_ok (tubeAr_ok hσ L0 Lt) hI M
    exact guards_sound hσ hd hv fun x hx => hg x (regionGuards_mem _ N₀.mosList regs M et.2 hMt x hx)
  all_goals simp [elemGuard]

/-- §6.3: positive guard lower bounds give every MOS its strict region guard on the tube. The
instance of `guards_of_inputs` at the leaf's tube inputs. -/
theorem guards_of_guardsOk (hL : LeafOK N B L) (hg : guardsOk L (circuitForms N B L) = true)
    (hp : InBox B p) {y : Fin n → ℝ} (hy : y ∈ tube (leafCert N B L).w) :
    Guards N p L.regions (ctr N B L p + y) := by
  simp only [guardsOk, List.all_eq_true, decide_eq_true_eq, leafTube_dev] at hg
  exact guards_of_inputs (tubeVal_val hL hp hy) (tubeInputs_ok hL hp hy (tubeLt N))
    hL.regions_length hg

/-- §6.8 windows: the tube-pass node forms' bounds are inside the claimed window. -/
theorem windowAt_sound {I : Interval} {A : NetCheck.Form} {σ : ℕ → ℝ} {x : ℝ} (hσ : Val σ)
    (hA : Form.Encl A σ x) (h : windowAt I A = true) :
    ((I.lo : ℚ) : ℝ) ≤ x ∧ x ≤ ((I.hi : ℚ) : ℝ) := by
  simp only [windowAt, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := Form.lo_le hσ hA
  have h2 := Form.le_hi hσ hA
  have hlo : (0 : ℝ) < (I.lo.den : ℤ) := by exact_mod_cast I.lo.den_pos
  have hhi : (0 : ℝ) < (I.hi.den : ℤ) := by exact_mod_cast I.hi.den_pos
  have c1 : ((I.lo.num * NetCheck.D : ℤ) : ℝ) ≤ ((A.lo * (I.lo.den : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast h.1
  have c2 : ((A.hi * (I.hi.den : ℤ) : ℤ) : ℝ) ≤ ((I.hi.num * NetCheck.D : ℤ) : ℝ) := by
    exact_mod_cast h.2
  push_cast [D_cast] at c1 c2
  rw [rat_cast_eq, rat_cast_eq]
  simp only [ofFx] at h1 h2
  push_cast at hlo hhi ⊢
  constructor
  · rw [div_le_iff₀ hlo]
    rw [div_le_iff₀ (by norm_num)] at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 hlo.le]
  · rw [le_div_iff₀ hhi]
    rw [le_div_iff₀ (by norm_num)] at h2
    nlinarith [mul_le_mul_of_nonneg_right h2 hhi.le]

/-- §6.8 radius: `rad ≤ η·w` exactly. -/
theorem radiusAt_sound {rad : ℚ} {w : ℤ} (h : radiusAt rad w = true) :
    (rad : ℝ) ≤ 1 / 10 * ofFx w := by
  simp only [radiusAt, decide_eq_true_eq] at h
  rw [show etaDen = 10 from rfl, show etaNum = 1 from rfl] at h
  have hd : (0 : ℝ) < (rad.den : ℤ) := by exact_mod_cast rad.den_pos
  have c : ((rad.num * NetCheck.D * 10 : ℤ) : ℝ) ≤ ((w * 1 * (rad.den : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast h
  push_cast [D_cast] at c
  rw [rat_cast_eq, ofFx]
  push_cast at hd ⊢
  rw [div_le_iff₀ hd]
  linarith

/-- §6.7 on any tube pass: a MOS not exempt by name has `d ≥ dMin` and `vds − d ≥ margin` at
`v`, if the inputs enclose `p₀`, `v` and the device forms pass `specsAll`. -/
theorem headroom_of_inputs {Sp : Spec n} {N₀ : Netlist n r nx} {p₀ : Params nx}
    {v : Fin n → ℝ} {I : Inputs NetCheck.Form} {σ : ℕ → ℝ} {L0 Lt : ℕ} (hσ : Val σ)
    (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N₀ p₀ v)
    (hs : specsAll Sp.triodeByDesign (fromRatioUp Sp.dMin.num Sp.dMin.den)
      (fromRatioUp Sp.margin.num Sp.margin.den) N₀.mosList
      (N₀.mosList.map (devDV (tubeAr L0 Lt) N₀ I)) = true) :
    ∀ e ∈ N₀.elems, MeetsHeadroom N₀ Sp p₀ (volt N₀ p₀ v) e := by
  intro e he
  rcases e with ⟨name, model, pol, d, g, s, b, wl, l⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩
  all_goals try trivial
  set M : Mos n r := ⟨name, pol, d, g, s, b, wl, l⟩
  have hM : M ∈ N₀.mosList := List.mem_filterMap.mpr ⟨_, he, rfl⟩
  obtain ⟨hd, hv⟩ := devDV_ok (tubeAr_ok hσ L0 Lt) hI M
  have hsp := specsAll_mem _ _ _ _ N₀.mosList hs M hM
  simp only [specAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsp
  rcases hsp with hx | ⟨h1, h2⟩
  · exact Or.inl (by simpa using hx)
  · right
    have hdl := Form.lo_le hσ hd.1
    have hsub := Form.lo_le hσ (Form.sub_encl (hv.2.trans hd.2.symm) hv.1 hd.1)
    have hden : ∀ q : ℚ, (0 : ℤ) < (q.den : ℤ) := fun q => by exact_mod_cast q.den_pos
    have e1 := le_fromRatioUp Sp.dMin.num (hden Sp.dMin)
    have e2 := le_fromRatioUp Sp.margin.num (hden Sp.margin)
    have f1 : ofFx (fromRatioUp Sp.dMin.num Sp.dMin.den) ≤
        ofFx (devDV (tubeAr L0 Lt) N₀ I M).1.lo := ofFx_le.mpr h1
    have f2 : ofFx (fromRatioUp Sp.margin.num Sp.margin.den) ≤
        ofFx ((devDV (tubeAr L0 Lt) N₀ I M).2.sub (devDV (tubeAr L0 Lt) N₀ I M).1).lo :=
      ofFx_le.mpr h2
    rw [← rat_cast_eq] at e1 e2
    refine ⟨?_, ?_⟩
    · show ((Sp.dMin : ℚ) : ℝ) ≤ _
      simp only [Level1T.device]
      exact e1.trans (f1.trans hdl)
    · simp only [Level1T.device]
      have := e2.trans (f2.trans hsub)
      simp only [mosBias, mosP] at this
      linarith

/-- §6.7 headroom: a MOS not exempt by name has `d ≥ dMin` and `vds − d ≥ margin`. The instance
of `headroom_of_inputs` at the leaf's tube inputs. -/
theorem headroom_of_specsOk {Sp : Spec n} (hL : LeafOK N B L)
    (hs : specsOk N Sp (circuitForms N B L) = true) (hp : InBox B p) {y : Fin n → ℝ}
    (hy : y ∈ tube (leafCert N B L).w) :
    ∀ e ∈ N.elems, MeetsHeadroom N Sp p (volt N p (ctr N B L p + y)) e := by
  simp only [specsOk, leafTube_dev] at hs
  exact headroom_of_inputs (tubeVal_val hL hp hy) (tubeInputs_ok hL hp hy (tubeLt N)) hs

end Tube

/-! ## Spec accessors -/

theorem Spec.rad_eq (Sp : Spec n) (i : Fin n) : Sp.rad i = Sp.rads.getD i.val 0 := by
  simp only [Spec.rad, List.getD_eq_getElem?_getD]
  split <;> simp_all

theorem Spec.lo_eq (Sp : Spec n) (i : Fin n) : Sp.lo i = (Sp.windows.getD i.val ⟨0, 0⟩).lo := by
  simp only [Spec.lo, List.getD_eq_getElem?_getD]
  split <;> simp_all

theorem Spec.hi_eq (Sp : Spec n) (i : Fin n) : Sp.hi i = (Sp.windows.getD i.val ⟨0, 0⟩).hi := by
  simp only [Spec.hi, List.getD_eq_getElem?_getD]
  split <;> simp_all

/-- §4.3 item 8: every claimed radius is `≥ 0`. -/
theorem claimShapeOk_rad {Sp : Spec n} (h : claimShapeOk Sp = true) (i : Fin n) :
    0 ≤ ((Sp.rad i : ℚ) : ℝ) := by
  simp only [claimShapeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rw [Spec.rad_eq, List.getD_eq_getElem?_getD]
  rcases hx : Sp.rads[i.val]? with _ | x
  · simp
  · have := h.2 x (List.mem_of_getElem? hx)
    simp only [Option.getD_some]
    exact_mod_cast Rat.num_nonneg.mp this

/-! ## The leaf contract relative to the circuit-form enclosures -/

/-- The two enclosure facts of the circuit forms of a leaf, for every parameter point of the
leaf box: on the tube, the `J` entries `(row, column, form)` of `circuitForms` carry values
enclosed by their forms at one valuation whose per-position sums are the Jacobian of the tagged
residual; at the centre, the `F` entries of `residualForms` carry values whose per-row sums are
the tagged residual (the bodies of `Assembly`'s `JOK` and `FOK`). -/
def LeafPasses (N : Netlist n r nx) (B : NetCheck.Box) (L : LeafData) : Prop :=
  ∀ p : Params nx, InBox B p →
    (∀ y ∈ tube (leafCert N B L).w, ∃ σ, Val σ ∧
      ∃ ent : List (ℕ × ℕ × NetCheck.Form × ℝ),
        ent.map (fun e => (e.1, e.2.1, e.2.2.1)) = (circuitForms N B L).jac ∧
        (∀ e ∈ ent, e.1 < n ∧ e.2.1 < n ∧ Form.Encl e.2.2.1 σ e.2.2.2 ∧
          Form.WF (tubeLt N) e.2.2.1) ∧
        ∀ i k : Fin n,
          (ent.map (fun e => if e.1 = i.val ∧ e.2.1 = k.val then e.2.2.2 else 0)).sum =
            fderiv ℝ (residualTag N p L.regions) (ctr N B L p + y) (Pi.single k 1) i) ∧
    ∃ σ, Val σ ∧ ∃ ent : List (ℕ × NetCheck.QForm × ℝ),
      ent.map (fun e => (e.1, e.2.1)) = residualForms N B L ∧
      (∀ e ∈ ent, e.1 < n ∧ QForm.Encl (resK nx) e.2.1 σ e.2.2 ∧
        QForm.WF (resK nx) (resK nx + N.mosList.length) e.2.1) ∧
      ∀ i : Fin n, (ent.map (fun e => if e.1 = i.val then e.2.2 else 0)).sum =
        residualTag N p L.regions (ctr N B L p) i

/-- The matrix `B = B2 / D²` of a leaf. -/
noncomputable def leafBm (N : Netlist n r nx) (B : NetCheck.Box) (L : LeafData) :
    Matrix (Fin n) (Fin n) ℝ := fun i k =>
  ((((boundBOf n (tubeLt N) L.C (circuitForms N B L).jac).getD i.val []).getD k.val 0 : ℤ) : ℝ) /
    10 ^ 24

/-- The residual bound `ρ = ρ2 / D²` of a leaf. -/
noncomputable def leafRho (N : Netlist n r nx) (B : NetCheck.Box) (L : LeafData) : Fin n → ℝ :=
  fun i => (((residualRho N B L).getD i.val 0 : ℤ) : ℝ) / 10 ^ 24

/-- **Leaf soundness**, relative to the enclosures of the circuit forms (`LeafPasses`, proven
from the structure facts in `Sound/Assembly.lean`). -/
theorem checkLeaf_sound_of {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {Sp : Spec n}
    (hpass : LeafOK N B L → LeafPasses N B L) (h : checkLeaf N B L Sp = true) :
    LeafSem N Sp (ibox (7 + nx) B).toBox (leafCert N B L) := by
  simp only [checkLeaf, Bool.and_eq_true] at h
  obtain ⟨hst, hstg⟩ := h
  have hL := LeafOK.of_structureOk hst
  have hcs : claimShapeOk Sp = true := by
    simp only [structureOk, Bool.and_eq_true] at hst; exact hst.2
  simp only [leafStagesOk, Bool.and_eq_true] at hstg
  obtain ⟨⟨⟨⟨hg, hc⟩, hsm⟩, hsp⟩, hcl⟩ := hstg
  simp only [contractionOk, selfMapOk, claimOk, List.all_eq_true, List.mem_range,
    Bool.and_eq_true] at hc hsm hcl
  have hwpos : ∀ i, 0 < (leafCert N B L).w i := fun i =>
    div_pos (by exact_mod_cast hL.w_pos i i.isLt) (by norm_num)
  have hrow : ∀ i : Fin n, ((boundBOf n (tubeLt N) L.C (circuitForms N B L).jac).getD i.val
      []).length = n := fun i => boundBOf_row_length _ _ _ i.isLt
  refine ⟨hwpos, by show (9 / 10 : ℝ) < 1; norm_num, by show (0 : ℝ) ≤ 1 / 10; norm_num,
    claimShapeOk_rad hcs, fun i => ?_, leafBm N B L, leafRho N B L, fun i => ?_, fun i => ?_,
    fun p hp => ?_⟩
  · -- radius
    rw [Spec.rad_eq]
    exact radiusAt_sound (hcl i i.isLt).2
  · -- contraction
    simp only [Matrix.mulVec, dotProduct, leafBm]
    exact contractionAt_sound (hrow i) hL.w_length (hc i i.isLt)
  · -- self-map
    simp only [Matrix.mulVec, dotProduct, leafBm, leafRho]
    exact selfMapAt_sound (hrow i) hL.w_length (hsm i i.isLt)
  · have hp' : InBox B p := hp
    obtain ⟨hJ, hF⟩ := hpass hL p hp'
    have h0 : (0 : Fin n → ℝ) ∈ tube (leafCert N B L).w := fun i => by
      simpa using (hwpos i).le
    refine ⟨fun i => ?_, fun y hy => ⟨guards_of_guardsOk hL hg hp' hy, ⟨fun i => ?_,
      headroom_of_specsOk hL hsp hp' hy⟩, fun i k => ?_⟩⟩
    · -- residual at the centre
      have hG0 := guards_of_guardsOk hL hg hp' h0
      rw [add_zero] at hG0
      have hres : residual N p (ctr N B L p) = residualTag N p L.regions (ctr N B L p) :=
        (residual_eventuallyEq N p L.regions _ hG0).eq_of_nhds
      obtain ⟨σ, hσ, ent, hmap, hent, hsum⟩ := hF
      show |(Matrix.mulVec (leafCert N B L).C (residual N p (ctr N B L p))) i| ≤ _
      rw [hres]
      simp only [Matrix.mulVec, dotProduct, leafRho, residualRho, ← hmap, ← hsum]
      exact residualRhoOf_sound hσ L.C _ _ ent hent i
    · -- windows
      have hX := (tubeInputs_ok hL hp' hy (tubeLt N)).X i
      have hw := (hcl i i.isLt).1
      rw [leafTube_X, getD_eq_of_lt _ (tubeAr (tubeL0 n nx) (tubeLt N)).zero
        (by rw [tubeX_length hL]; exact i.isLt)] at hw
      have := windowAt_sound (tubeVal_val hL hp' hy) hX.1 hw
      rw [Spec.lo_eq, Spec.hi_eq]
      exact this
    · -- the Jacobian bound
      obtain ⟨σ, hσ, ent, hmap, hent, hsum⟩ := hJ y hy
      show |(if i = k then (1 : ℝ) else 0) - (Matrix.mulVec (leafCert N B L).C _) i| ≤
        leafBm N B L i k
      simp only [Matrix.mulVec, dotProduct, leafBm, ← hmap]
      refine le_of_eq_of_le ?_
        (boundBOf_sound hσ L.C _ ent (fun e he => ⟨(hent e he).1, (hent e he).2.2⟩) i k)
      congr 2
      exact Finset.sum_congr rfl fun l _ => congrArg _ (hsum l k).symm

/-- **Cover soundness**, relative to the enclosures of the circuit forms. -/
theorem checkCover_sound_of_passes {N : Netlist n r nx} {R : Ranges nx} {Sp : Spec n} {t : Tree}
    (hpass : ∀ B L, LeafOK N B L → LeafPasses N B L) (h : checkCover N R Sp t = true) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      ∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v :=
  checkCover_sound_of (fun B L hc => checkLeaf_sound_of (hpass B L) hc) h


/-! ## The final theorems -/

/-- The circuit-form enclosures hold for every leaf whose structure stage passed. -/
theorem leafPasses_of_leafOK {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData}
    (hL : LeafOK N B L) : LeafPasses N B L := fun _ hp =>
  ⟨fun y hy => let ⟨σ, hσ, _, hJ⟩ := (forms_encl hL hp).1 y hy; ⟨σ, hσ, hJ⟩,
   let ⟨σ, hσ, _, hF⟩ := (forms_encl hL hp).2; ⟨σ, hσ, hF⟩⟩

/-- **Leaf soundness**: a passing leaf check gives the leaf contract `Net.LeafSem` on the leaf's
box with the leaf's certificate. -/
theorem checkLeaf_sound {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {Sp : Spec n}
    (h : checkLeaf N B L Sp = true) :
    LeafSem N Sp (ibox (7 + nx) B).toBox (leafCert N B L) :=
  checkLeaf_sound_of leafPasses_of_leafOK h

/-- **The checker is sound**: if the cover check passes, then for every parameter point in the
ranges there is a DC solution of the netlist that meets the specs (windows, overdrive and
headroom), and it is the only DC solution within `Sp.rad i` of it at every node. -/
theorem checkCover_sound (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (t : Tree)
    (h : checkCover N R Sp t = true) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      ∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v :=
  checkCover_sound_of_passes (fun _ _ => leafPasses_of_leafOK) h

/-- The final theorem from a certificate text: `checkCert` parses the text and checks the
tree; a text that does not parse fails, so the parser needs no soundness. -/
theorem checkCert_sound (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (s : String)
    (h : checkCert N R Sp s = true) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      ∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v := by
  unfold checkCert at h
  split at h
  · exact checkCover_sound N R Sp _ h
  · exact absurd h (by simp)


end NetSound
