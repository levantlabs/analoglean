import Mathlib
import AnalogLean.Net.Sound.States
import AnalogLean.Net.SlopeFix
import AnalogLean.Net.StatesLeaf2
import AnalogLean.Net.Dev.StatesSem
import NetCheck.Dev.BridgeStates2

/-!
# Soundness of the states checker, v2 (spec §14.14, slope existence)

`checkStates2 N R B W t = true → Net.AllStates N R (boxF n B) (winF n W)`.

Per state of a parameter leaf the record gives a constant centre `c0`, a preconditioner `C`
and half-widths `wide`. On the region box `c0 ± wide` the `mvt` slopes and `contractOk` give
the weighted contraction (as v1's `uniqStage`); the §14.7 rows on the thin box `[c0, c0]` give
`|C·F(c0)| ≤ R / D²`, and the self-map test `2·D·R + M·wide ≤ 2·D²·wide` gives
`|C·F(c0)| + Bm·w ≤ w`. `SlopeFix.existsUnique_of_netlist2` then gives exactly one DC solution
in the box, for every parameter point of the leaf (`stage2`).

Structure, windows, node tree and parameter tree reuse v1's lemmas.

Over a device model: the chain is proven once for any checker record `C : DevCheckS`
(`NetCheck/Dev/States2.lean`) meeting the states contract `ContractS Md C` against a model `Md`
(`DevInSOK`: what a device's leaf input encloses; `cur_mem`: the current interval; `slope_ok`:
the slope intervals), ending in `checkSCert2G_soundM` with the trusted `Net.AllStatesM`
(`Dev/StatesSem.lean`). `level1tContractS` is the reference record's contract (from `devIn`'s
arithmetic, `chan_in_corner`, `hullOK_of`, `mvt_wider`); the reference theorems (`stage2`,
`leaf_sound_of2`, `checkStates2_sound`, `checkSCert2_sound`, …) keep their statements and are
the generic ones at it, through the bridge `NetCheck.Dev.checkSCert2_level1tS`.
-/

namespace NetSound.States

open NetCheck NetCheck.States Net Net.Excl Net.StatesLeaf Net.Mono Net.SlopeNet
open NetCheck.Dev
open scoped Matrix

variable {n r nx : ℕ}

/-! ## The `mRow` value in real numbers -/

/-- The integer `mRow` of row `i` is `2·D³·(Bm·w)_i`. -/
theorem mrow_cast (C : List (List ℤ)) (S : List (List Iv)) (w : List ℤ)
    (hSl : S.length = n) (hSr : ∀ row ∈ S, row.length = n) (hwl : w.length = n) (i : Fin n)
    (hiC : i.val < C.length) :
    ((mRow i.val 0 (comb (fun s => s.1 + s.2) (C[i.val]'hiC) S (List.replicate n 0))
        (comb (fun s => s.2 - s.1) ((C[i.val]'hiC).map iabs) S (List.replicate n 0)) w : ℤ) : ℝ) =
      2 * 10 ^ 36 * (bmOf n C S *ᵥ fun k => ofFx (w.getD k.val 0)) i := by
  set Bm := bmOf n C S with hBm
  have hz : (List.replicate n (0 : ℤ)).length = n := by simp
  set Ci := C[i.val]'hiC with hCi
  have hCiD : ∀ j, (C.getD i.val []).getD j 0 = Ci.getD j 0 := fun j => by
    rw [List.getD_eq_getElem _ _ hiC]
  obtain ⟨hml, hmid⟩ := comb_spec (fun s => s.1 + s.2) Ci S _ hz hSr
  obtain ⟨hrl, hrad⟩ := comb_spec (fun s => s.2 - s.1) (Ci.map iabs) S _ hz hSr
  set mid := comb (fun s => s.1 + s.2) Ci S (List.replicate n 0)
  set rad := comb (fun s => s.2 - s.1) (Ci.map iabs) S (List.replicate n 0)
  have hent : ∀ k : Fin n, (2 * 10 ^ 24 : ℝ) * Bm i k =
      ((iabs ((if 0 + k.val == i.val then 2 * D2 else 0) - mid.getD k.val 0) : ℤ) : ℝ) +
        ((rad.getD k.val 0 : ℤ) : ℝ) := fun k => by
    have e1 := hmid k.val k.isLt
    have e2 := hrad k.val k.isLt
    have z : (List.replicate n (0 : ℤ)).getD k.val 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    rw [z, zero_add] at e1 e2
    rw [hSl] at e1 e2
    rw [iabs_cast, e1, e2]
    push_cast
    simp only [getD_map_iabs, iabs_cast, hCiD]
    rw [Finset.sum_range, Finset.sum_range]
    simp only [hBm, bmOf, crOf, sloOf, shiOf, Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.one_apply, NetSound.ofFx_def]
    simp only [hCiD]
    have hδ : (if (0 + k.val == i.val) = true then 2 * ((D2 : ℤ) : ℝ) else 0) =
        2 * 10 ^ 24 * (if i = k then 1 else 0) := by
      by_cases hik : i = k
      · subst hik; simp [D2, NetCheck.D]; norm_num
      · have : (0 + k.val == i.val) = false := by
          simp only [zero_add, beq_eq_false_iff_ne]; exact fun h => hik (Fin.ext h).symm
        rw [this]; simp [hik]
    rw [hδ, mul_add]
    have h24 : (0 : ℝ) < 2 * 10 ^ 24 := by norm_num
    congr 1
    · nth_rw 1 [← abs_of_pos h24]
      rw [← abs_mul]
      congr 1
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 12)]
      ring
  rw [mRow_spec i.val 0 mid rad w (by rw [hml, hrl]) (by rw [hml, hwl]), hml]
  push_cast
  rw [Finset.sum_range]
  beta_reduce
  simp only [← hent]
  simp only [Matrix.mulVec, dotProduct, NetSound.ofFx_def]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-! ## The self-map test -/

theorem selfmapRows_spec (S : List (List Iv)) (w : List ℤ) (n' : ℕ) :
    ∀ (i0 : ℕ) (C : List (List ℤ)) (R w' : List ℤ), selfmapRows S w n' i0 C R w' = true →
      C.length = R.length ∧ C.length = w'.length ∧
      ∀ t (h1 : t < C.length) (h2 : t < R.length) (h3 : t < w'.length),
        2 * D * R[t] + mRow (i0 + t) 0 (comb (fun s => s.1 + s.2) C[t] S (List.replicate n' 0))
          (comb (fun s => s.2 - s.1) (C[t].map iabs) S (List.replicate n' 0)) w ≤ 2 * D2 * w'[t]
  | i0, [], [], [], _ => ⟨rfl, rfl, fun t h1 _ _ => absurd h1 (by simp)⟩
  | i0, [], _ :: _, _, h => by simp [selfmapRows] at h
  | i0, [], [], _ :: _, h => by simp [selfmapRows] at h
  | i0, _ :: _, [], _, h => by simp [selfmapRows] at h
  | i0, _ :: _, _ :: _, [], h => by simp [selfmapRows] at h
  | i0, Ci :: Cs, Ri :: Rs, wi :: ws, h => by
    simp only [selfmapRows, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hl1, hl2, hi⟩ := selfmapRows_spec S w n' (i0 + 1) Cs Rs ws h2
    refine ⟨by simp [hl1], by simp [hl2], fun t ht1 ht2 ht3 => ?_⟩
    cases t with
    | zero => simpa using h1
    | succ t =>
      have := hi t (by simpa using ht1) (by simpa using ht2) (by simpa using ht3)
      simpa [show i0 + (t + 1) = i0 + 1 + t by omega] using this

/-- **The self-map test in real numbers**: `|x| ≤ R_i/D²` gives `|x| + (Bm·w)_i ≤ w_i`. -/
theorem selfmap_real (C : List (List ℤ)) (S : List (List Iv)) (R w : List ℤ)
    (hSl : S.length = n) (hSr : ∀ row ∈ S, row.length = n) (hwl : w.length = n)
    (h : selfmapOk n C S R w = true) (i : Fin n) (x : ℝ)
    (hx : |x| ≤ ((R.getD i.val 0 : ℤ) : ℝ) / 10 ^ 24) :
    |x| + (bmOf n C S *ᵥ fun k => ofFx (w.getD k.val 0)) i ≤ ofFx (w.getD i.val 0) := by
  obtain ⟨hCR, hCw, hrow⟩ := selfmapRows_spec S w n 0 C R w h
  have hiw : i.val < w.length := by rw [hwl]; exact i.isLt
  have hiC : i.val < C.length := by rw [hCw]; exact hiw
  have hiR : i.val < R.length := by rw [← hCR]; exact hiC
  have hm := hrow i.val hiC hiR hiw
  simp only [zero_add] at hm
  have hmR : ((2 * D * R[i.val] + mRow i.val 0
      (comb (fun s => s.1 + s.2) (C[i.val]'hiC) S (List.replicate n 0))
      (comb (fun s => s.2 - s.1) ((C[i.val]'hiC).map iabs) S (List.replicate n 0)) w : ℤ) : ℝ) ≤
      ((2 * D2 * w[i.val] : ℤ) : ℝ) := by exact_mod_cast hm
  rw [Int.cast_add, mrow_cast C S w hSl hSr hwl i hiC] at hmR
  have hD : ((D : ℤ) : ℝ) = 10 ^ 12 := by simp [NetCheck.D]; norm_num
  have hD2 : ((D2 : ℤ) : ℝ) = 10 ^ 24 := by simp [D2, NetCheck.D]; norm_num
  push_cast at hmR
  rw [hD, hD2, ← List.getD_eq_getElem _ 0 hiR, ← List.getD_eq_getElem _ 0 hiw] at hmR
  rw [NetSound.ofFx_def]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 24)] at hx
  set b := (bmOf n C S *ᵥ fun k => ofFx (w.getD k.val 0)) i
  nlinarith [hmR, hx]

/-! ## The residual bound `R` -/

theorem mulBetween (c a b : ℤ) (x : ℝ) (h1 : (a : ℝ) ≤ x) (h2 : x ≤ b) :
    ((min (c * a) (c * b) : ℤ) : ℝ) ≤ c * x ∧ (c : ℝ) * x ≤ ((max (c * a) (c * b) : ℤ) : ℝ) := by
  push_cast
  rcases le_total 0 (c : ℝ) with hc | hc
  · exact ⟨min_le_iff.2 (Or.inl (mul_le_mul_of_nonneg_left h1 hc)),
      le_max_iff.2 (Or.inr (mul_le_mul_of_nonneg_left h2 hc))⟩
  · exact ⟨min_le_iff.2 (Or.inr (mul_le_mul_of_nonpos_left h2 hc)),
      le_max_iff.2 (Or.inl (mul_le_mul_of_nonpos_left h1 hc))⟩

/-- `rowUL` encloses `Σ_j c_j·x_j` for `x_j` in the intervals `F_j`. -/
theorem rowUL_spec : ∀ (cs : List ℤ) (fs : List Iv) (ul : Iv) (x : ℕ → ℝ),
    rowUL cs fs = some ul →
    (∀ j < fs.length, (((fs.getD j (0, 0)).1 : ℤ) : ℝ) ≤ x j ∧ x j ≤ (((fs.getD j (0, 0)).2 : ℤ) : ℝ)) →
    cs.length = fs.length ∧
      ((ul.2 : ℤ) : ℝ) ≤ ∑ j ∈ Finset.range cs.length, ((cs.getD j 0 : ℤ) : ℝ) * x j ∧
      ∑ j ∈ Finset.range cs.length, ((cs.getD j 0 : ℤ) : ℝ) * x j ≤ ((ul.1 : ℤ) : ℝ)
  | [], [], ul, x, h, _ => by
    simp only [rowUL, Option.some.injEq] at h
    subst h
    simp
  | [], _ :: _, ul, x, h, _ => by simp [rowUL] at h
  | _ :: _, [], ul, x, h, _ => by simp [rowUL] at h
  | c :: cs, f :: fs, ul, x, h, hx => by
    simp only [rowUL] at h
    split at h
    · rename_i rr hr
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨hl, h1, h2⟩ := rowUL_spec cs fs rr (fun j => x (j + 1)) hr
        (fun j hj => by simpa using hx (j + 1) (by simpa using hj))
      obtain ⟨m1, m2⟩ := mulBetween c f.1 f.2 (x 0) (by simpa using (hx 0 (by simp)).1)
        (by simpa using (hx 0 (by simp)).2)
      refine ⟨by simp [hl], ?_, ?_⟩
      · rw [List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        push_cast at m1 ⊢
        linarith
      · rw [List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        push_cast at m2 ⊢
        linarith
    · exact absurd h (by simp)

/-- `resBound` bounds `|Σ_j C_ij·x_j|` by `R_i` row by row. -/
theorem resBound_spec (F : List Iv) (x : ℕ → ℝ)
    (hx : ∀ j < F.length, (((F.getD j (0, 0)).1 : ℤ) : ℝ) ≤ x j ∧ x j ≤ (((F.getD j (0, 0)).2 : ℤ) : ℝ)) :
    ∀ (C : List (List ℤ)) (R : List ℤ), resBound C F = some R →
      R.length = C.length ∧ ∀ i (h : i < C.length), (C[i]).length = F.length ∧
        |∑ j ∈ Finset.range F.length, (((C[i]).getD j 0 : ℤ) : ℝ) * x j| ≤ ((R.getD i 0 : ℤ) : ℝ)
  | [], R, h => by
    simp only [resBound, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun i h => absurd h (by simp)⟩
  | Ci :: Cs, R, h => by
    simp only [resBound] at h
    split at h
    · rename_i ul rest hul hrest
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨hl, hr⟩ := resBound_spec F x hx Cs rest hrest
      refine ⟨by simp [hl], fun i hi => ?_⟩
      cases i with
      | zero =>
        obtain ⟨hlen, h1, h2⟩ := rowUL_spec Ci F ul x hul hx
        refine ⟨hlen, ?_⟩
        simp only [List.getElem_cons_zero, List.getD_cons_zero]
        rw [← hlen]
        push_cast
        rw [iabs_cast, iabs_cast]
        rw [abs_le]
        constructor
        · linarith [neg_abs_le ((ul.2 : ℤ) : ℝ), le_max_right |((ul.1 : ℤ) : ℝ)| |((ul.2 : ℤ) : ℝ)|]
        · linarith [le_abs_self ((ul.1 : ℤ) : ℝ), le_max_left |((ul.1 : ℤ) : ℝ)| |((ul.2 : ℤ) : ℝ)|]
      | succ i =>
        have := hr i (by simpa using hi)
        simpa using this
    · exact absurd h (by simp)

/-- The thin box `[c0, c0]`, entry by entry. -/
theorem thin_getD (c0 : List ℤ) (i : ℕ) :
    (thinBox c0).getD i (0, 0) = (c0.getD i 0, c0.getD i 0) := by
  simp only [thinBox, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases c0[i]? <;> simp

/-- The centre of a v2 record in real numbers. -/
noncomputable def cOf (n : ℕ) (c0 : List ℤ) : Fin n → ℝ := fun i => ofFx (c0.getD i.val 0)

/-! ## Records (real data) -/

/-- The shape facts of a v2 record. -/
theorem shape2_spec {rc : SRec2} (h : shape2 n rc = true) :
    rc.c0.length = n ∧ rc.wide.length = n ∧ rc.C.length = n := by
  simp only [shape2, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

/-- The hull a v2 record contributes to the node tree. -/
def hull2 (rc : SRec2) : Hull := ⟨rc.c0, rc.c0, rc.wide⟩

/-- Record `k` (a default past the end; never read on a passing leaf). -/
def recAt2 (recs : List SRec2) (k : ℕ) : SRec2 := recs.getD k ⟨[], [], []⟩

/-- The real certificate of a passing v2 parameter leaf with `K` windows. -/
noncomputable def certOf2 (recs : List SRec2) (xt : NTree) (K : ℕ) : StatesCert2 n K where
  c k := cOf n (recAt2 recs k.val).c0
  w k i := ofFx ((recAt2 recs k.val).wide.getD i.val 0)
  tree := ntreeX n K xt

/-! ## Over a device model

The chain below is generic over a checker record `C : DevCheckS` and a model `Md` with
`Kt : ContractS Md C`; its end is `checkSCert2G_soundM`
(`checkSCert2G C … = true → AllStatesM Md …`).
The reference theorems further down (`checkSCert2_sound`, …) are its instances at
`level1tContractS`, through the bridge `NetCheck.Dev.checkSCert2_level1tS`. -/

/-! ## The states contract of a checker record against a model -/

/-- `x` lies in the fixed-point interval `I`. -/
def InFx (I : Iv) (x : ℝ) : Prop := ofFx I.1 ≤ x ∧ x ≤ ofFx I.2

/-- A leaf tech value encloses a real: an exact rational equal to it, or an interval holding it. -/
def TechSOK : TechS → ℝ → Prop
  | .q x, v => (x : ℝ) = v
  | .iv I, v => InFx I v

/-- A device's leaf input encloses its data at one parameter point: the process slots `s`, the
temperature `T`, `T0`, `θ = theta T0 T`, the tech values `tc` (`κ`, `λ0`, the model parameters);
`µCox`'s and `θ`'s lower ends are non-negative and `W/L`, `L` positive (structure checks). -/
structure DevInSOK (di : DevInS) (s : ℕ → ℝ) (tc : List ℝ) (T0 T : ℝ) : Prop where
  slots : ∀ j < 3, InFx (di.slots.getD j (0, 0)) (s j)
  mu0 : 0 ≤ (di.slots.getD 0 (0, 0)).1
  temp : InFx di.T T
  t0 : ofFx di.T0 = T0
  th : InFx di.th (Temp.theta T0 T)
  th0 : 0 ≤ di.th.1
  tc : List.Forall₂ TechSOK (.q di.kappa :: di.lam0 :: di.mp) tc
  wl : 0 < di.wl.num
  l : 0 < di.l.num

/-- **The states contract** of a checker record `C` against a model `M`: on a leaf input that
encloses the device's data and passes `ok`, the channel-current interval encloses the model's
sign-normalised current on the terminal intervals, and the slope intervals bound its one-terminal
difference quotients there (at any bulk voltage in the bulk interval). -/
structure ContractS (M : DevModel) (C : DevCheckS) : Prop where
  nq_eq : C.nq = M.nq
  cur_mem : ∀ (di : DevInS) (s : ℕ → ℝ) (tc : List ℝ) (T0 T : ℝ), DevInSOK di s tc T0 T →
    C.ok (C.num di) = true → ∀ (d g s' b : Iv) (vd vg vs vb : ℝ), InFx d vd → InFx g vg →
      InFx s' vs → InFx b vb →
      InFx (C.cur (C.num di) d g s' b) (M.cur (M.bind s tc di.wl di.l T0) T vd vg vs vb)
  slope_ok : ∀ (di : DevInS) (s : ℕ → ℝ) (tc : List ℝ) (T0 T : ℝ), DevInSOK di s tc T0 T →
    C.ok (C.num di) = true → ∀ (d g s' b : Iv) (vb : ℝ) (q : Iv × Iv × Iv), InFx b vb →
      C.slope (C.num di) d g s' b = some q →
      Net.SlopeHull.TermSlope2 (fun vd vg vs => M.cur (M.bind s tc di.wl di.l T0) T vd vg vs vb)
        (ofFx d.1) (ofFx d.2) (ofFx g.1) (ofFx g.2) (ofFx s'.1) (ofFx s'.2)
        (ofFx q.1.1, ofFx q.1.2) (ofFx q.2.1.1, ofFx q.2.1.2) (ofFx q.2.2.1, ofFx q.2.2.2)

/-! ## The leaf inputs enclose the semantics' values -/

theorem techS_ok {Bx : NetCheck.Box} {p : Params nx} (hp : NetSound.InBox Bx p) (a : SrcVal nx) :
    TechSOK (techS Bx a) (srcVal p a) := by
  cases a with
  | const c => rfl
  | ext k =>
    have hk := hp.coord (7 + k.val) (by omega)
    rw [pvec_ext] at hk
    exact hk

theorem devInS_ok (nq : ℕ) (N : Netlist n r nx) {Bx : NetCheck.Box} {p : Params nx}
    (ht0 : t0Ok N = true) (hpre : leafPre N Bx = true) (hp : NetSound.InBox Bx p)
    {pol : Pol} (hmu : 0 ≤ (Bx.getD (polBase pol) (0, 0)).1) {wl l : ℚ} (hwl : 0 < wl.num)
    (hl : 0 < l.num) :
    DevInSOK (devInS nq N Bx (leafTheta N Bx) pol wl l) (procSlots p pol) (techVals nq N p pol)
      ((N.T0 : ℚ) : ℝ) p.T := by
  have hpb : polBase pol + 2 < 7 + nx := by cases pol <;> simp [polBase] <;> omega
  have hmu' := hp.coord (polBase pol) (by omega)
  have hvt := hp.coord (polBase pol + 1) (by omega)
  have het := hp.coord (polBase pol + 2) hpb
  rw [pvec_mu] at hmu'
  rw [pvec_vt0] at hvt
  rw [pvec_eta] at het
  refine ⟨fun j hj => ?_, hmu, hp.T, t0Fx_eq ht0, thetaBox N ht0 hpre hp, ?_, ?_, hwl, hl⟩
  · rcases j with _ | _ | _ | j
    · cases pol <;> exact hmu'
    · cases pol <;> exact hvt
    · cases pol <;> exact het
    · omega
  · have hθ' : thetaOk N Bx = true := by
      simp only [leafPre, Bool.and_eq_true] at hpre; exact hpre.2
    simp only [thetaOk, thetaCertOk, Bool.and_eq_true, decide_eq_true_eq] at hθ'
    exact hθ'.1.1.1.2
  · simp only [devInS, techVals]
    refine List.Forall₂.cons rfl (List.Forall₂.cons (techS_ok hp _) ?_)
    generalize (N.model pol).take nq = L
    induction L with
    | nil => exact List.Forall₂.nil
    | cons a t ih => exact List.Forall₂.cons (techS_ok hp a) ih

/-! ## Rows over a record -/

variable {Md : DevModel} {C : DevCheckS}

/-- The element map of `prepG`. -/
def prepOneG (C : DevCheckS) (N : Netlist n r nx) (B : NetCheck.Box) (th : Iv) :
    Elem n r nx → EG C n r :=
  fun e =>
    match e with
    | .mos _ _ pol d g s b wl l => .mos pol d g s b (C.num (devInS C.nq N B th pol wl l))
    | .res _ a b g => .res a b g
    | .isrc _ a b v => .isrc a b (srcIv B v)
    | .cap _ _ _ _ => .other

theorem prepG_eq (C : DevCheckS) (N : Netlist n r nx) (B : NetCheck.Box) (th : Iv) :
    prepG C N B th = N.elems.map (prepOneG C N B th) := rfl

theorem devsOkG_mem {N : Netlist n r nx} {B : NetCheck.Box} {th : Iv}
    (h : devsOkG C (prepG C N B th) = true) {nm : String} {md : ModelId} {pol : Pol}
    {d g s b : Node n r} {wl l : ℚ} (he : Elem.mos nm md pol d g s b wl l ∈ N.elems) :
    C.ok (C.num (devInS C.nq N B th pol wl l)) = true := by
  have hm : EG.mos pol d g s b (C.num (devInS C.nq N B th pol wl l)) ∈ prepG C N B th := by
    rw [prepG_eq]; exact List.mem_map.2 ⟨_, he, rfl⟩
  exact List.all_eq_true.1 h _ hm

/-- NMOS-normalised terminal value against `normG`'s interval. -/
theorem normG_sound (N : Netlist n r nx) {Bx : NetCheck.Box} {p : Params nx}
    (hp : NetSound.InBox Bx p) {Y : List Iv} (hY : Y.length = n) {v : Fin n → ℝ}
    (hv : InR (loF n Y) (hiF n Y) v) (pol : Pol) (t : Node n r) :
    InFx (match pol with
      | .n => tv N Bx Y t
      | .p => negIv (tv N Bx Y t)) (sgn pol * volt N p v t) := by
  have h := tv_sound N hp hY hv t
  cases pol with
  | n => simp only [sgn, one_mul]; exact h
  | p =>
    simp only [InFx, negIv, sgn, NetSound.ofFx_neg, neg_one_mul]
    constructor <;> linarith [h.1, h.2]

/-- The model drain current of a MOS of the netlist on a node box lies in `drainCurG`. -/
theorem drainCurG_sound (Kt : ContractS Md C) (N : Netlist n r nx) {Bx : NetCheck.Box}
    {p : Params nx} (ht0 : t0Ok N = true) (hpre : leafPre N Bx = true)
    (hp : NetSound.InBox Bx p) (hmu : ∀ pol, 0 ≤ (Bx.getD (polBase pol) (0, 0)).1)
    (hmos : N.mosList.all mosOk = true) (hdev : devsOkG C (prepG C N Bx (leafTheta N Bx)) = true)
    {Y : List Iv} (hY : Y.length = n) {v : Fin n → ℝ} (hv : InR (loF n Y) (hiF n Y) v)
    {nm : String} {md : ModelId} {pol : Pol} {d g s b : Node n r} {wl l : ℚ}
    (he : Elem.mos nm md pol d g s b wl l ∈ N.elems) :
    InFx (drainCurG C N Bx Y pol d g s b (C.num (devInS C.nq N Bx (leafTheta N Bx) pol wl l)))
      (mosDrainCurM Md (devP Md N p pol wl l) pol p.T (volt N p v d) (volt N p v g)
        (volt N p v s) (volt N p v b)) := by
  obtain ⟨hl, hwl, _⟩ := mos_ok_of_mem hmos he
  have hdi := devInS_ok C.nq N ht0 hpre hp (hmu pol) hwl hl (pol := pol)
  have hok := devsOkG_mem hdev he
  have hc := Kt.cur_mem _ _ _ _ _ hdi hok _ _ _ _ _ _ _ _ (normG_sound N hp hY hv pol d)
    (normG_sound N hp hY hv pol g) (normG_sound N hp hY hv pol s) (normG_sound N hp hY hv pol b)
  have hP : devP Md N p pol wl l = Md.bind (procSlots p pol) (techVals C.nq N p pol) wl l
      ((N.T0 : ℚ) : ℝ) := by
    rw [Kt.nq_eq]; rfl
  rw [show (devInS C.nq N Bx (leafTheta N Bx) pol wl l).wl = wl from rfl,
    show (devInS C.nq N Bx (leafTheta N Bx) pol wl l).l = l from rfl] at hc
  rw [hP]
  simp only [drainCurG, normG, mosDrainCurM]
  cases pol with
  | n =>
    simp only [sgn, one_mul] at hc ⊢
    exact hc
  | p =>
    simp only [InFx, sgn, neg_one_mul, negIv, NetSound.ofFx_neg] at hc ⊢
    constructor <;> linarith [hc.1, hc.2]

/-- One element's term of row `i`. -/
theorem rowTermG_sound (Kt : ContractS Md C) (N : Netlist n r nx) {Bx : NetCheck.Box}
    {p : Params nx} (ht0 : t0Ok N = true) (hpre : leafPre N Bx = true)
    (hp : NetSound.InBox Bx p) (hmu : ∀ pol, 0 ≤ (Bx.getD (polBase pol) (0, 0)).1)
    (hmos : N.mosList.all mosOk = true) (hres : N.elems.all resOk = true)
    (hdev : devsOkG C (prepG C N Bx (leafTheta N Bx)) = true)
    {Y : List Iv} (hY : Y.length = n) {v : Fin n → ℝ} (hv : InR (loF n Y) (hiF n Y) v)
    {i : ℕ} (hi : i < n) {e : Elem n r nx} (he : e ∈ N.elems) {acc : Iv} {A : ℝ}
    (hA : ofFx acc.1 ≤ A ∧ A ≤ ofFx acc.2) :
    ofFx (rowTermG C N Bx Y i acc (prepOneG C N Bx (leafTheta N Bx) e)).1 ≤
        A + elemOutM Md N p (volt N p v) ⟨i, hi⟩ e ∧
      A + elemOutM Md N p (volt N p v) ⟨i, hi⟩ e ≤
        ofFx (rowTermG C N Bx Y i acc (prepOneG C N Bx (leafTheta N Bx) e)).2 := by
  cases e with
  | mos nm md pol d g s b wl l =>
    have hI := drainCurG_sound Kt N ht0 hpre hp hmu hmos hdev hY hv he
    simp only [prepOneG, rowTermG, elemOutM, ite_onI _ hi]
    by_cases hds : (onI d i == onI s i) = true
    · rw [if_pos hds]
      have : onI d i = onI s i := by simpa using hds
      rw [this, sub_self, add_zero]
      exact hA
    · rw [if_neg hds]
      exact rowAdd_sound hA hI
  | res nm a b g =>
    have hg : 0 < g.num := by
      have := List.all_eq_true.1 hres _ he
      simpa [resOk] using this
    have hx := resCur_sound N hp hY hv a b hg
    have e : ((if a = .free ⟨i, hi⟩ then (g : ℝ) * (volt N p v a - volt N p v b) else 0) +
        (if b = .free ⟨i, hi⟩ then (g : ℝ) * (volt N p v b - volt N p v a) else 0)) =
        (if onI a i = true then (g : ℝ) * (volt N p v a - volt N p v b) else 0) -
        (if onI b i = true then (g : ℝ) * (volt N p v a - volt N p v b) else 0) := by
      rw [ite_onI _ hi, ite_onI _ hi]
      split_ifs <;> ring
    simp only [prepOneG, rowTermG, elemOutM]
    rw [e]
    by_cases hab : (onI a i == onI b i) = true
    · rw [if_pos hab]
      have : onI a i = onI b i := by simpa using hab
      rw [this, sub_self, add_zero]
      exact hA
    · rw [if_neg hab]
      exact rowAdd_sound hA hx
  | isrc nm a b val =>
    have hx := srcIv_sound hp val
    simp only [prepOneG, rowTermG, elemOutM, ite_onI _ hi]
    exact rowAdd_sound hA hx
  | cap nm a b c =>
    simp only [prepOneG, rowTermG, elemOutM, add_zero]
    exact hA

theorem rowFoldG_sound (Kt : ContractS Md C) (N : Netlist n r nx) {Bx : NetCheck.Box}
    {p : Params nx} (ht0 : t0Ok N = true) (hpre : leafPre N Bx = true)
    (hp : NetSound.InBox Bx p) (hmu : ∀ pol, 0 ≤ (Bx.getD (polBase pol) (0, 0)).1)
    (hmos : N.mosList.all mosOk = true) (hres : N.elems.all resOk = true)
    (hdev : devsOkG C (prepG C N Bx (leafTheta N Bx)) = true)
    {Y : List Iv} (hY : Y.length = n) {v : Fin n → ℝ} (hv : InR (loF n Y) (hiF n Y) v)
    {i : ℕ} (hi : i < n) :
    ∀ (es : List (Elem n r nx)) (acc : Iv) (A : ℝ), (∀ e ∈ es, e ∈ N.elems) →
      (ofFx acc.1 ≤ A ∧ A ≤ ofFx acc.2) →
      ofFx ((es.map (prepOneG C N Bx (leafTheta N Bx))).foldl (rowTermG C N Bx Y i) acc).1 ≤
          A + (es.map fun e => elemOutM Md N p (volt N p v) ⟨i, hi⟩ e).sum ∧
        A + (es.map fun e => elemOutM Md N p (volt N p v) ⟨i, hi⟩ e).sum ≤
          ofFx ((es.map (prepOneG C N Bx (leafTheta N Bx))).foldl (rowTermG C N Bx Y i) acc).2
  | [], acc, A, _, hA => by simpa using hA
  | e :: es, acc, A, hes, hA => by
    have h1 := rowTermG_sound Kt N ht0 hpre hp hmu hmos hres hdev hY hv hi
      (hes e (List.mem_cons_self)) hA
    have h2 := rowFoldG_sound Kt N ht0 hpre hp hmu hmos hres hdev hY hv hi es _ _
      (fun e' he' => hes e' (List.mem_cons_of_mem _ he')) h1
    simp only [List.map_cons, List.foldl_cons, List.sum_cons]
    rw [← add_assoc]
    exact h2

/-- The row interval encloses the model residual row on the node box. -/
theorem rowIvG_sound (Kt : ContractS Md C) (N : Netlist n r nx) {Bx : NetCheck.Box}
    {p : Params nx} (ht0 : t0Ok N = true) (hpre : leafPre N Bx = true)
    (hp : NetSound.InBox Bx p) (hmu : ∀ pol, 0 ≤ (Bx.getD (polBase pol) (0, 0)).1)
    (hmos : N.mosList.all mosOk = true) (hres : N.elems.all resOk = true)
    (hdev : devsOkG C (prepG C N Bx (leafTheta N Bx)) = true)
    {Y : List Iv} (hY : Y.length = n) {v : Fin n → ℝ} (hv : InR (loF n Y) (hiF n Y) v)
    {i : ℕ} (hi : i < n) :
    InFx (rowIvG C N Bx (prepG C N Bx (leafTheta N Bx)) Y i) (residualM Md N p v ⟨i, hi⟩) := by
  have hrow := rowFoldG_sound Kt N ht0 hpre hp hmu hmos hres hdev hY hv hi N.elems (0, 0) 0
    (fun _ h => h) (by simp [NetSound.ofFx_def])
  rw [zero_add] at hrow
  exact hrow

/-- `exclOkG` excludes zeros of row `i` on the node box (`exclStage` over a record). -/
theorem exclStageG (Kt : ContractS Md C) (N : Netlist n r nx) {Bx : NetCheck.Box}
    {p : Params nx} (ht0 : t0Ok N = true) (hpre : leafPre N Bx = true)
    (hp : NetSound.InBox Bx p) (hmu : ∀ pol, 0 ≤ (Bx.getD (polBase pol) (0, 0)).1)
    (hmos : N.mosList.all mosOk = true) (hres : N.elems.all resOk = true)
    (hdev : devsOkG C (prepG C N Bx (leafTheta N Bx)) = true)
    {Y : List Iv} (hY : Y.length = n) {i : ℕ} (hi : i < n)
    (hx : exclOkG C N Bx (prepG C N Bx (leafTheta N Bx)) Y i = true) :
    ∀ v, InR (loF n Y) (hiF n Y) v → residualM Md N p v ⟨i, hi⟩ ≠ 0 := by
  intro v hv h0
  simp only [exclOkG, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hx
  have hrow := rowIvG_sound Kt N ht0 hpre hp hmu hmos hres hdev hY hv hi
  rw [h0] at hrow
  rcases hx.2 with hlo | hhi
  · have := NetSound.ofFx_le.1 (show ofFx (rowIvG C N Bx (prepG C N Bx (leafTheta N Bx)) Y i).1 ≤
      ofFx 0 by rw [show ofFx 0 = 0 by simp [NetSound.ofFx_def]]; exact hrow.1)
    omega
  · have := NetSound.ofFx_le.1 (show ofFx 0 ≤ ofFx (rowIvG C N Bx (prepG C N Bx (leafTheta N Bx)) Y i).2
      by rw [show ofFx 0 = 0 by simp [NetSound.ofFx_def]]; exact hrow.2)
    omega

/-! ## Slopes over a record -/

/-- The slope intervals of an element on the region box `H` (from `slopeOneG`; zero for a
non-MOS or a rejected MOS, never used then). -/
noncomputable def slOfG (C : DevCheckS) (N : Netlist n r nx) (Bx : NetCheck.Box) (H : List Iv)
    (e : Elem n r nx) : Net.SlopeHull.TS :=
  match slopeOneG C N Bx H (prepOneG C N Bx (leafTheta N Bx) e) with
  | some (.mos _ _ _ pd pg ps) => ⟨(ofFx pd.1, ofFx pd.2), (ofFx pg.1, ofFx pg.2), (ofFx ps.1, ofFx ps.2)⟩
  | _ => ⟨(0, 0), (0, 0), (0, 0)⟩

/-- **The device contract on the region box** over a record (`DevOK2M`). -/
theorem devOK2M_of (Kt : ContractS Md C) (N : Netlist n r nx) {Bx : NetCheck.Box}
    {p : Params nx} (ht0 : t0Ok N = true) (hpre : leafPre N Bx = true)
    (hp : NetSound.InBox Bx p) (hmu : ∀ pol, 0 ≤ (Bx.getD (polBase pol) (0, 0)).1)
    (hmos : N.mosList.all mosOk = true) (hdev : devsOkG C (prepG C N Bx (leafTheta N Bx)) = true)
    {H : List Iv} (hH : H.length = n) (hlh : InR (loF n H) (hiF n H) (loF n H))
    (hhh : InR (loF n H) (hiF n H) (hiF n H)) (e : Elem n r nx) (he : e ∈ N.elems)
    (hs : ∃ x, slopeOneG C N Bx H (prepOneG C N Bx (leafTheta N Bx) e) = some x) :
    Net.SlopeHull.DevOK2M Md N p (loF n H) (hiF n H) (slOfG C N Bx H) e := by
  cases e with
  | mos nm md pol d g s b wl l =>
    obtain ⟨hl, hwl, _⟩ := mos_ok_of_mem hmos he
    have hdi := devInS_ok C.nq N ht0 hpre hp (hmu pol) hwl hl (pol := pol)
    have hok := devsOkG_mem hdev he
    have hP : devP Md N p pol wl l = Md.bind (procSlots p pol) (techVals C.nq N p pol) wl l
        ((N.T0 : ℚ) : ℝ) := by
      rw [Kt.nq_eq]; rfl
    obtain ⟨x, hx⟩ := hs
    simp only [prepOneG, slopeOneG] at hx
    split at hx
    · rename_i q hq
      have hsl : slOfG C N Bx H (.mos nm md pol d g s b wl l) =
          ⟨(ofFx q.1.1, ofFx q.1.2), (ofFx q.2.1.1, ofFx q.2.1.2), (ofFx q.2.2.1, ofFx q.2.2.2)⟩ := by
        simp only [slOfG, prepOneG, slopeOneG, hq]
      have tl := fun t => tv_sound N hp hH hlh t
      have th := fun t => tv_sound N hp hH hhh t
      have hvb := normG_sound N hp hH hlh pol b
      have hT := Kt.slope_ok _ _ _ _ _ hdi hok _ _ _ _ _ q hvb hq
      rw [show (devInS C.nq N Bx (leafTheta N Bx) pol wl l).wl = wl from rfl,
        show (devInS C.nq N Bx (leafTheta N Bx) pol wl l).l = l from rfl] at hT
      show Net.SlopeHull.TermSlope2 _ _ _ _ _ _ _ (slOfG C N Bx H _).d (slOfG C N Bx H _).g
        (slOfG C N Bx H _).s
      rw [hsl, hP]
      cases pol with
      | n =>
        simp only [normG, sgn, one_mul] at hT
        have hf : (fun vd vg vs => mosDrainCurM Md
            (Md.bind (procSlots p .n) (techVals C.nq N p .n) wl l ((N.T0 : ℚ) : ℝ)) .n p.T vd vg vs
              (volt N p (loF n H) b)) =
            fun vd vg vs => Md.cur (Md.bind (procSlots p .n) (techVals C.nq N p .n) wl l
              ((N.T0 : ℚ) : ℝ)) p.T vd vg vs (volt N p (loF n H) b) := by
          funext vd vg vs
          simp [mosDrainCurM, sgn]
        rw [hf]
        exact termSlope2_sub hT (tl d).1 (th d).2 (tl g).1 (th g).2 (tl s).1 (th s).2
      | p =>
        simp only [normG, sgn, negIv, NetSound.ofFx_neg, neg_one_mul] at hT
        have hf : (fun vd vg vs => mosDrainCurM Md
            (Md.bind (procSlots p .p) (techVals C.nq N p .p) wl l ((N.T0 : ℚ) : ℝ)) .p p.T vd vg vs
              (volt N p (loF n H) b)) =
            fun vd vg vs => -(fun vd vg vs => Md.cur (Md.bind (procSlots p .p) (techVals C.nq N p .p)
              wl l ((N.T0 : ℚ) : ℝ)) p.T vd vg vs (-volt N p (loF n H) b)) (-vd) (-vg) (-vs) := by
          funext vd vg vs
          simp [mosDrainCurM, sgn]
        rw [hf]
        exact termSlope2_sub (Net.SlopeHull.termSlope2_neg hT) (tl d).1 (th d).2 (tl g).1 (th g).2
          (tl s).1 (th s).2
    · exact absurd hx (by simp)
  | res => trivial
  | isrc => trivial
  | cap => trivial

theorem slopeElemsG_spec (N : Netlist n r nx) (B : NetCheck.Box) (H : List Iv) :
    ∀ (es : List (EG C n r)) (ss : List (SNum n r)), slopeElemsG C N B H es = some ss →
      List.Forall₂ (fun e x => slopeOneG C N B H e = some x) es ss
  | [], ss, h => by
    simp only [slopeElemsG, Option.some.injEq] at h
    subst h; exact List.Forall₂.nil
  | e :: es, ss, h => by
    simp only [slopeElemsG] at h
    split at h
    · rename_i x xs hx hxs
      simp only [Option.some.injEq] at h
      subst h
      exact List.Forall₂.cons hx (slopeElemsG_spec N B H es xs hxs)
    · exact absurd h (by simp)

/-- One element's term of slope entry `(i, j)` against `eLo2`/`eHi2`. -/
theorem entryTermG_sound (N : Netlist n r nx) (Bx : NetCheck.Box) (H : List Iv)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hres : N.elems.all resOk = true) {e : Elem n r nx}
    (he : e ∈ N.elems) {x : SNum n r}
    (hx : slopeOneG C N Bx H (prepOneG C N Bx (leafTheta N Bx) e) = some x) (acc : Iv) :
    ofFx (entryTerm i j acc x).1 ≤ ofFx acc.1 + Net.SlopeHull.eLo2 (slOfG C N Bx H) ⟨i, hi⟩ ⟨j, hj⟩ e ∧
      ofFx acc.2 + Net.SlopeHull.eHi2 (slOfG C N Bx H) ⟨i, hi⟩ ⟨j, hj⟩ e ≤ ofFx (entryTerm i j acc x).2 := by
  cases e with
  | mos nm md pol d g s b wl l =>
    simp only [prepOneG, slopeOneG] at hx
    split at hx
    · rename_i q hq
      simp only [Option.some.injEq] at hx
      subst hx
      have hsl : slOfG C N Bx H (.mos nm md pol d g s b wl l) =
          ⟨(ofFx q.1.1, ofFx q.1.2), (ofFx q.2.1.1, ofFx q.2.1.2), (ofFx q.2.2.1, ofFx q.2.2.2)⟩ := by
        simp only [slOfG, prepOneG, slopeOneG, hq]
      have hσ : ((States.ind d i - States.ind s i : ℤ) : ℝ) = onN ⟨i, hi⟩ d - onN ⟨i, hi⟩ s := by
        push_cast; rw [ind_cast d hi, ind_cast s hi]
      simp only [entryTerm, Net.SlopeHull.eLo2, Net.SlopeHull.eHi2, hsl,
        Net.SlopeHull.colLo, Net.SlopeHull.colHi]
      by_cases h0 : (States.ind d i - States.ind s i == 0) = true
      · simp only [h0, ↓reduceIte]
        have h0' : States.ind d i - States.ind s i = 0 := by simpa using h0
        have hσ0 : onN ⟨i, hi⟩ d - onN ⟨i, hi⟩ s = 0 := by rw [← hσ, h0']; simp
        rw [hσ0]; simp
      · simp only [h0, ↓reduceIte, Bool.false_eq_true]
        have a1 := termAdd_sound (acc := acc) (sig := States.ind d i - States.ind s i) (t := d)
          (p := q.1) hj
        have a2 := termAdd_sound (acc := termAdd acc (States.ind d i - States.ind s i) d j q.1)
          (sig := States.ind d i - States.ind s i) (t := g) (p := q.2.1) hj
        have a3 := termAdd_sound (acc := termAdd (termAdd acc (States.ind d i - States.ind s i) d j q.1)
          (States.ind d i - States.ind s i) g j q.2.1) (sig := States.ind d i - States.ind s i) (t := s)
          (p := q.2.2) hj
        rw [a3.1, a2.1, a1.1, a3.2, a2.2, a1.2]
        -- the row factor is `±1`
        have hd01 : States.ind d i = 0 ∨ States.ind d i = 1 := by
          simp only [States.ind]; split_ifs <;> simp
        have hs01 : States.ind s i = 0 ∨ States.ind s i = 1 := by
          simp only [States.ind]; split_ifs <;> simp
        have h0' : States.ind d i - States.ind s i ≠ 0 := by simpa using h0
        rcases hd01 with hd | hd <;> rcases hs01 with hs | hs
        · exact absurd (by rw [hd, hs]; rfl) h0'
        · -- σ = −1
          have hsg : States.ind d i - States.ind s i = -1 := by rw [hd, hs]; rfl
          have hσ1 : onN ⟨i, hi⟩ d - onN ⟨i, hi⟩ s = -1 := by rw [← hσ, hsg]; simp
          rw [hσ1, hsg]
          simp only [sgnIv, show ¬ (0 : ℤ) < -1 by decide, ↓reduceIte, negIv, NetSound.ofFx_neg,
            show ¬ (0 : ℝ) ≤ -1 by norm_num]
          constructor <;> linarith
        · -- σ = 1
          have hsg : States.ind d i - States.ind s i = 1 := by rw [hd, hs]; rfl
          have hσ1 : onN ⟨i, hi⟩ d - onN ⟨i, hi⟩ s = 1 := by rw [← hσ, hsg]; simp
          rw [hσ1, hsg]
          simp only [sgnIv, show (0 : ℤ) < 1 by decide, ↓reduceIte, show (0 : ℝ) ≤ 1 by norm_num]
          constructor <;> linarith
        · exact absurd (by rw [hd, hs]; rfl) h0'
    · exact absurd hx (by simp)
  | res nm a b g =>
    simp only [prepOneG, slopeOneG, Option.some.injEq] at hx
    subst hx
    have hg : 0 < g.num := by
      have := List.all_eq_true.1 hres _ he
      simpa [resOk] using this
    have hgc : (g : ℝ) = (g.num : ℝ) / (g.den : ℝ) := by rw [Rat.cast_def]
    have hgd : (0 : ℤ) < (g.den : ℤ) := by exact_mod_cast g.den_pos
    set c := States.ind a i * (States.ind a j - States.ind b j) +
      States.ind b i * (States.ind b j - States.ind a j) with hc
    have hcr : (c : ℝ) = onN ⟨i, hi⟩ a * (onN ⟨j, hj⟩ a - onN ⟨j, hj⟩ b) +
        onN ⟨i, hi⟩ b * (onN ⟨j, hj⟩ b - onN ⟨j, hj⟩ a) := by
      rw [hc]; push_cast; rw [ind_cast a hi, ind_cast b hi, ind_cast a hj, ind_cast b hj]
    simp only [entryTerm, Net.SlopeHull.eLo2, Net.SlopeHull.eHi2, ← hc, ← hcr]
    have e1 : ((c * g.num * NetCheck.D : ℤ) : ℝ) / (g.den : ℤ) / 10 ^ 12 = (g : ℝ) * c := by
      rw [hgc, NetSound.D_eq]; push_cast; field_simp <;> norm_num
    by_cases h0 : (c == 0) = true
    · simp only [h0, ↓reduceIte]
      have : c = 0 := by simpa using h0
      simp [this]
    · simp only [h0, ↓reduceIte, Bool.false_eq_true]
      simp only [addIv, NetSound.ofFx_add]
      constructor
      · have := floorDiv_ofFx (c * g.num * NetCheck.D) (g.den : ℤ) hgd
        rw [e1] at this; linarith
      · have := ceilDiv_ofFx (c * g.num * NetCheck.D) (g.den : ℤ) hgd
        rw [e1] at this; linarith
  | isrc nm a b val =>
    simp only [prepOneG, slopeOneG, Option.some.injEq] at hx
    subst hx
    simp [entryTerm, Net.SlopeHull.eLo2, Net.SlopeHull.eHi2]
  | cap nm a b c =>
    simp only [prepOneG, slopeOneG, Option.some.injEq] at hx
    subst hx
    simp [entryTerm, Net.SlopeHull.eLo2, Net.SlopeHull.eHi2]

theorem entryFoldG_sound (N : Netlist n r nx) (Bx : NetCheck.Box) (H : List Iv)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hres : N.elems.all resOk = true) :
    ∀ (es : List (Elem n r nx)) (ss : List (SNum n r)), (∀ e ∈ es, e ∈ N.elems) →
      List.Forall₂ (fun e x => slopeOneG C N Bx H (prepOneG C N Bx (leafTheta N Bx) e) = some x) es ss →
      ∀ acc : Iv,
      ofFx (ss.foldl (entryTerm i j) acc).1 ≤
          ofFx acc.1 + (es.map (Net.SlopeHull.eLo2 (slOfG C N Bx H) ⟨i, hi⟩ ⟨j, hj⟩)).sum ∧
        ofFx acc.2 + (es.map (Net.SlopeHull.eHi2 (slOfG C N Bx H) ⟨i, hi⟩ ⟨j, hj⟩)).sum ≤
          ofFx (ss.foldl (entryTerm i j) acc).2
  | [], [], _, _, acc => by simp
  | e :: es, x :: ss, hes, List.Forall₂.cons hx hrest, acc => by
    have h1 := entryTermG_sound N Bx H hi hj hres (hes e (List.mem_cons_self)) hx acc
    have h2 := entryFoldG_sound N Bx H hi hj hres es ss (fun e' he' => hes e' (List.mem_cons_of_mem _ he'))
      hrest (entryTerm i j acc x)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]


/-! ## One state, the leaf, the check (over a record) -/

theorem checkNTreeG_holds (N : Netlist n r nx) (Bx : NetCheck.Box) (es : List (EG C n r))
    (hs : List Hull) (K : ℕ) (hK : hs.length = K)
    (P : (Fin n → ℝ) → (Fin n → ℝ) → Tag n K → Prop)
    (hexcl : ∀ (Y : List Iv) (i : ℕ) (hi : i < n), Y.length = n → exclOkG C N Bx es Y i = true →
      P (loF n Y) (hiF n Y) (.excl ⟨i, hi⟩))
    (hins : ∀ (Y : List Iv) (k : ℕ) (hk : k < K) (h : Hull), Y.length = n → hs[k]? = some h →
      insideOk h.cmin h.cmax h.wide Y = true → P (loF n Y) (hiF n Y) (.inside ⟨k, hk⟩)) :
    ∀ (f : ℕ) (x : NTree) (Y : List Iv), Y.length = n → checkNTreeG C N Bx es hs f x Y = true →
      (ntreeX n K x).Holds P (loF n Y) (hiF n Y)
  | _, .excl i, Y, hY, h => by
    have hi : i < n := by
      simp only [checkNTreeG, exclOkG, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    simp only [ntreeX, hi, ↓reduceDIte, XTree.Holds]
    exact hexcl Y i hi hY (by simpa [checkNTreeG] using h)
  | _, .inside k, Y, hY, h => by
    simp only [checkNTreeG] at h
    split at h
    · rename_i hh hk
      have hkK : k < K := by
        have := (List.getElem?_eq_some_iff.1 hk).1
        omega
      simp only [ntreeX, hkK, ↓reduceDIte, XTree.Holds]
      exact hins Y k hkK hh hY hk h
    · exact absurd h (by simp)
  | 0, .split _ _ _ _, _, _, h => by simp [checkNTreeG] at h
  | f + 1, .split i c lo hi, Y, hY, h => by
    simp only [checkNTreeG] at h
    split at h
    · rename_i p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hin, hpc⟩, hcp⟩, hlo⟩, hhi⟩ := h
      have hiY : i < Y.length := (List.getElem?_eq_some_iff.1 hp).1
      have hpY : Y[i] = p := (List.getElem?_eq_some_iff.1 hp).2
      have hl1 : (Y.set i (p.1, c)).length = n := by simp [hY]
      have hl2 : (Y.set i (c, p.2)).length = n := by simp [hY]
      have hlo' := checkNTreeG_holds N Bx es hs K hK P hexcl hins f lo _ hl1 hlo
      have hhi' := checkNTreeG_holds N Bx es hs K hK P hexcl hins f hi _ hl2 hhi
      have eLo : loF n Y ⟨i, hin⟩ = ofFx p.1 := by
        simp [loF, List.getD_eq_getElem?_getD, hp]
      have eHi : hiF n Y ⟨i, hin⟩ = ofFx p.2 := by
        simp [hiF, List.getD_eq_getElem?_getD, hp]
      simp only [ntreeX, hin, ↓reduceDIte, XTree.Holds]
      refine ⟨by rw [eLo]; exact NetSound.ofFx_le.2 hpc, by rw [eHi]; exact NetSound.ofFx_le.2 hcp,
        ?_, ?_⟩
      · rw [loF_set Y hin hiY, hiF_set Y hin hiY, ← eLo, update_self_eq] at hlo'
        exact hlo'
      · rw [loF_set Y hin hiY, hiF_set Y hin hiY, ← eHi, update_self_eq] at hhi'
        exact hhi'
    · exact absurd h (by simp)


/-- The §14.7 rows on `[c0, c0]` enclose the residual at the centre. -/
theorem thin_rowG (Kt : ContractS Md C) (N : Netlist n r nx) {Bx : NetCheck.Box} {p : Params nx}
    (ht0 : t0Ok N = true) (hpre : leafPre N Bx = true)
    (hp : NetSound.InBox Bx p) (hmu : ∀ pol, 0 ≤ (Bx.getD (polBase pol) (0, 0)).1)
    (hmos : N.mosList.all mosOk = true) (hres : N.elems.all resOk = true)
    (hdev : devsOkG C (prepG C N Bx (leafTheta N Bx)) = true) {c0 : List ℤ} (hc : c0.length = n)
    (j : ℕ) (hj : j < n) :
    ofFx (rowIvG C N Bx (prepG C N Bx (leafTheta N Bx)) (thinBox c0) j).1 ≤ residualM Md N p (cOf n c0) ⟨j, hj⟩ ∧
      residualM Md N p (cOf n c0) ⟨j, hj⟩ ≤ ofFx (rowIvG C N Bx (prepG C N Bx (leafTheta N Bx)) (thinBox c0) j).2 := by
  have hY : (thinBox c0).length = n := by simp [thinBox, hc]
  have hv : InR (loF n (thinBox c0)) (hiF n (thinBox c0)) (cOf n c0) := fun k => by
    simp only [loF, hiF, cOf, thin_getD]
    exact ⟨le_rfl, le_rfl⟩
  have hrow := rowFoldG_sound Kt N ht0 hpre hp hmu hmos hres hdev hY hv hj N.elems (0, 0) 0
    (fun _ h => h) (by simp [NetSound.ofFx_def])
  have e : rowIvG C N Bx (prepG C N Bx (leafTheta N Bx)) (thinBox c0) j =
      (N.elems.map (prepOneG C N Bx (leafTheta N Bx))).foldl (rowTermG C N Bx (thinBox c0) j) (0, 0) := by
    rw [rowIvG, prepG_eq]
  rw [← e, zero_add] at hrow
  have hres' : residualM Md N p (cOf n c0) ⟨j, hj⟩ =
      (N.elems.map fun e => elemOutM Md N p (volt N p (cOf n c0)) ⟨j, hj⟩ e).sum := rfl
  rw [hres']
  exact hrow

/-- **The residual bound** over a record: `|(C·F(c0))_i| ≤ R_i / D²`. -/
theorem residual_realG (Kt : ContractS Md C) (N : Netlist n r nx) {Bx : NetCheck.Box} {p : Params nx}
    (ht0 : t0Ok N = true) (hpre : leafPre N Bx = true)
    (hp : NetSound.InBox Bx p) (hmu : ∀ pol, 0 ≤ (Bx.getD (polBase pol) (0, 0)).1)
    (hmos : N.mosList.all mosOk = true) (hres : N.elems.all resOk = true)
    (hdev : devsOkG C (prepG C N Bx (leafTheta N Bx)) = true) {c0 : List ℤ} (hc : c0.length = n)
    {Cm : List (List ℤ)} (hCl : Cm.length = n) {R : List ℤ}
    (hR : residualBoundG C N Bx (prepG C N Bx (leafTheta N Bx)) Cm c0 = some R) (i : Fin n) :
    |(crOf n Cm *ᵥ residualM Md N p (cOf n c0)) i| ≤ ((R.getD i.val 0 : ℤ) : ℝ) / 10 ^ 24 := by
  set F := (List.range n).map fun j => rowIvG C N Bx (prepG C N Bx (leafTheta N Bx)) (thinBox c0) j
  have hFl : F.length = n := by simp [F]
  have hFg : ∀ j < n, F.getD j (0, 0) = rowIvG C N Bx (prepG C N Bx (leafTheta N Bx)) (thinBox c0) j :=
    fun j hj => by simp [F, List.getD_eq_getElem?_getD, hj]
  set x : ℕ → ℝ := fun j => if h : j < n then 10 ^ 12 * residualM Md N p (cOf n c0) ⟨j, h⟩ else 0
  have hx : ∀ j < F.length, (((F.getD j (0, 0)).1 : ℤ) : ℝ) ≤ x j ∧
      x j ≤ (((F.getD j (0, 0)).2 : ℤ) : ℝ) := fun j hj => by
    rw [hFl] at hj
    rw [hFg j hj]
    obtain ⟨l, u⟩ := thin_rowG Kt N ht0 hpre hp hmu hmos hres hdev hc j hj
    simp only [x, hj, ↓reduceDIte]
    rw [NetSound.ofFx_def] at l u
    constructor
    · rw [div_le_iff₀ (by norm_num)] at l; linarith
    · rw [le_div_iff₀ (by norm_num)] at u; linarith
  have hiC : i.val < Cm.length := by rw [hCl]; exact i.isLt
  obtain ⟨-, hrow⟩ := resBound_spec F x hx Cm R hR
  obtain ⟨-, hb⟩ := hrow i.val hiC
  rw [hFl] at hb
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 24)]
  have e : (crOf n Cm *ᵥ residualM Md N p (cOf n c0)) i * 10 ^ 24 =
      ∑ j ∈ Finset.range n, (((Cm[i.val]'hiC).getD j 0 : ℤ) : ℝ) * x j := by
    simp only [Matrix.mulVec, dotProduct, crOf, Matrix.of_apply, NetSound.ofFx_def]
    rw [Finset.sum_mul, ← sum_fin_range n (fun j => (((Cm[i.val]'hiC).getD j 0 : ℤ) : ℝ) * x j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [x, j.isLt, ↓reduceDIte, Fin.eta, List.getD_eq_getElem _ _ hiC]
    ring
  calc |(crOf n Cm *ᵥ residualM Md N p (cOf n c0)) i| * 10 ^ 24
      = |(crOf n Cm *ᵥ residualM Md N p (cOf n c0)) i * 10 ^ 24| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 24)]
    _ ≤ _ := by rw [e]; exact hb

/-! ## One state over a record: exactly one solution in its box -/

/-- The three tests of a passing v2 record. -/
theorem stateOk2G_spec {N : Netlist n r nx} {Bx : NetCheck.Box} {es : List (EG C n r)}
    {rc : SRec2} {win : List Iv} (h : stateOk2G C N Bx es rc win = true) :
    widePos rc.wide = true ∧ windowOk win rc.c0 rc.c0 rc.wide = true ∧
      ∃ ss, slopeElemsG C N Bx (regionBox rc.c0 rc.c0 rc.wide) es = some ss ∧
        contractOk n rc.C (slopeMat ss) rc.wide = true ∧
        ∃ R, residualBoundG C N Bx es rc.C rc.c0 = some R ∧
          selfmapOk n rc.C (slopeMat ss) R rc.wide = true := by
  simp only [stateOk2G, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  split at h3
  · rename_i ss hss
    simp only [Bool.and_eq_true] at h3
    obtain ⟨hc, h4⟩ := h3
    split at h4
    · rename_i R hR
      exact ⟨ss, hss, hc, R, hR, h4⟩
    · exact absurd h4 (by simp)
  · exact absurd h3 (by simp)

/-- **One v2 state** over a record: exactly one DC solution in `c0 ± wide` at every parameter point of the
leaf. -/
theorem stage2G (Kt : ContractS Md C) (N : Netlist n r nx) (Bx : NetCheck.Box) (rc : SRec2) (ss : List (SNum n r))
    (R : List ℤ) (hmos : N.mosList.all mosOk = true)
    (hres : N.elems.all resOk = true) (ht0 : t0Ok N = true)
    (hmu : ∀ pol, 0 ≤ (Bx.getD (polBase pol) (0, 0)).1) (hpre : leafPre N Bx = true)
    (hdev : devsOkG C (prepG C N Bx (leafTheta N Bx)) = true) (hsh : shape2 n rc = true)
    (hwp : widePos rc.wide = true)
    (hss : slopeElemsG C N Bx (regionBox rc.c0 rc.c0 rc.wide) (prepG C N Bx (leafTheta N Bx)) = some ss)
    (hcon : contractOk n rc.C (slopeMat ss) rc.wide = true)
    (hR : residualBoundG C N Bx (prepG C N Bx (leafTheta N Bx)) rc.C rc.c0 = some R)
    (hsm : selfmapOk n rc.C (slopeMat ss) R rc.wide = true)
    (p : Params nx) (hp : (ibox (7 + nx) Bx).toBox.Mem p.toVec) :
    ∃! y, y ∈ tube (fun i : Fin n => ofFx (rc.wide.getD i.val 0)) ∧
      residualM Md N p (cOf n rc.c0 + y) = 0 := by
  obtain ⟨hcl, hwl, hCl⟩ := shape2_spec hsh
  set c := cOf n rc.c0
  set w : Fin n → ℝ := fun i => ofFx (rc.wide.getD i.val 0)
  set H := regionBox rc.c0 rc.c0 rc.wide
  obtain ⟨hHl, hHg⟩ := regionBox_spec hcl hcl hwl
  have hwpos : ∀ i : Fin n, 0 < rc.wide.getD i.val 0 := fun i => by
    have h1 : i.val < rc.wide.length := by rw [hwl]; exact i.isLt
    rw [List.getD_eq_getElem _ _ h1]
    simp only [widePos, List.all_eq_true, decide_eq_true_eq] at hwp
    exact hwp _ (List.getElem_mem _)
  have hw : ∀ i, 0 < w i := fun i => by
    show 0 < ofFx _
    rw [NetSound.ofFx_def]
    have : (0 : ℝ) < (rc.wide.getD i.val 0 : ℝ) := by exact_mod_cast hwpos i
    positivity
  have hHk : ∀ k : Fin n, loF n H k = c k - w k ∧ hiF n H k = c k + w k := fun k => by
    have hg : H.getD k.val (0, 0) =
        (rc.c0.getD k.val 0 - rc.wide.getD k.val 0, rc.c0.getD k.val 0 + rc.wide.getD k.val 0) :=
      hHg k.val k.isLt
    simp only [loF, hiF, w, c, cOf]
    rw [hg]
    simp only [NetSound.ofFx_sub, NetSound.ofFx_add]
    constructor <;> first | trivial | rfl
  have hH : ∀ k, loF n H k ≤ c k - w k ∧ c k + w k ≤ hiF n H k := fun k => by
    rw [(hHk k).1, (hHk k).2]
    exact ⟨le_rfl, le_rfl⟩
  have hlh : InR (loF n H) (hiF n H) (loF n H) := fun k =>
    ⟨le_rfl, by linarith [hH k, hw k]⟩
  have hhh : InR (loF n H) (hiF n H) (hiF n H) := fun k =>
    ⟨by linarith [hH k, hw k], le_rfl⟩
  have hF : List.Forall₂ (fun e x => slopeOneG C N Bx H (prepOneG C N Bx (leafTheta N Bx) e) = some x)
      N.elems ss := by
    have := slopeElemsG_spec N Bx H _ ss hss
    rw [prepG_eq, List.forall₂_map_left_iff] at this
    exact this
  have hdev2 : ∀ e ∈ N.elems, Net.SlopeHull.DevOK2M Md N p (loF n H) (hiF n H) (slOfG C N Bx H) e :=
    fun e he => devOK2M_of Kt N ht0 hpre hp hmu hmos hdev hHl hlh hhh e he (forall2_mem hF e he)
  have hbulk : ∀ e ∈ N.elems, BulkFixed e := fun e he => by
    cases e with
    | mos nm md pol d g s b wl l =>
      obtain ⟨_, _, hb⟩ := mos_ok_of_mem hmos he
      intro k hk
      subst hk
      simp [Node.idx] at hb
    | res => trivial
    | isrc => trivial
    | cap => trivial
  obtain ⟨hSl, hSr, hSg⟩ := slopeMat_spec ss
  set S := slopeMat ss
  have hent : ∀ i j : Fin n, sloOf n S i j ≤ Net.SlopeHull.sLo2 N (slOfG C N Bx H) i j ∧
      Net.SlopeHull.sHi2 N (slOfG C N Bx H) i j ≤ shiOf n S i j := fun i j => by
    have h := entryFoldG_sound N Bx H i.isLt j.isLt hres N.elems ss (fun _ h => h) hF (0, 0)
    simp only [sloOf, shiOf, Matrix.of_apply, hSg i.val j.val i.isLt j.isLt, Net.SlopeHull.sLo2,
      Net.SlopeHull.sHi2]
    have h0 : ofFx (0 : ℤ) = 0 := by simp [NetSound.ofFx_def]
    simp only [h0, zero_add] at h
    exact ⟨h.1, h.2⟩
  have hcr := contract_real rc.C S rc.wide hSl hSr hwl hwpos hcon
  have hself : ∀ i, |(crOf n rc.C *ᵥ residualM Md N p c) i| + ∑ k, bmOf n rc.C S i k * w k ≤ w i :=
    fun i => selfmap_real rc.C S R rc.wide hSl hSr hwl hsm i _
      (residual_realG Kt N ht0 hpre hp hmu hmos hres hdev hcl hCl hR i)
  exact Net.SlopeFix.existsUnique_of_netlist2M Md N p hw (slOfG C N Bx H) (crOf n rc.C) (bmOf n rc.C S)
    (sloOf n S) (shiOf n S) hH hbulk hdev2 (fun i j => (hent i j).1) (fun i j => (hent i j).2)
    (fun i k => le_refl _) (fun i => hcr i) hself

/-! ## Records and the leaf over a record -/


theorem checkRecs2G_spec (N : Netlist n r nx) (Bx : NetCheck.Box) (es : List (EG C n r)) :
    ∀ (recs : List SRec2) (ws : List (List Iv)) (acc hs : List Hull),
    checkRecs2G C N Bx es recs ws acc = some hs →
    hs = acc.reverse ++ recs.map hull2 ∧ recs.length = ws.length ∧
    ∀ k (h1 : k < recs.length) (h2 : k < ws.length),
      shape2 n recs[k] = true ∧ stateOk2G C N Bx es recs[k] ws[k] = true
  | [], [], acc, hs, h => by
    simp only [checkRecs2G, Option.some.injEq] at h
    subst h
    exact ⟨by simp, rfl, fun k h1 _ => absurd h1 (by simp)⟩
  | [], _ :: _, acc, hs, h => by simp [checkRecs2G] at h
  | _ :: _, [], acc, hs, h => by simp [checkRecs2G] at h
  | rc :: recs, win :: ws, acc, hs, h => by
    simp only [checkRecs2G] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨h1, h2⟩ := hc
      obtain ⟨e, hl, hk⟩ := checkRecs2G_spec N Bx es recs ws _ hs h
      refine ⟨?_, by simp [hl], fun k hk1 hk2 => ?_⟩
      · rw [e]
        simp [hull2, List.reverse_cons, List.append_assoc]
      · cases k with
        | zero => exact ⟨h1, h2⟩
        | succ k => exact hk k (by simpa using hk1) (by simpa using hk2)
    · exact absurd h (by simp)

/-- **One v2 leaf** over a record. -/
theorem leaf_sound_of2G (Kt : ContractS Md C) (N : Netlist n r nx) (R : Ranges nx) (B : List Interval)
    (W : List (List Interval)) (F : SFacts N R B W) (Bx : NetCheck.Box) (recs : List SRec2)
    (xt : NTree) (hmu : ∀ pol, 0 ≤ (Bx.getD (polBase pol) (0, 0)).1)
    (h : checkSLeaf2G C N (W.map fun w => w.map ivFix) (B.map ivFix) Bx recs xt = true) :
    StatesLeafSem2M Md N (ibox (7 + nx) Bx).toBox (boxF n B) (winF n W)
      (certOf2 recs xt (winF n W).length) := by
  simp only [checkSLeaf2G, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hpre, hlen⟩, hdev, hrest⟩ := h
  rw [List.length_map] at hlen
  split at hrest
  · rename_i hs hrecs
    obtain ⟨ehs, hlw, hk⟩ := checkRecs2G_spec N Bx (prepG C N Bx (leafTheta N Bx)) recs _ [] hs hrecs
    simp only [List.reverse_nil, List.nil_append] at ehs
    have hKW : (winF n W).length = W.length := winF_length W
    have hrec : ∀ k : Fin (winF n W).length, recAt2 recs k.val =
        recs[k.val]'(by rw [hlen, ← hKW]; exact k.isLt) := fun k => by
      simp only [recAt2]; exact List.getD_eq_getElem _ _ _
    have hk' : ∀ k : Fin (winF n W).length,
        shape2 n (recAt2 recs k.val) = true ∧
        stateOk2G C N Bx (prepG C N Bx (leafTheta N Bx)) (recAt2 recs k.val)
          ((W.map fun w => w.map ivFix)[k.val]'(by rw [List.length_map, ← hKW]; exact k.isLt)) =
            true := fun k => by
      rw [hrec k]
      exact hk k.val _ _
    intro p hp
    refine ⟨fun k => ?_, fun k i => ?_, ?_⟩
    · -- exactly one solution in each state's box
      obtain ⟨hsh, hok⟩ := hk' k
      obtain ⟨hwp, -, ss, hss, hcon, Rv, hR, hsm⟩ := stateOk2G_spec hok
      exact stage2G Kt N Bx (recAt2 recs k.val) ss Rv F.mos F.res F.t0 hmu hpre hdev hsh hwp hss
        hcon hR hsm p hp
    · -- the window
      obtain ⟨hsh, hok⟩ := hk' k
      obtain ⟨-, hwin, -⟩ := stateOk2G_spec hok
      obtain ⟨la, -, lw, hwi⟩ := windowOk_spec _ _ _ _ hwin
      have hkW : k.val < W.length := by rw [← hKW]; exact k.isLt
      have hwlen : (W[k.val]'hkW).length = n := F.wlen _ (List.getElem_mem _)
      have hv : i.val < ((W.map fun (w : List NetCheck.Interval) => w.map ivFix)[k.val]'(by simpa using hkW)).length := by
        simp [hwlen]
      have ha : i.val < (recAt2 recs k.val).c0.length := by rw [la]; exact hv
      have hw : i.val < (recAt2 recs k.val).wide.length := by rw [lw]; exact hv
      obtain ⟨c1, c2⟩ := hwi i.val hv ha ha hw
      simp only [List.getElem_map, ivFix] at c1 c2
      have hwe : ivExact ((W[k.val]'hkW)[i.val]'(by rw [hwlen]; exact i.isLt)) = true := by
        exact F.wexact _ (List.getElem_mem _) _ (List.getElem_mem _)
      have eW : (winF n W)[k] = boxF n (W[k.val]'hkW) := by
        simp only [winF]
        exact List.getElem_map (boxF n)
      rw [eW, boxF_eq hwlen i]
      show _ ≤ ofFx ((recAt2 recs k.val).c0.getD i.val 0) - ofFx ((recAt2 recs k.val).wide.getD i.val 0) ∧
        ofFx ((recAt2 recs k.val).c0.getD i.val 0) + ofFx ((recAt2 recs k.val).wide.getD i.val 0) ≤ _
      rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hw]
      constructor
      · rw [← ofFx_fixOf _ (exLo_of hwe)]
        have := NetSound.ofFx_le.2 c1
        rw [NetSound.ofFx_sub] at this
        linarith
      · rw [← ofFx_fixOf _ (exHi_of hwe)]
        have := NetSound.ofFx_le.2 c2
        rw [NetSound.ofFx_add] at this
        linarith
    · -- the node tree
      have hBlo : (fun i : Fin n => (((boxF n B i).lo : ℚ) : ℝ)) = loF n (B.map ivFix) := by
        funext i
        rw [boxF_eq F.blen i]
        simp only [loF, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by rw [F.blen]; exact i.isLt), Option.map_some, Option.getD_some, ivFix]
        exact (ofFx_fixOf _ (exLo_of (F.bexact _ (List.getElem_mem _)))).symm
      have hBhi : (fun i : Fin n => (((boxF n B i).hi : ℚ) : ℝ)) = hiF n (B.map ivFix) := by
        funext i
        rw [boxF_eq F.blen i]
        simp only [hiF, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by rw [F.blen]; exact i.isLt), Option.map_some, Option.getD_some, ivFix]
        exact (ofFx_fixOf _ (exHi_of (F.bexact _ (List.getElem_mem _)))).symm
      show (ntreeX n (winF n W).length xt).Holds _ _ _
      rw [hBlo, hBhi]
      have hsl : hs.length = (winF n W).length := by
        rw [ehs, List.length_map, hlen, hKW]
      refine checkNTreeG_holds N Bx (prepG C N Bx (leafTheta N Bx)) hs _ hsl _
        (fun Y i hi hY hx => ?_) (fun Y k hk hh hY hhk hin => ?_) Parse.maxSplits xt _
        (by simp [F.blen]) hrest
      · exact fun v hv => exclStageG Kt N F.t0 hpre hp hmu F.mos F.res hdev hY hi hx v hv
      · rw [ehs, List.getElem?_map] at hhk
        have hkr : k < recs.length := by rw [hlen, ← hKW]; exact hk
        rw [List.getElem?_eq_getElem hkr, Option.map_some, Option.some.injEq] at hhk
        subst hhk
        obtain ⟨la, -, lw, hii⟩ := insideOk_spec _ _ _ _ hin
        intro i
        have hrk : recAt2 recs k = recs[k] := by simp [recAt2, List.getD_eq_getElem?_getD, hkr]
        have hy : i.val < Y.length := by rw [hY]; exact i.isLt
        have ha : i.val < (hull2 recs[k]).cmin.length := by rw [la]; exact hy
        have hw : i.val < (hull2 recs[k]).wide.length := by rw [lw]; exact hy
        obtain ⟨c1, c2⟩ := hii i.val hy ha ha hw
        simp only [hull2] at c1 c2 ha hw
        show cOf n (recAt2 recs k).c0 i - ofFx ((recAt2 recs k).wide.getD i.val 0) ≤ loF n Y i ∧
          hiF n Y i ≤ cOf n (recAt2 recs k).c0 i + ofFx ((recAt2 recs k).wide.getD i.val 0)
        simp only [cOf, hrk, loF, hiF, List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hw,
          List.getD_eq_getElem _ _ hy]
        have h1 := NetSound.ofFx_le.2 c1
        have h2 := NetSound.ofFx_le.2 c2
        rw [NetSound.ofFx_sub] at h1
        rw [NetSound.ofFx_add] at h2
        constructor <;> linarith
  · exact absurd hrest (by simp)

/-! ## The parameter tree and the check over a record -/

theorem checkSTree2G_cover (N : Netlist n r nx) (Wx : List (List Iv)) (Bx : List Iv)
    (Lo : ℕ → ℤ) :
    ∀ (k : ℕ) (t : STree2) (B : NetCheck.Box), checkSTree2G C N Wx Bx k t B = true →
      B.length = 7 + nx → (∀ j, Lo j ≤ (B.getD j (0, 0)).1) → ∀ x, (ibox (7 + nx) B).toBox.Mem x →
      ∃ B' recs xt, checkSLeaf2G C N Wx Bx B' recs xt = true ∧ B'.length = 7 + nx ∧
        (∀ j, Lo j ≤ (B'.getD j (0, 0)).1) ∧ (ibox (7 + nx) B').toBox.Mem x
  | _, .leaf recs xt, B, h, hl, hL, x, hx =>
    ⟨B, recs, xt, by simpa [checkSTree2G] using h, hl, hL, hx⟩
  | 0, .split _ _ _ _, _, h, _, _, _, _ => by simp [checkSTree2G] at h
  | k + 1, .split dim cut lo hi, B, h, hl, hL, x, hx => by
    simp only [checkSTree2G, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    have hdim : dim < 7 + nx := hl ▸ hd
    rcases le_total (x ⟨dim, hdim⟩) (ofFx cut) with hxt | hxt
    · refine checkSTree2G_cover N Wx Bx Lo k lo _ hlo (by rw [lowerBox_length, hl])
        (fun j => by rw [lowerBox_lo]; exact hL j) x ?_
      rw [ibox_lowerBox B dim cut hd]
      intro j
      by_cases hj : j.val = dim
      · have hj' : j = ⟨dim, hdim⟩ := Fin.ext hj
        subst hj'
        simp only [IBox.toBox, IBox.lower]
        exact ⟨(hx _).1, by simpa using hxt⟩
      · simp only [IBox.toBox, IBox.lower, hj, ↓reduceIte]
        exact hx j
    · refine checkSTree2G_cover N Wx Bx Lo k hi _ hhi (by rw [upperBox_length, hl])
        (fun j => (hL j).trans (upperBox_lo hs j)) x ?_
      rw [ibox_upperBox B dim cut hd]
      intro j
      by_cases hj : j.val = dim
      · have hj' : j = ⟨dim, hdim⟩ := Fin.ext hj
        subst hj'
        simp only [IBox.toBox, IBox.upper]
        exact ⟨by simpa using hxt, (hx _).2⟩
      · simp only [IBox.toBox, IBox.upper, hj, ↓reduceIte]
        exact hx j

/-- **Soundness of `checkStates2G`** under a states contract: `AllStatesM`, no hypotheses beyond
the check. -/
theorem checkStates2G_soundM (Kt : ContractS Md C) (N : Netlist n r nx) (R : Ranges nx) (B : List Interval)
    (W : List (List Interval)) (t : STree2) (h : checkStates2G C N R B W t = true) :
    AllStatesM Md N R (boxF n B) (winF n W) := by
  simp only [checkStates2G, Bool.and_eq_true] at h
  obtain ⟨⟨-, hs⟩, ht⟩ := h
  have F := struct_facts hs
  refine allStates_of_leaves2M Md N R (boxF n B) (winF n W) F.apart F.sub
    (exists_in_of_rangesOk F.ranges) F.bwf (fun p hp => ?_)
  obtain ⟨B', recs, xt, hc, hl, hL, hm⟩ := checkSTree2G_cover N _ _
    (fun j => ((rootBox R).getD j (0, 0)).1) _ t (rootBox R) ht
    (rootBox_length F.ranges) (fun _ => le_rfl) p.toVec (rootBox_mem F.ranges p hp)
  exact ⟨(ibox (7 + nx) B').toBox, certOf2 recs xt _, hm,
    leaf_sound_of2G Kt N R B W F B' recs xt (fun pol => (root_mu F pol).trans (hL _)) hc⟩

/-- **Soundness of the v2 text form** (`NS2`) over a record: a passing `checkSCert2G C` gives
`AllStatesM Md` for every model `Md` the record meets the states contract of. -/
theorem checkSCert2G_soundM (Kt : ContractS Md C) (N : Netlist n r nx) (R : Ranges nx) (B : List Interval)
    (W : List (List Interval)) (s : String) (h : checkSCert2G C N R B W s = true) :
    AllStatesM Md N R (boxF n B) (winF n W) := by
  unfold checkSCert2G at h
  split at h
  · exact checkStates2G_soundM Kt N R B W _ h
  · exact absurd h (by simp)


/-! ## The reference record meets the contract -/

/-- `Level1T`'s leaf numbers enclose the reference model's record (`devIn` from a leaf input). -/
theorem l1num_in {di : DevInS} {s : ℕ → ℝ} {tc : List ℝ} {T0 T : ℝ}
    (h : DevInSOK di s tc T0 T) :
    DevIn (n := 0) (r := 0) (level1tModel.bind s tc di.wl di.l T0) T (l1dev (l1num di)) := by
  obtain ⟨hsl, hmu, hT, ht0, hθ, hth0, htc, hwl, hl⟩ := h
  obtain ⟨κ, lv, rest, rfl, hκ, hlv⟩ : ∃ κ lv rest, tc = κ :: lv :: rest ∧ (di.kappa : ℝ) = κ ∧
      TechSOK di.lam0 lv := by
    rcases htc with _ | ⟨hk, htc'⟩
    rcases htc' with _ | ⟨hlam, -⟩
    exact ⟨_, _, _, rfl, hk, hlam⟩
  have hmu' := hsl 0 (by norm_num)
  have hvt := hsl 1 (by norm_num)
  have het := hsl 2 (by norm_num)
  have hwl' : (0 : ℝ) < (di.wl : ℝ) := by exact_mod_cast Rat.num_pos.1 hwl
  have hwlc : (di.wl : ℝ) = (di.wl.num : ℝ) / (di.wl.den : ℝ) := by rw [Rat.cast_def]
  have hlc : (di.l : ℝ) = (di.l.num : ℝ) / (di.l.den : ℝ) := by rw [Rat.cast_def]
  have hld : (0 : ℝ) < (di.l.den : ℝ) := by exact_mod_cast di.l.den_pos
  have hln : (0 : ℝ) < (di.l.num : ℝ) := by exact_mod_cast hl
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨hvt.1, hvt.2⟩, ⟨het.1, het.2⟩, ⟨?_, ?_⟩⟩
  · -- kL ≤ kT
    simp only [l1dev, l1num, Level1T.kT, level1tModel]
    refine (floorDiv_ofFx _ _ (mul_pos (by exact_mod_cast di.wl.den_pos) NetSound.D_pos)).trans ?_
    have hmu0 : (0 : ℝ) ≤ ofFx (di.slots.getD 0 (0, 0)).1 := NetSound.ofFx_nonneg.2 hmu
    have hth0' : (0 : ℝ) ≤ ofFx di.th.1 := NetSound.ofFx_nonneg.2 hth0
    have e : (((di.slots.getD 0 (0, 0)).1 * di.wl.num * di.th.1 : ℤ) : ℝ) /
        ((di.wl.den * NetCheck.D : ℤ) : ℝ) / 10 ^ 12 =
        ofFx (di.slots.getD 0 (0, 0)).1 * (di.wl : ℝ) * ofFx di.th.1 := by
      rw [hwlc, NetSound.ofFx_def, NetSound.ofFx_def, NetSound.D_eq]
      push_cast
      field_simp
      norm_num
    rw [e]
    have h1 := mul_le_mul_of_nonneg_right hmu'.1 hwl'.le
    exact mul_le_mul h1 hθ.1 hth0' (mul_nonneg (hmu0.trans hmu'.1) hwl'.le)
  · -- kT ≤ kH
    simp only [l1dev, l1num, Level1T.kT, level1tModel]
    refine le_trans ?_ (ceilDiv_ofFx _ _ (mul_pos (by exact_mod_cast di.wl.den_pos) NetSound.D_pos))
    have hmu0 : (0 : ℝ) ≤ ofFx (di.slots.getD 0 (0, 0)).1 := NetSound.ofFx_nonneg.2 hmu
    have e : (((di.slots.getD 0 (0, 0)).2 * di.wl.num * di.th.2 : ℤ) : ℝ) /
        ((di.wl.den * NetCheck.D : ℤ) : ℝ) / 10 ^ 12 =
        ofFx (di.slots.getD 0 (0, 0)).2 * (di.wl : ℝ) * ofFx di.th.2 := by
      rw [hwlc, NetSound.ofFx_def, NetSound.ofFx_def, NetSound.D_eq]
      push_cast
      field_simp
      norm_num
    rw [e]
    have hθ0 : 0 ≤ Temp.theta T0 T := (NetSound.ofFx_nonneg.2 hth0).trans hθ.1
    have h1 := mul_le_mul_of_nonneg_right hmu'.2 hwl'.le
    exact mul_le_mul h1 hθ.2 hθ0 (mul_nonneg (hmu0.trans (hmu'.1.trans hmu'.2)) hwl'.le)
  · -- λ lower
    simp only [l1dev, l1num, level1tModel, List.getD_cons_succ, List.getD_cons_zero]
    cases hlz : di.lam0 with
    | q a =>
      rw [hlz] at hlv
      simp only [TechSOK] at hlv
      simp only [lamT]
      refine (floorDiv_ofFx _ _ (mul_pos (by exact_mod_cast a.den_pos) hl)).trans (le_of_eq ?_)
      rw [← hlv, hlc, Rat.cast_def a, NetSound.D_eq]
      push_cast
      field_simp
      norm_num
    | iv L =>
      rw [hlz] at hlv
      simp only [lamT]
      refine (floorDiv_ofFx _ _ hl).trans ?_
      rw [hlc, div_div_eq_mul_div]
      have e : ((L.1 * di.l.den : ℤ) : ℝ) / (di.l.num : ℝ) / 10 ^ 12 =
          ofFx L.1 * di.l.den / di.l.num := by
        rw [NetSound.ofFx_def]; push_cast; field_simp <;> norm_num
      rw [e]
      rw [div_le_iff₀ hln]
      have := mul_le_mul_of_nonneg_right hlv.1 hld.le
      calc ofFx L.1 * di.l.den ≤ lv * di.l.den := this
        _ = lv * di.l.den / di.l.num * di.l.num := by field_simp
  · -- λ upper
    simp only [l1dev, l1num, level1tModel, List.getD_cons_succ, List.getD_cons_zero]
    cases hlz : di.lam0 with
    | q a =>
      rw [hlz] at hlv
      simp only [TechSOK] at hlv
      simp only [lamT]
      refine le_trans (le_of_eq ?_) (ceilDiv_ofFx _ _ (mul_pos (by exact_mod_cast a.den_pos) hl))
      rw [← hlv, hlc, Rat.cast_def a, NetSound.D_eq]
      push_cast
      field_simp
      norm_num
    | iv L =>
      rw [hlz] at hlv
      simp only [lamT]
      refine le_trans ?_ (ceilDiv_ofFx _ _ hl)
      rw [hlc, div_div_eq_mul_div]
      have e : ((L.2 * di.l.den : ℤ) : ℝ) / (di.l.num : ℝ) / 10 ^ 12 =
          ofFx L.2 * di.l.den / di.l.num := by
        rw [NetSound.ofFx_def]; push_cast; field_simp <;> norm_num
      rw [e]
      rw [le_div_iff₀ hln]
      have := mul_le_mul_of_nonneg_right hlv.2 hld.le
      calc lv * di.l.den / di.l.num * di.l.num = lv * di.l.den := by field_simp
        _ ≤ ofFx L.2 * di.l.den := this
  · -- K lower
    simp only [l1dev, l1num, level1tModel, kDelta, List.getD_cons_zero]
    set kap := di.kappa
    have hkd : (0 : ℝ) < (kap.den : ℝ) := by exact_mod_cast kap.den_pos
    refine (floorDiv_ofFx _ _ (by exact_mod_cast kap.den_pos)).trans ?_
    rw [← hκ, ← ht0, Rat.cast_def kap]
    simp only [InFx, NetSound.ofFx_def] at hT ⊢
    push_cast
    rw [div_div, div_le_iff₀ (by positivity)]
    rcases le_total 0 (kap.num : ℝ) with hs | hs
    · have := mul_le_mul_of_nonneg_left
        (show (di.T.1 : ℝ) - di.T0 ≤ T * 10 ^ 12 - di.T0 by
          have := hT.1; rw [div_le_iff₀ (by positivity)] at this; linarith) hs
      have hmin := min_le_left ((kap.num : ℝ) * (di.T.1 - di.T0)) ((kap.num : ℝ) * (di.T.2 - di.T0))
      field_simp
      nlinarith [this, hmin]
    · have := mul_le_mul_of_nonpos_left
        (show T * 10 ^ 12 - di.T0 ≤ (di.T.2 : ℝ) - di.T0 by
          have := hT.2; rw [le_div_iff₀ (by positivity)] at this; linarith) hs
      have hmin := min_le_right ((kap.num : ℝ) * (di.T.1 - di.T0)) ((kap.num : ℝ) * (di.T.2 - di.T0))
      field_simp
      nlinarith [this, hmin]
  · -- K upper
    simp only [l1dev, l1num, level1tModel, kDelta, List.getD_cons_zero]
    set kap := di.kappa
    have hkd : (0 : ℝ) < (kap.den : ℝ) := by exact_mod_cast kap.den_pos
    refine le_trans ?_ (ceilDiv_ofFx _ _ (by exact_mod_cast kap.den_pos))
    rw [← hκ, ← ht0, Rat.cast_def kap]
    simp only [InFx, NetSound.ofFx_def] at hT ⊢
    push_cast
    rw [div_div, le_div_iff₀ (by positivity)]
    rcases le_total 0 (kap.num : ℝ) with hs | hs
    · have := mul_le_mul_of_nonneg_left
        (show T * 10 ^ 12 - di.T0 ≤ (di.T.2 : ℝ) - di.T0 by
          have := hT.2; rw [le_div_iff₀ (by positivity)] at this; linarith) hs
      have hmax := le_max_right ((kap.num : ℝ) * (di.T.1 - di.T0)) ((kap.num : ℝ) * (di.T.2 - di.T0))
      field_simp
      nlinarith [this, hmax]
    · have := mul_le_mul_of_nonpos_left
        (show (di.T.1 : ℝ) - di.T0 ≤ T * 10 ^ 12 - di.T0 by
          have := hT.1; rw [div_le_iff₀ (by positivity)] at this; linarith) hs
      have hmax := le_max_left ((kap.num : ℝ) * (di.T.1 - di.T0)) ((kap.num : ℝ) * (di.T.2 - di.T0))
      field_simp
      nlinarith [this, hmax]

theorem level1tS_ok {nm : L1Num} (h : level1tS.ok nm = true) :
    0 ≤ (l1dev nm).k.1 ∧ 0 ≤ (l1dev nm).lam.1 ∧ 0 ≤ (l1dev nm).eta.1 := by
  simpa [level1tS, l1dev, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

/-- **The reference record meets the states contract** (`corner` via `chan_in_corner`, `mvt` via
the hull, `termSlope2_chan`). -/
theorem level1tContractS : ContractS level1tModel level1tS where
  nq_eq := rfl
  cur_mem di s tc T0 T h hok d g s' b vd vg vs vb hd hg hs hb := by
    obtain ⟨hk0, hl0, he0⟩ := level1tS_ok (nm := l1num di) hok
    exact chan_in_corner (l1num_in h) hk0 hl0 he0 hd hg hs hb
  slope_ok di s tc T0 T h hok d g s' b vb q hvb hq := by
    obtain ⟨hk0, hl0, he0⟩ := level1tS_ok (nm := l1num di) hok
    have hd := l1num_in h
    have he1 : 0 ≤ 1 + ofFx (l1dev (l1num di)).eta.1 := by
      linarith [NetSound.ofFx_nonneg.2 he0]
    have he2 : 0 ≤ 1 + ofFx (l1dev (l1num di)).eta.2 := by
      linarith [NetSound.ofFx_nonneg.2 he0, hd.eta.1, hd.eta.2]
    have hOK := hullOK_of hd hk0 hl0 he0 hvb (d := d) (g := g) (s := s')
    have hT := Net.SlopeHull.termSlope2_chan _ T vb _ _ _ _ _ _ _ hOK
    obtain ⟨w1, w2, w3⟩ := mvt_wider (l1dev (l1num di)) d g s' b he1 he2 hq
    exact termSlope2_widen hT w1 w2 w3

/-! ## The reference instances (`level1tContractS`, bridge `BridgeStates2`) -/

/-- The §14.7 rows on `[c0, c0]` enclose the residual at the centre. -/
theorem thin_row (N : Netlist n r nx) {Bx : NetCheck.Box} {p : Params nx}
    (hBx : Bx.length = 7 + nx) (ht0 : t0Ok N = true) (hpre : leafPre N Bx = true)
    (hp : NetSound.InBox Bx p) (hmu : ∀ pol, 0 ≤ (Bx.getD (polBase pol) (0, 0)).1)
    (hmos : N.mosList.all mosOk = true) (hres : N.elems.all resOk = true)
    (hdev : devsOk (prep N Bx (leafTheta N Bx)) = true) {c0 : List ℤ} (hc : c0.length = n)
    (j : ℕ) (hj : j < n) :
    ofFx (rowIv N Bx (prep N Bx (leafTheta N Bx)) (thinBox c0) j).1 ≤ residual N p (cOf n c0) ⟨j, hj⟩ ∧
      residual N p (cOf n c0) ⟨j, hj⟩ ≤ ofFx (rowIv N Bx (prep N Bx (leafTheta N Bx)) (thinBox c0) j).2 := by
  have h := thin_rowG level1tContractS N ht0 hpre hp hmu hmos hres
    (by rw [prepG_level1tS, devsOkG_conv]; exact hdev) hc j hj
  rw [prepG_level1tS, rowIvG_conv] at h
  exact h

/-- **The residual bound**: `|(C·F(c0))_i| ≤ R_i / D²`. -/
theorem residual_real (N : Netlist n r nx) {Bx : NetCheck.Box} {p : Params nx}
    (hBx : Bx.length = 7 + nx) (ht0 : t0Ok N = true) (hpre : leafPre N Bx = true)
    (hp : NetSound.InBox Bx p) (hmu : ∀ pol, 0 ≤ (Bx.getD (polBase pol) (0, 0)).1)
    (hmos : N.mosList.all mosOk = true) (hres : N.elems.all resOk = true)
    (hdev : devsOk (prep N Bx (leafTheta N Bx)) = true) {c0 : List ℤ} (hc : c0.length = n)
    {C : List (List ℤ)} (hCl : C.length = n) {R : List ℤ}
    (hR : residualBound N Bx (prep N Bx (leafTheta N Bx)) C c0 = some R) (i : Fin n) :
    |(crOf n C *ᵥ residual N p (cOf n c0)) i| ≤ ((R.getD i.val 0 : ℤ) : ℝ) / 10 ^ 24 :=
  residual_realG level1tContractS N ht0 hpre hp hmu hmos hres
    (by rw [prepG_level1tS, devsOkG_conv]; exact hdev) hc hCl
    (by rw [prepG_level1tS, residualBoundG_conv]; exact hR) i

/-! ## One state: exactly one solution in its box -/

/-- The three tests of a passing v2 record. -/
theorem stateOk2_spec {N : Netlist n r nx} {Bx : NetCheck.Box} {es : List (ENum n r)}
    {rc : SRec2} {win : List Iv} (h : stateOk2 N Bx es rc win = true) :
    widePos rc.wide = true ∧ windowOk win rc.c0 rc.c0 rc.wide = true ∧
      ∃ ss, slopeElems N Bx (regionBox rc.c0 rc.c0 rc.wide) es = some ss ∧
        contractOk n rc.C (slopeMat ss) rc.wide = true ∧
        ∃ R, residualBound N Bx es rc.C rc.c0 = some R ∧
          selfmapOk n rc.C (slopeMat ss) R rc.wide = true := by
  have h' := stateOk2G_spec (C := level1tS) (es := es.map conv) (by rw [stateOk2G_conv]; exact h)
  simp only [slopeElemsG_conv, residualBoundG_conv] at h'
  exact h'

/-- **One v2 state**: exactly one DC solution in `c0 ± wide` at every parameter point of the
leaf. -/
theorem stage2 (N : Netlist n r nx) (Bx : NetCheck.Box) (rc : SRec2) (ss : List (SNum n r))
    (R : List ℤ) (hBx : Bx.length = 7 + nx) (hmos : N.mosList.all mosOk = true)
    (hres : N.elems.all resOk = true) (ht0 : t0Ok N = true)
    (hmu : ∀ pol, 0 ≤ (Bx.getD (polBase pol) (0, 0)).1) (hpre : leafPre N Bx = true)
    (hdev : devsOk (prep N Bx (leafTheta N Bx)) = true) (hsh : shape2 n rc = true)
    (hwp : widePos rc.wide = true)
    (hss : slopeElems N Bx (regionBox rc.c0 rc.c0 rc.wide) (prep N Bx (leafTheta N Bx)) = some ss)
    (hcon : contractOk n rc.C (slopeMat ss) rc.wide = true)
    (hR : residualBound N Bx (prep N Bx (leafTheta N Bx)) rc.C rc.c0 = some R)
    (hsm : selfmapOk n rc.C (slopeMat ss) R rc.wide = true)
    (p : Params nx) (hp : (ibox (7 + nx) Bx).toBox.Mem p.toVec) :
    ∃! y, y ∈ tube (fun i : Fin n => ofFx (rc.wide.getD i.val 0)) ∧
      residual N p (cOf n rc.c0 + y) = 0 :=
  stage2G level1tContractS N Bx rc ss R hmos hres ht0 hmu hpre
    (by rw [prepG_level1tS, devsOkG_conv]; exact hdev) hsh hwp
    (by rw [prepG_level1tS, slopeElemsG_conv]; exact hss) hcon
    (by rw [prepG_level1tS, residualBoundG_conv]; exact hR) hsm p hp

/-! ## Records and the leaf -/

theorem checkRecs2_spec (N : Netlist n r nx) (Bx : NetCheck.Box) (es : List (ENum n r)) :
    ∀ (recs : List SRec2) (ws : List (List Iv)) (acc hs : List Hull),
    checkRecs2 N Bx es recs ws acc = some hs →
    hs = acc.reverse ++ recs.map hull2 ∧ recs.length = ws.length ∧
    ∀ k (h1 : k < recs.length) (h2 : k < ws.length),
      shape2 n recs[k] = true ∧ stateOk2 N Bx es recs[k] ws[k] = true := by
  intro recs ws acc hs h
  have h' := checkRecs2G_spec (C := level1tS) N Bx (es.map conv) recs ws acc hs
    (by rw [checkRecs2G_conv]; exact h)
  simp only [stateOk2G_conv] at h'
  exact h'

/-- **One v2 leaf.** -/
theorem leaf_sound_of2 (N : Netlist n r nx) (R : Ranges nx) (B : List Interval)
    (W : List (List Interval)) (F : SFacts N R B W) (Bx : NetCheck.Box) (recs : List SRec2)
    (xt : NTree) (hBx : Bx.length = 7 + nx) (hmu : ∀ pol, 0 ≤ (Bx.getD (polBase pol) (0, 0)).1)
    (h : checkSLeaf2 N (W.map fun w => w.map ivFix) (B.map ivFix) Bx recs xt = true) :
    StatesLeafSem2 N (ibox (7 + nx) Bx).toBox (boxF n B) (winF n W)
      (certOf2 recs xt (winF n W).length) :=
  leaf_sound_of2G level1tContractS N R B W F Bx recs xt hmu
    (by rw [checkSLeaf2G_level1tS]; exact h)

/-! ## The parameter tree and the check -/

theorem checkSTree2_cover (N : Netlist n r nx) (Wx : List (List Iv)) (Bx : List Iv)
    (Lo : ℕ → ℤ) :
    ∀ (k : ℕ) (t : STree2) (B : NetCheck.Box), checkSTree2 N Wx Bx k t B = true →
      B.length = 7 + nx → (∀ j, Lo j ≤ (B.getD j (0, 0)).1) → ∀ x, (ibox (7 + nx) B).toBox.Mem x →
      ∃ B' recs xt, checkSLeaf2 N Wx Bx B' recs xt = true ∧ B'.length = 7 + nx ∧
        (∀ j, Lo j ≤ (B'.getD j (0, 0)).1) ∧ (ibox (7 + nx) B').toBox.Mem x := by
  intro k t B h hl hL x hx
  obtain ⟨B', recs, xt, hc, h1, h2, h3⟩ := checkSTree2G_cover (C := level1tS) N Wx Bx Lo k t B
    (by rw [checkSTree2G_level1tS]; exact h) hl hL x hx
  exact ⟨B', recs, xt, by rw [← checkSLeaf2G_level1tS]; exact hc, h1, h2, h3⟩

/-- **Soundness of `checkStates2`**, no hypotheses beyond the check. -/
theorem checkStates2_sound (N : Netlist n r nx) (R : Ranges nx) (B : List Interval)
    (W : List (List Interval)) (t : STree2) (h : checkStates2 N R B W t = true) :
    AllStates N R (boxF n B) (winF n W) :=
  (allStatesM_level1t N R _ _).1
    (checkStates2G_soundM level1tContractS N R B W t (by rw [checkStates2G_level1tS]; exact h))

/-- **Soundness of the v2 text form** (`NS2`). -/
theorem checkSCert2_sound (N : Netlist n r nx) (R : Ranges nx) (B : List Interval)
    (W : List (List Interval)) (s : String) (h : NetCheck.checkSCert2 N R B W s = true) :
    AllStates N R (boxF n B) (winF n W) :=
  (allStatesM_level1t N R _ _).1
    (checkSCert2G_soundM level1tContractS N R B W s (by rw [checkSCert2_level1tS]; exact h))

end NetSound.States
