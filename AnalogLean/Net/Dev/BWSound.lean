import AnalogLean.Net.Dev.BWSlice
import AnalogLean.Net.Dev.StabSound

/-!
# The closed-loop bandwidth and peaking check (spec §20) is sound

Over a device contract `Kt : Contract Md Cd` and a capacitance contract `Kc : ContractC Kt Mc`:
a passing `NetCheck.Dev.checkBWCert Cd N R Sp σ W s` gives, for every parameter point of the
ranges, the DC solution `v` of the §6 leaf containing it (with the spec and the isolation of the
DC theorem), `Net.StableAt2M Md Mc N p v σ` and `Net.MeetsBW2M Md Mc N p v W.src W.out f a b` at
that same `v` (`checkBWCert_soundM`); at the reference model `StableAt2` and `MeetsBW2`
(`checkBWCert_sound`).

Per leaf and point (`meetsBW2M_of_leaf`): every admissible pair `(C, c_u)` has `C` in the box
`capCcD ± capCrD` and `c_u` in `cucD ± curD` (`BWBox.lean`); every slice of the leaf encloses the
transfer function at its frequencies (`omegaMag_soundM`, `muMag_soundM`); `z₀` is the transfer at
`ω = 0` from the first `ω` slice; the `ω` slices cover `[0, 2π·f]` (the band test applies to
every slice meeting it: its start is below `2·3.1416·f`) and `[0, ω_m]`, the `μ` slices every
`ω > ω_m` (`inv_mem_tail`).
-/

namespace NetSound

open NetCheck Net Matrix Complex NetCheck.Dev

variable {n r nx : ℕ} {Md : DevModel} {Cd : DevCheck} (Kt : Contract Md Cd) {Mc : CapModel Md}
  (Kc : ContractC Kt Mc)

/-! ## One slice -/

/-- **A passing slice encloses the transfer function**, generic in the slice kind: if at every
point the checker's entries `A`, `bv` enclose the slice's matrix and right-hand side (for every
pair `(Cm, cu)` with `Pc`), the slice's `(ℓ, h)` bound `|z|²` of the transfer function. -/
theorem bwSlice_soundM {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} (k : Fin nx)
    (hk : ExtFree Md N k.val) (o : Fin n) (kind : SliceKind) (lo hi : ℝ)
    (A : List (ℕ × ℕ × NetCheck.Form)) (bv : List (ℕ × NetCheck.Form))
    (Pc : Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) → Prop) {p : Params nx} {y : Fin n → ℝ}
    (hpt : ∀ s, lo ≤ s → s ≤ hi → ∀ Cm cu, Pc Cm cu → ∃ σ'' : ℕ → ℝ, Val σ'' ∧
        JOK (n := n + n) (tubeLt N + 1) σ'' A
          (pmK kind (jacMM Kt N p L.regions ((leafCert N B L).centre N.T0 p + y)) Cm s) ∧
        ROK (n := n + n) (tubeLt N + 1) σ'' bv (fun I =>
          -bwR kind (extDerM Kt N p L.regions ((leafCert N B L).centre N.T0 p + y) k) cu s I))
    {lh : ℤ × ℤ} (hm : BW.sliceMag n (tubeLt N) o.val A bv = some lh)
    (hG : GuardsM Kt N p L.regions ((leafCert N B L).centre N.T0 p + y))
    {s : ℝ} (hlo : lo ≤ s) (hhi : s ≤ hi) (hs : kind = .mu → 0 < s)
    {Cm : Matrix (Fin n) (Fin n) ℝ} {cu : Fin n → ℝ} (hP : Pc Cm cu) :
    ∃ z, TransferAtCM Md N p ((leafCert N B L).centre N.T0 p + y) k o Cm cu (pmOmega kind s) z ∧
      (lh.1 : ℝ) / 10 ^ 24 ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ (lh.2 : ℝ) / 10 ^ 24 := by
  set Lt := tubeLt N
  unfold BW.sliceMag at hm
  split at hm
  · exact absurd hm (by simp)
  rename_i K hK
  split at hm
  · exact absurd hm (by simp)
  rename_i xu hxu
  obtain ⟨x, u⟩ := xu
  cases Option.some.inj hm
  obtain ⟨-, hl, hpos, hrows⟩ := pmEncl_spec hxu
  obtain ⟨hBq, hself⟩ := encl_rows (Lt := Lt) K x u lo hi A bv hl hrows
  obtain ⟨σ'', hσ'', hJA, hRB⟩ := hpt s hlo hhi Cm cu hP
  have hEB := encl_bounds hσ'' K x u lo hi hJA hRB
  obtain ⟨z, hz, hre, him⟩ := transferAtCM_of_slice Kt N p k hk o L.regions _ hG Cm cu kind s hs
    (encCert K x u lo hi) _ _ (gainW_pos (n := n + n) ⟨K, x, u⟩ hpos)
    (by show (9 / 10 : ℝ) < 1; norm_num) hBq hself hEB
  have hu0 : 0 ≤ u.getD o.val 0 := (hpos o.val (by omega)).le
  have hu1 : 0 ≤ u.getD (n + o.val) 0 := (hpos (n + o.val) (by omega)).le
  exact ⟨z, hz, magLH_sound hu0 hu1 hre him⟩

include Kc in
/-- The checker's source-coupling box at the rationals, entry by entry. -/
theorem cu_box_rat {N : Netlist n r nx} (k : Fin nx) (regs : List Region) {cu : Fin n → ℝ}
    (hcu : InCuBox (cucD Cd N k regs) (curD Cd N k regs) cu) (i : Fin n) :
    |cu i - (((Dev.cuCR Cd N k.val regs).1.getD i.val 0 : ℚ) : ℝ)| ≤
      (((Dev.cuCR Cd N k.val regs).2.getD i.val 0 : ℚ) : ℝ) := by
  rw [(cuCR_okM Kc N k regs i).1, (cuCR_okM Kc N k regs i).2]
  exact hcu i

include Kc in
/-- **An `ω` slice `[wa, wb]` of the bandwidth check.** -/
theorem omegaMag_soundM {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData}
    (hL : LeafOK N B L) (W : BWSpec n nx) (hk : ExtFree Md N W.src.val) {wa wb : ℕ}
    (hab : wa < wb) {lh : ℤ × ℤ}
    (hm : BW.omegaMag n (tubeLt N) W.out.val (Dev.circuitForms Cd N B L).jac
      (Dev.srcR Cd N W.src.val B L) (Dev.capCR Cd N L.regions).1 (Dev.capCR Cd N L.regions).2
      (Dev.cuCR Cd N W.src.val L.regions).1 (Dev.cuCR Cd N W.src.val L.regions).2 wa wb = some lh)
    {p : Params nx} (hp : InBox B p) {y : Fin n → ℝ} (hy : y ∈ tube (leafCert N B L).w)
    (hG : GuardsM Kt N p L.regions ((leafCert N B L).centre N.T0 p + y))
    {ω : ℝ} (hlo : (wa : ℝ) ≤ ω) (hhi : ω ≤ wb) {Cm : Matrix (Fin n) (Fin n) ℝ} {cu : Fin n → ℝ}
    (hC : InCapBox (capCcD Cd N L.regions) (capCrD Cd N L.regions) Cm)
    (hcu : InCuBox (cucD Cd N W.src L.regions) (curD Cd N W.src L.regions) cu) :
    ∃ z, TransferAtCM Md N p ((leafCert N B L).centre N.T0 p + y) W.src W.out Cm cu ω z ∧
      (lh.1 : ℝ) / 10 ^ 24 ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ (lh.2 : ℝ) / 10 ^ 24 := by
  have hCR := capCR_okM Kc N L.regions
  refine bwSlice_soundM Kt W.src hk W.out .omega wa wb _ _
    (fun Cm cu => InCapBox (capCcD Cd N L.regions) (capCrD Cd N L.regions) Cm ∧
      InCuBox (cucD Cd N W.src L.regions) (curD Cd N W.src L.regions) cu)
    (fun ω hlo hhi Cm cu hP => ?_) hm hG hlo hhi (fun h => nomatch h) ⟨hC, hcu⟩
  obtain ⟨hCm, hcum⟩ := hP
  set Lt := tubeLt N
  obtain ⟨σ', hσ', -, hJ, hP⟩ := jacParts_enclM Kt hL hp hy
  have hRk := extR_okM Kt hP W.src hk
  set wc : ℚ := ((wa + wb : ℕ) : ℚ) / 2
  set wr : ℚ := ((wb - wa : ℕ) : ℚ) / 2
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
  have hω0 : 0 ≤ ω := le_trans (by positivity) hlo
  have hR1 := sliceB_rok hRk hag
  have hR2 := cuOmega_rok (Lt := Lt) (σ := σ'') _ _ cu (cu_box_rat Kt Kc W.src L.regions hcum)
    wa wb hab ω hω0 hhi hσL (by rw [hσL]; exact hε1)
  refine ⟨σ'', hσ'', sliceA2_jok hJ (fun i k => (hCR i k).1) (fun i k => (hCR i k).2) hCm wa wb hab
    ω hag hσL (by rw [hσL]; exact hε1), (ROK.append hR1 hR2).congr (funext fun I => ?_)⟩
  simp only [Pi.add_apply, bwR, blkR, Function.comp_apply]
  generalize blkE.symm I = t
  cases t <;> simp

include Kc in
/-- **A `μ` slice `[ma, mb]·10⁻¹⁵` s of the bandwidth check**, at `ω = 1/μ`. -/
theorem muMag_soundM {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData}
    (hL : LeafOK N B L) (W : BWSpec n nx) (hk : ExtFree Md N W.src.val) {ma mb : ℕ}
    (hab : ma < mb) {lh : ℤ × ℤ}
    (hm : BW.muMag n (tubeLt N) W.out.val (Dev.circuitForms Cd N B L).jac
      (Dev.srcR Cd N W.src.val B L) (Dev.capCR Cd N L.regions).1 (Dev.capCR Cd N L.regions).2
      (Dev.cuCR Cd N W.src.val L.regions).1 (Dev.cuCR Cd N W.src.val L.regions).2 ma mb = some lh)
    {p : Params nx} (hp : InBox B p) {y : Fin n → ℝ} (hy : y ∈ tube (leafCert N B L).w)
    (hG : GuardsM Kt N p L.regions ((leafCert N B L).centre N.T0 p + y))
    {μ : ℝ} (hlo : (ma : ℝ) / 10 ^ 15 ≤ μ) (hhi : μ ≤ (mb : ℝ) / 10 ^ 15) (hμ : 0 < μ)
    {Cm : Matrix (Fin n) (Fin n) ℝ} {cu : Fin n → ℝ}
    (hC : InCapBox (capCcD Cd N L.regions) (capCrD Cd N L.regions) Cm)
    (hcu : InCuBox (cucD Cd N W.src L.regions) (curD Cd N W.src L.regions) cu) :
    ∃ z, TransferAtCM Md N p ((leafCert N B L).centre N.T0 p + y) W.src W.out Cm cu μ⁻¹ z ∧
      (lh.1 : ℝ) / 10 ^ 24 ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ (lh.2 : ℝ) / 10 ^ 24 := by
  have hCR := capCR_okM Kc N L.regions
  refine bwSlice_soundM Kt W.src hk W.out .mu ((ma : ℝ) / 10 ^ 15) ((mb : ℝ) / 10 ^ 15) _ _
    (fun Cm cu => InCapBox (capCcD Cd N L.regions) (capCrD Cd N L.regions) Cm ∧
      InCuBox (cucD Cd N W.src L.regions) (curD Cd N W.src L.regions) cu)
    (fun μ hlo hhi Cm cu hP => ?_) hm hG hlo hhi (fun _ => hμ) ⟨hC, hcu⟩
  obtain ⟨hCm, hcum⟩ := hP
  set Lt := tubeLt N
  obtain ⟨σ', hσ', -, hJ, hP⟩ := jacParts_enclM Kt hL hp hy
  have hRk := extR_okM Kt hP W.src hk
  set mc : ℚ := ((ma + mb : ℕ) : ℚ) / (2 * muScale)
  set mr : ℚ := ((mb - ma : ℕ) : ℚ) / (2 * muScale)
  have hmr : (0 : ℝ) < (mr : ℝ) := by
    simp only [mr]; push_cast; rw [muScale_cast, Nat.cast_sub hab.le]
    have : (ma : ℝ) < mb := by exact_mod_cast hab
    apply div_pos <;> linarith
  set ε : ℝ := (μ - (mc : ℝ)) / (mr : ℝ)
  have hε1 : |ε| ≤ 1 := by
    rw [abs_le, le_div_iff₀ hmr, div_le_iff₀ hmr]
    simp only [mc, mr]; push_cast; rw [muScale_cast, Nat.cast_sub hab.le]
    constructor
    · have : (ma : ℝ) / 10 ^ 15 ≤ μ := hlo
      rw [div_le_iff₀ (by norm_num)] at this
      field_simp; linarith
    · have : μ ≤ (mb : ℝ) / 10 ^ 15 := hhi
      rw [le_div_iff₀ (by norm_num)] at this
      field_simp; linarith
  set σ'' := Function.update σ' Lt ε
  have hσ'' : Val σ'' := by
    intro i
    by_cases hi : i = Lt
    · subst hi; simp [σ'', hε1]
    · simp [σ'', hi, hσ' i]
  have hag : ∀ i < Lt, σ'' i = σ' i := fun i hi => by simp [σ'', hi.ne]
  have hσL : σ'' Lt = ε := Function.update_self Lt ε σ'
  have hεμ : (mc : ℝ) + (mr : ℝ) * σ'' Lt = μ := by
    rw [hσL]; simp only [ε]; field_simp; ring
  have hR1 := muB_rok hRk ma mb μ hσ'' hag hεμ
  have hR2 := cuMu_rok (Lt := Lt) (σ := σ'') _ _ cu (cu_box_rat Kt Kc W.src L.regions hcum)
  refine ⟨σ'', hσ'', muA2_jok hJ (fun i k => (hCR i k).1) (fun i k => (hCR i k).2) hCm ma mb hab
    μ hσ'' hag hεμ, (ROK.append hR1 hR2).congr (funext fun I => ?_)⟩
  simp only [Pi.add_apply, bwR, blkR, blkRmu, Function.comp_apply]
  generalize blkE.symm I = t
  cases t <;> simp

/-! ## The slice lists -/

theorem omegaPassBW_all {n Lt o : ℕ} {f a b : ℚ} {M : List (ℕ × ℕ × NetCheck.Form)}
    {r : List (ℕ × NetCheck.Form)} {Cc Cr : List (List ℚ)} {cuc cur : List ℚ} {l0 h0 : ℤ} :
    ∀ (p : ℕ) (ws : List ℕ), BW.omegaPassBW n Lt o f a b M r Cc Cr cuc cur l0 h0 p ws = true →
      ∀ pr ∈ slicePairs p ws, ∃ lh, BW.omegaMag n Lt o M r Cc Cr cuc cur pr.1 pr.2 = some lh ∧
        (inUgfPrefix f pr.1 = true → BW.bandOk a h0 lh.1 = true) ∧ BW.peakOk b l0 lh.2 = true
  | _, [], _, pr, hpr => by simp [slicePairs] at hpr
  | p, w :: ws, h, pr, hpr => by
    simp only [BW.omegaPassBW, Bool.and_eq_true] at h
    simp only [slicePairs, List.mem_cons] at hpr
    rcases hpr with rfl | hpr
    · obtain ⟨h1, -⟩ := h
      split at h1
      · exact absurd h1 (by simp)
      rename_i lh hlh
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h1
      refine ⟨lh, hlh, fun hin => ?_, h1.2⟩
      rcases h1.1 with h | h
      · rw [hin] at h; exact absurd h (by simp)
      · exact h
    · exact omegaPassBW_all w ws h.2 pr hpr

theorem muPassBW_all {n Lt o : ℕ} {b : ℚ} {M : List (ℕ × ℕ × NetCheck.Form)}
    {r : List (ℕ × NetCheck.Form)} {Cc Cr : List (List ℚ)} {cuc cur : List ℚ} {l0 : ℤ} :
    ∀ (p : ℕ) (ws : List ℕ), BW.muPassBW n Lt o b M r Cc Cr cuc cur l0 p ws = true →
      ∀ pr ∈ slicePairs p ws, ∃ lh, BW.muMag n Lt o M r Cc Cr cuc cur pr.1 pr.2 = some lh ∧
        BW.peakOk b l0 lh.2 = true
  | _, [], _, pr, hpr => by simp [slicePairs] at hpr
  | p, w :: ws, h, pr, hpr => by
    simp only [BW.muPassBW, Bool.and_eq_true] at h
    simp only [slicePairs, List.mem_cons] at hpr
    rcases hpr with rfl | hpr
    · obtain ⟨h1, -⟩ := h
      split at h1
      · exact absurd h1 (by simp)
      rename_i lh hlh
      exact ⟨lh, hlh, h1⟩
    · exact muPassBW_all w ws h.2 pr hpr

/-! ## The leaf -/

include Kt Kc in
/-- **A passing bandwidth stage gives `MeetsBW2M`** at every point of the leaf's tube where the
guards hold and the DC equations are met. -/
theorem meetsBW2M_of_leaf {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData}
    (hL : LeafOK N B L) {W : BWSpec n nx} (hf : 0 < W.f) (ha : 0 < W.a) (hb0 : 0 ≤ W.b)
    (hk : ExtFree Md N W.src.val) (hX : ∀ e ∈ N.elems, XNonneg N e) {ws mus : List ℕ}
    (h : Dev.bwLeafOk Cd N B L W ws mus = true) {p : Params nx} (hp : InBox B p)
    {y : Fin n → ℝ} (hy : y ∈ tube (leafCert N B L).w)
    (hG : GuardsM Kt N p L.regions ((leafCert N B L).centre N.T0 p + y))
    (hsol : IsDCSolutionM Md N p ((leafCert N B L).centre N.T0 p + y)) :
    MeetsBW2M Md Mc N p ((leafCert N B L).centre N.T0 p + y) W.src W.out (W.f : ℝ) W.a W.b := by
  set x := (leafCert N B L).centre N.T0 p + y with hx
  simp only [Dev.bwLeafOk, BW.slicesBW, Bool.and_eq_true] at h
  obtain ⟨⟨hsl, hps⟩, hrest⟩ := h
  obtain ⟨w, ws', m, mus', rfl, rfl, hrise, hriseμ, hscale⟩ := pmSlicesOk_spec hps
  obtain ⟨w0, ws0, hws, -, hend⟩ := slicesOk_spec hsl
  obtain ⟨rfl, rfl⟩ := List.cons.inj hws
  dsimp only at hrest
  split at hrest
  · exact absurd hrest (by simp)
  rename_i lh0 hm0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
  obtain ⟨⟨hl0, hωp⟩, hμp⟩ := hrest
  have hω_all := omegaPassBW_all 0 _ hωp
  have hμ_all := muPassBW_all 0 _ hμp
  have hf' : (0 : ℝ) < W.f := by exact_mod_cast hf
  have hwm := risingFrom_lt_last 0 w ws' hrise
  have hmm := risingFrom_lt_last 0 m mus' hriseμ
  set wm := (w :: ws').getLast (List.cons_ne_nil _ _)
  set mk := (m :: mus').getLast (List.cons_ne_nil _ _)
  have hwm' : (0 : ℝ) < wm := by exact_mod_cast hwm
  have hμe : 1 ≤ ((mk : ℝ) / 10 ^ 15) * wm := by
    have : ((muScale : ℕ) : ℝ) ≤ ((mk * wm : ℕ) : ℝ) := by exact_mod_cast hscale
    rw [muScale_cast] at this
    push_cast at this
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
    linarith
  have hcω := slicePairs_chain 0 w ws' (wm : ℝ) (le_refl _)
  have hcμ := slicePairs_chain_div (10 ^ 15) (by norm_num) 0 m mus' ((mk : ℝ) / 10 ^ 15)
    (le_refl _)
  refine ⟨by exact_mod_cast hf, by exact_mod_cast ha, hsol, ?_, fun C cu hCu => ?_⟩
  · obtain ⟨C, hC⟩ := capAdmM_nonemptyM Kc N p x hX
    obtain ⟨cu, hcu⟩ := capAdmUM_of_capAdmM W.src hC
    exact ⟨C, cu, hcu⟩
  have hCb := capAdmM_boxM Kc N p L.regions x hG C (capAdmUM_capAdmM hCu)
  have hub := capAdmUM_cuBoxM Kc N p L.regions x W.src hG C cu hCu
  have hw0 : 0 < w := risingFrom_lt 0 _ hrise (0, w) (by simp [slicePairs])
  obtain ⟨z0, hz0, hz0l, hz0h⟩ := omegaMag_soundM Kt Kc hL W hk hw0 hm0 hp hy hG (ω := 0)
    (by simp) (by positivity) hCb hub
  -- every frequency of `[0, ω_m]` lies in an `ω` slice
  have hωs : ∀ ω : ℝ, 0 ≤ ω → ω ≤ wm → ∃ pr ∈ slicePairs 0 (w :: ws'),
      (pr.1 : ℝ) ≤ ω ∧ ω ≤ pr.2 := by
    intro ω h0 hω
    obtain ⟨s, hs, hlo, hhi⟩ := sliceChain_cover _ _ _ hcω ω (by simpa using h0) hω
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hs
    exact ⟨pr, hpr, hlo, hhi⟩
  refine ⟨z0, hz0, ?_, ?_, ?_⟩
  · intro h0
    rw [h0, norm_zero] at hz0l
    have : (0 : ℝ) < lh0.1 := by exact_mod_cast hl0
    have : (0 : ℝ) < (lh0.1 : ℝ) / 10 ^ 24 := by positivity
    norm_num at hz0l
    linarith
  · intro ω h0 hω
    have hωm : ω ≤ wm := hω.trans (two_pi_mul_le hf'.le hend)
    obtain ⟨pr, hpr, hlo, hhi⟩ := hωs ω h0 hωm
    obtain ⟨lh, hm, hband, -⟩ := hω_all pr hpr
    have hin : inUgfPrefix W.f pr.1 = true := by
      by_contra hc
      have h1 := not_inUgfPrefix (Bool.eq_false_iff.mpr hc)
      have := Real.pi_lt_d4
      nlinarith
    obtain ⟨z, hz, hzl, -⟩ := omegaMag_soundM Kt Kc hL W hk (risingFrom_lt 0 _ hrise pr hpr) hm hp
      hy hG hlo hhi hCb hub
    exact ⟨z, hz, bandOk_sound ha (hband hin) hz0h hzl⟩
  · intro ω h0
    by_cases hle : ω ≤ wm
    · obtain ⟨pr, hpr, hlo, hhi⟩ := hωs ω h0 hle
      obtain ⟨lh, hm, -, hpeak⟩ := hω_all pr hpr
      obtain ⟨z, hz, -, hzh⟩ := omegaMag_soundM Kt Kc hL W hk (risingFrom_lt 0 _ hrise pr hpr) hm
        hp hy hG hlo hhi hCb hub
      exact ⟨z, hz, peakOk_sound hb0 hpeak hzh hz0l⟩
    · obtain ⟨hpos, hinv⟩ := inv_mem_tail hwm' hμe (not_le.mp hle)
      obtain ⟨s, hs, hlo, hhi⟩ := sliceChain_cover _ _ _ hcμ ω⁻¹ (by simpa using hpos.le) hinv
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hs
      obtain ⟨lh, hm, hpeak⟩ := hμ_all pr hpr
      obtain ⟨z, hz, -, hzh⟩ := muMag_soundM Kt Kc hL W hk (risingFrom_lt 0 _ hriseμ pr hpr) hm
        hp hy hG hlo hhi hpos hCb hub
      rw [inv_inv] at hz
      exact ⟨z, hz, peakOk_sound hb0 hpeak hzh hz0l⟩

/-! ## The tree, the cover, the certificate -/

/-- Every leaf of a bandwidth tree over box `B` satisfies `ok`. -/
def WTree.AllLeaves {m : ℕ} (ok : IBox m → LeafData → YData → List ℕ → List ℕ → Prop) :
    WTree → IBox m → Prop
  | .leaf d y ws mus, B => ok B d y ws mus
  | .split dim cut lo hi, B =>
      dim < m ∧ WTree.AllLeaves ok lo (B.lower dim cut) ∧ WTree.AllLeaves ok hi (B.upper dim cut)

/-- Cover: every point of the root box lies in the box of some leaf satisfying `ok`. -/
theorem WTree.cover {m : ℕ} (ok : IBox m → LeafData → YData → List ℕ → List ℕ → Prop)
    (tr : WTree) : ∀ (B : IBox m), WTree.AllLeaves ok tr B → ∀ x, B.toBox.Mem x →
      ∃ B' d y ws mus, ok B' d y ws mus ∧ B'.toBox.Mem x := by
  induction tr with
  | leaf d y ws mus => intro B h x hx; exact ⟨B, d, y, ws, mus, h, hx⟩
  | split dim cut l h ihl ihh =>
    intro B hB x hx
    obtain ⟨hdim, hl, hh⟩ := hB
    rcases le_total (x ⟨dim, hdim⟩) (ofFx cut) with hxt | hxt
    · refine ihl _ hl x fun k => ?_
      by_cases hk : k.val = dim
      · have hk' : k = ⟨dim, hdim⟩ := Fin.ext hk
        subst hk'
        simp only [IBox.toBox, IBox.lower]
        exact ⟨(hx _).1, hxt⟩
      · simp only [IBox.toBox, IBox.lower, hk, ↓reduceIte]
        exact hx k
    · refine ihh _ hh x fun k => ?_
      by_cases hk : k.val = dim
      · have hk' : k = ⟨dim, hdim⟩ := Fin.ext hk
        subst hk'
        simp only [IBox.toBox, IBox.upper]
        exact ⟨hxt, (hx _).2⟩
      · simp only [IBox.toBox, IBox.upper, hk, ↓reduceIte]
        exact hx k

theorem checkWTree_allLeaves (Cd : DevCheck) (N : Netlist n r nx) (Sp : Spec n) (sg : ℚ)
    (W : BWSpec n nx) :
    ∀ (k : ℕ) (t : WTree) (B : NetCheck.Box), Dev.checkWTree Cd N Sp sg W k t B = true →
      B.length = 7 + nx →
      WTree.AllLeaves (fun IB d y ws mus => Dev.checkBWLeaf Cd N (boxOf IB) d Sp sg W y ws mus = true)
        t (ibox (7 + nx) B)
  | _, .leaf d y ws mus, B, h, hl => by
    simp only [WTree.AllLeaves, boxOf_ibox hl]
    simpa [Dev.checkWTree] using h
  | 0, .split _ _ _ _, _, h, _ => by simp [Dev.checkWTree] at h
  | k + 1, .split dim cut lo hi, B, h, hl => by
    simp only [Dev.checkWTree, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    refine ⟨hl ▸ hd, ?_, ?_⟩
    · rw [← ibox_lowerBox B dim cut hd]
      exact checkWTree_allLeaves Cd N Sp sg W k lo _ hlo (by rw [lowerBox_length, hl])
    · rw [← ibox_upperBox B dim cut hd]
      exact checkWTree_allLeaves Cd N Sp sg W k hi _ hhi (by rw [upperBox_length, hl])

include Kt Kc in
/-- **The bandwidth checker is sound** (cover form). -/
theorem checkCoverBW_soundM (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (sg : ℚ)
    (W : BWSpec n nx) (t : WTree) (h : Dev.checkCoverBW Cd N R Sp sg W t = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v ∧
      (∀ v', IsDCSolutionM Md N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      StableAt2M Md Mc N p v sg ∧ MeetsBW2M Md Mc N p v W.src W.out (W.f : ℝ) W.a W.b := by
  simp only [Dev.checkCoverBW, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hR⟩, hn⟩, hsg⟩, hcn⟩, hcp⟩, hf⟩, ha⟩, -⟩, hb1⟩, hsrc⟩, ht⟩ := h
  have hb : 0 ≤ W.b := le_trans (by norm_num) hb1
  have hk : ExtFree Md N W.src.val := by
    simp only [Dev.bwSrcOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hsrc
    exact extFree_of Kt hsrc.1.2 hsrc.2
  refine ⟨exists_in_of_rangesOk hR, fun p hp => ?_⟩
  obtain ⟨IB, d, y, ws, mus, hc, hmem⟩ := WTree.cover _ t _
    (checkWTree_allLeaves Cd N Sp sg W _ t _ ht (rootBox_length hR)) p.toVec (rootBox_mem hR p hp)
  simp only [Dev.checkBWLeaf, Bool.and_eq_true] at hc
  obtain ⟨hstl, hbw⟩ := hc
  simp only [Dev.checkStabLeaf, Bool.and_eq_true] at hstl
  obtain ⟨hlf, hst⟩ := hstl
  have hst' : structureOk N (boxOf IB) d Sp = true := by
    simp only [Dev.checkLeaf, Bool.and_eq_true] at hlf; exact hlf.1
  have hL := LeafOK.of_structureOk hst'
  have hX := xNonneg_of_leaf hL hcn hcp
  have hS := checkLeaf_soundM Kt hlf
  have hmem' : (ibox (7 + nx) (boxOf IB)).toBox.Mem p.toVec := by rw [ibox_boxOf]; exact hmem
  have hp' : InBox (boxOf IB) p := hmem'
  obtain ⟨yv, hy, hsol, hin, huniq⟩ := leaf_unique_in_tubeM Kt N Sp _ _ hS p hmem'
  obtain ⟨-, -, -, -, hrad, Bm, ρ, -, -, hall⟩ := hS
  have hty := (hall p hmem').2 yv hy
  set L := leafCert N (boxOf IB) d
  refine ⟨L.centre N.T0 p + yv, hsol, hty.2.1, fun v' hv' hnear => ?_,
    ⟨hn, hsg, hsol, capAdmM_nonemptyM Kc N p _ hX,
      fderiv ℝ (residualTagM Kt N p d.regions) (L.centre N.T0 p + yv),
      residualM_hasFDerivAt Kt N p d.regions _ hty.1,
      fun C hC => stabLeafOk_soundM Kt Kc hL hsg hst hp' hy hty.1 C hC⟩,
    meetsBW2M_of_leaf Kt Kc hL hf ha hb hk hX hbw hp' hy hty.1 hsol⟩
  have hy' : v' - L.centre N.T0 p ∈ tube L.w := by
    refine mem_tube_of_near L.w yv (v' - L.centre N.T0 p) L.η hin fun i => ?_
    have := hnear i
    simp only [Pi.sub_apply]
    calc |v' i - L.centre N.T0 p i - yv i| = |v' i - (L.centre N.T0 p i + yv i)| := by ring_nf
      _ ≤ ((Sp.rad i : ℚ) : ℝ) := by simpa using this
      _ ≤ L.η * L.w i := hrad i
  have := huniq _ hy' (by simpa using hv')
  rw [← this]; simp

include Kt Kc in
/-- **The bandwidth checker is sound** (certificate text `NC7`). -/
theorem checkBWCert_soundM (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (sg : ℚ)
    (W : BWSpec n nx) (s : String) (h : Dev.checkBWCert Cd N R Sp sg W s = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v ∧
      (∀ v', IsDCSolutionM Md N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      StableAt2M Md Mc N p v sg ∧ MeetsBW2M Md Mc N p v W.src W.out (W.f : ℝ) W.a W.b := by
  unfold Dev.checkBWCert at h
  split at h
  · exact checkCoverBW_soundM Kt Kc N R Sp sg W _ h
  · exact absurd h (by simp)

/-- **The bandwidth checker is sound**, reference model (`Net.StableAt2`, `Net.MeetsBW2`). -/
theorem checkBWCert_sound (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (sg : ℚ)
    (W : BWSpec n nx) (s : String) (h : Dev.checkBWCert Dev.level1t N R Sp sg W s = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      StableAt2 N p v sg ∧ MeetsBW2 N p v W.src W.out (W.f : ℝ) W.a W.b := by
  obtain ⟨hne, hall⟩ := checkBWCert_soundM level1tContract level1tContractC N R Sp sg W s h
  refine ⟨hne, fun p hp => ?_⟩
  obtain ⟨v, h1, h2, h3, h4, h5⟩ := hall p hp
  exact ⟨v, h1, h2, h3, (stableAt2M_level1t N p v sg).1 h4,
    (meetsBW2M_level1t N p v W.src W.out _ W.a W.b).1 h5⟩

end NetSound
