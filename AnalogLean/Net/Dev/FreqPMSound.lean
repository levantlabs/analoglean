import AnalogLean.Net.Dev.FreqS2Sound
import AnalogLean.Net.Sound.FreqPM
import NetCheck.Dev.FreqPM

/-!
# The generic phase-margin check, stage S3, is sound under a device and a capacitance contract

`Sound/FreqPM.lean` over `Kt : Contract Md Cd` and `Kc : ContractC Kt Mc`. The `μ` arithmetic,
the merges, the rotation, the verdicts and the slice-list lemmas are model-free and reused; the
slice, leaf, tree and cover theorems are restated with `jacMM`/`extDerM`, the record's
capacitance box and `MeetsPM2M Md Mc`.
-/

namespace NetSound

open NetCheck Net Matrix Complex NetCheck.Dev

variable {n r nx : ℕ} {Md : DevModel} {Cd : DevCheck} (Kt : Contract Md Cd) {Mc : CapModel Md}
  (Kc : ContractC Kt Mc)

/-- **Slice soundness, generic in the slice kind.** If at every point of the leaf and the slice
(and every `C` of the box) the checker's entries `A`, `bv` enclose the slice's matrix and
right-hand side, a passing `pmSliceOk` (break at `g`, `σ = −1`) meets `PMSliceSem2` with the
checker's certificate, and, when `ugf`, the UGF bound of `FreqLeafSem2`. -/
theorem pmSliceOk_soundM {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {dev : String}
    {g : Fin n} (hb : N.brkGate dev = some g) {Ccr Crr : Matrix (Fin n) (Fin n) ℝ} (t : ℚ)
    (ugf : Bool) (kind : SliceKind) (lo hi : ℝ) (A : List (ℕ × ℕ × NetCheck.Form))
    (bv : List (ℕ × NetCheck.Form))
    (hpt : ∀ p : Params nx, (ibox (7 + nx) B).toBox.Mem p.toVec → ∀ y ∈ tube (leafCert N B L).w,
      ∀ s, lo ≤ s → s ≤ hi → ∀ Cm, InCapBox Ccr Crr Cm → ∃ σ'' : ℕ → ℝ, Val σ'' ∧
        JOK (n := n + n) (tubeLt N + 1) σ'' A
          (pmK kind (jacMM Kt (N.breakAt dev) (p.snocExt (((leafCert N B L).centre N.T0 p + y) g))
            (leafCert N B L).regs ((leafCert N B L).centre N.T0 p + y)) Cm s) ∧
        ROK (n := n + n) (tubeLt N + 1) σ'' bv
          (fun I => -(pmR kind (extDerM Kt (N.breakAt dev) (p.snocExt (((leafCert N B L).centre N.T0 p + y) g))
            (leafCert N B L).regs ((leafCert N B L).centre N.T0 p + y) (Fin.last nx)) s) I))
    (h : pmSliceOk n (tubeLt N) g.val (-1) t ugf A bv = true) :
    PMSliceSem2M Kt N dev (ibox (7 + nx) B).toBox (leafCert N B L) t kind
        (pmCert n (tubeLt N) A bv lo hi) Ccr Crr ∧
      (ugf = true → 1 ≤ magLo (-(pmCert n (tubeLt N) A bv lo hi).xt (reIx g) -
          (pmCert n (tubeLt N) A bv lo hi).w (reIx g))
          (-(pmCert n (tubeLt N) A bv lo hi).xt (reIx g) + (pmCert n (tubeLt N) A bv lo hi).w (reIx g)) ^ 2 +
        magLo (-(pmCert n (tubeLt N) A bv lo hi).xt (imIx g) - (pmCert n (tubeLt N) A bv lo hi).w (imIx g))
          (-(pmCert n (tubeLt N) A bv lo hi).xt (imIx g) + (pmCert n (tubeLt N) A bv lo hi).w (imIx g)) ^ 2) := by
  set Lt := tubeLt N
  simp only [pmSliceOk] at h
  split at h
  · exact absurd h (by simp)
  rename_i K hK
  split at h
  · exact absurd h (by simp)
  rename_i x u hxu
  have hFc : pmCert n Lt A bv lo hi = encCert K x u lo hi := by
    simp only [pmCert, hK, hxu]
  rw [hFc]
  obtain ⟨-, hl, hpos, hrows⟩ := pmEncl_spec hxu
  obtain ⟨hBq, hself⟩ := encl_rows (Lt := Lt) K x u lo hi A bv hl hrows
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hu, hv⟩ := h
  have hu0 : 0 ≤ u.getD g.val 0 := (hpos g.val (by omega)).le
  have hu1 : 0 ≤ u.getD (n + g.val) 0 := (hpos (n + g.val) (by omega)).le
  have hfx : ∀ (K' : List (List ℤ)) (x' u' : List ℤ),
      (encCert (n := n) K' x' u' lo hi).xt (reIx g) = ofFx (x'.getD g.val 0) ∧
      (encCert (n := n) K' x' u' lo hi).xt (imIx g) = ofFx (x'.getD (n + g.val) 0) ∧
      (encCert (n := n) K' x' u' lo hi).w (reIx g) = ofFx (u'.getD g.val 0) ∧
      (encCert (n := n) K' x' u' lo hi).w (imIx g) = ofFx (u'.getD (n + g.val) 0) :=
    fun K' x' u' => by
      exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨⟨gainW_pos (n := n + n) ⟨K, x, u⟩ hpos, by show (9 / 10 : ℝ) < 1; norm_num,
    bmOf (n + n) (Lt + 1) K A, rOf (gainRg (n + n) (Lt + 1) ⟨K, x, u⟩ A bv), hBq, hself, g, hb,
    ?_, ?_⟩, ?_⟩
  · intro p hp y hy s hlo hhi Cm hCm
    obtain ⟨σ'', hσ'', hJA, hRB⟩ := hpt p hp y hy s hlo hhi Cm hCm
    exact encl_bounds hσ'' K x u lo hi hJA hRB
  · rcases hv with hax | hrot
    · left
      obtain ⟨e1, e2, e3, e4⟩ := hfx K x u
      rw [e1, e2, e3, e4]
      exact pmAxisOk_sound hax
    · right
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrot
      obtain ⟨hab, hm⟩ := hrot
      split at hm
      · exact absurd hm (by simp)
      rename_i y v hyv
      obtain ⟨-, hl', hpos', hrows'⟩ := pmEncl_spec hyv
      set ab := rotPair n g.val (-1) x
      obtain ⟨hBq', hself'⟩ := encl_rows (Lt := Lt) K y v lo hi A (rotB n ab.1 ab.2 bv) hl' hrows'
      refine ⟨(ab.1 : ℝ), (ab.2 : ℝ), encCert K y v lo hi,
        rOf (gainRg (n + n) (Lt + 1) ⟨K, y, v⟩ A (rotB n ab.1 ab.2 bv)),
        by exact_mod_cast (show 0 < ab.1 ^ 2 + ab.2 ^ 2 by nlinarith [hab]),
        gainW_pos (n := n + n) ⟨K, y, v⟩ hpos', by show (9 / 10 : ℝ) < 1; norm_num, hBq', hself',
        ?_, ?_⟩
      · obtain ⟨e1, e2, e3, e4⟩ := hfx K y v
        rw [e1, e2, e3, e4]
        exact pmRotOk_sound hm
      · intro p hp y' hy' s hlo hhi Cm hCm
        obtain ⟨σ'', hσ'', hJA, hRB⟩ := hpt p hp y' hy' s hlo hhi Cm hCm
        exact encl_bounds hσ'' K y v lo hi hJA (rotB_rok hRB ab.1 ab.2)
  · intro hugf
    subst hugf
    have hu' : ugfOk n g.val (-1) x u = true := by simpa using hu
    obtain ⟨e1, e2, e3, e4⟩ := hfx K x u
    rw [e1, e2, e3, e4]
    exact ugfOk_sound hu0 hu1 hu'

/-- An `ω` slice `[wa, wb]` of the S3 check (`sliceA2`, `sliceB`). -/
theorem pmOmegaSlice_soundM {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData}
    (hL : LeafOK N B L) {dev : String} {g : Fin n} (hb : N.brkGate dev = some g)
    {Cc Cr : List (List ℚ)} {Ccr Crr : Matrix (Fin n) (Fin n) ℝ}
    (hCc : ∀ i k : Fin n, (((Cc.getD i.val []).getD k.val 0 : ℚ) : ℝ) = Ccr i k)
    (hCr : ∀ i k : Fin n, (((Cr.getD i.val []).getD k.val 0 : ℚ) : ℝ) = Crr i k)
    {wa wb : ℕ} (hab : wa < wb) (t : ℚ) (ugf : Bool)
    (h : pmSliceOk n (tubeLt N) g.val (-1) t ugf
      (sliceA2 n (tubeLt N) (Dev.brkJac Cd N dev g.val B L) Cc Cr wa wb)
      (sliceB (tubeLt N) (Dev.brkR Cd N dev g.val B L)) = true) :
    let Fc := pmCert n (tubeLt N) (sliceA2 n (tubeLt N) (Dev.brkJac Cd N dev g.val B L) Cc Cr wa wb)
      (sliceB (tubeLt N) (Dev.brkR Cd N dev g.val B L)) wa wb
    PMSliceSem2M Kt N dev (ibox (7 + nx) B).toBox (leafCert N B L) t .omega Fc Ccr Crr ∧
      (ugf = true → 1 ≤ magLo (-Fc.xt (reIx g) - Fc.w (reIx g)) (-Fc.xt (reIx g) + Fc.w (reIx g)) ^ 2 +
        magLo (-Fc.xt (imIx g) - Fc.w (imIx g)) (-Fc.xt (imIx g) + Fc.w (imIx g)) ^ 2) := by
  intro Fc
  refine pmSliceOk_soundM Kt hb t ugf .omega wa wb _ _ (fun p hp y hy ω hlo hhi Cm hCm => ?_) h
  set Lt := tubeLt N
  obtain ⟨σ', hσ', -, hJ, hP⟩ := brkJac_enclM Kt hL hp hy dev g
  have hRk := extR_okM Kt hP (Fin.last nx) (extFree_breakAt_last N dev)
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
  exact ⟨σ'', hσ'', sliceA2_jok hJ hCc hCr hCm wa wb hab ω hag hσL (by rw [hσL]; exact hε1),
    sliceB_rok hRk hag⟩

/-- A `μ` slice `[ma, mb]·10⁻¹⁵` s of the S3 check (`muA2`, `muB`). -/
theorem pmMuSlice_soundM {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData}
    (hL : LeafOK N B L) {dev : String} {g : Fin n} (hb : N.brkGate dev = some g)
    {Cc Cr : List (List ℚ)} {Ccr Crr : Matrix (Fin n) (Fin n) ℝ}
    (hCc : ∀ i k : Fin n, (((Cc.getD i.val []).getD k.val 0 : ℚ) : ℝ) = Ccr i k)
    (hCr : ∀ i k : Fin n, (((Cr.getD i.val []).getD k.val 0 : ℚ) : ℝ) = Crr i k)
    {ma mb : ℕ} (hab : ma < mb) (t : ℚ)
    (h : pmSliceOk n (tubeLt N) g.val (-1) t false
      (muA2 n (tubeLt N) (Dev.brkJac Cd N dev g.val B L) Cc Cr ma mb)
      (muB n (tubeLt N) (Dev.brkR Cd N dev g.val B L) ma mb) = true) :
    PMSliceSem2M Kt N dev (ibox (7 + nx) B).toBox (leafCert N B L) t .mu
      (pmCert n (tubeLt N) (muA2 n (tubeLt N) (Dev.brkJac Cd N dev g.val B L) Cc Cr ma mb)
        (muB n (tubeLt N) (Dev.brkR Cd N dev g.val B L) ma mb) ((ma : ℝ) / 10 ^ 15) ((mb : ℝ) / 10 ^ 15))
      Ccr Crr := by
  refine (pmSliceOk_soundM Kt hb t false .mu _ _ _ _ (fun p hp y hy μ hlo hhi Cm hCm => ?_) h).1
  set Lt := tubeLt N
  obtain ⟨σ', hσ', -, hJ, hP⟩ := brkJac_enclM Kt hL hp hy dev g
  have hRk := extR_okM Kt hP (Fin.last nx) (extFree_breakAt_last N dev)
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
  exact ⟨σ'', hσ'', muA2_jok hJ hCc hCr hCm ma mb hab μ hσ'' hag hεμ, muB_rok hRk ma mb μ hσ'' hag hεμ⟩

/-- What a passing PM leaf gives: the DC and gain contracts, the `ω` and `μ` slice contracts
with their chains, and, when `P.f = some f`, UGF slice contracts chaining to `2·3.1416·f`. -/
structure PMLeafOutM (N : Netlist n r nx) (dev : String) (B : Box (7 + nx)) (L : LeafCert n nx)
    (t : ℚ) (fo : Option ℚ) (Cc Cr : Matrix (Fin n) (Fin n) ℝ) where
  Sω : List (FreqCert n)
  Sμ : List (FreqCert n)
  ωe : ℝ
  μe : ℝ
  hSω : ∀ Fc ∈ Sω, PMSliceSem2M Kt N dev B L t .omega Fc Cc Cr
  hSμ : ∀ Fc ∈ Sμ, PMSliceSem2M Kt N dev B L t .mu Fc Cc Cr
  hωe : 0 < ωe
  hμe : 1 ≤ μe * ωe
  hcω : SliceChain 0 (Sω.map fun Fc => (Fc.lo, Fc.hi)) ωe
  hcμ : SliceChain 0 (Sμ.map fun Fc => (Fc.lo, Fc.hi)) μe
  hugf : ∀ f, fo = some f → ∃ S : List (FreqCert n),
    (∀ Fc ∈ S, FreqLeafSem2M Kt N dev B L Fc Cc Cr) ∧
    SliceChain 0 (S.map fun Fc => (Fc.lo, Fc.hi)) (2 * (3.1416 : ℝ) * (f : ℝ))

/-- An `ω` slice that also passed the UGF test meets `FreqLeafSem2`. -/
theorem freqLeafSem2M_of_pm {N : Netlist n r nx} {dev : String} {B : Box (7 + nx)}
    {L : LeafCert n nx} {t : ℚ} {Fc : FreqCert n} {Cc Cr : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin n} (hb : N.brkGate dev = some g) (h : PMSliceSem2M Kt N dev B L t .omega Fc Cc Cr)
    (hu : 1 ≤ magLo (-Fc.xt (reIx g) - Fc.w (reIx g)) (-Fc.xt (reIx g) + Fc.w (reIx g)) ^ 2 +
        magLo (-Fc.xt (imIx g) - Fc.w (imIx g)) (-Fc.xt (imIx g) + Fc.w (imIx g)) ^ 2) :
    FreqLeafSem2M Kt N dev B L Fc Cc Cr := by
  obtain ⟨hw, hq, Bm, R, h1, h2, g', hg', hall, -⟩ := h
  rw [hb, Option.some.injEq] at hg'
  subst hg'
  exact ⟨hw, hq, Bm, R, h1, h2, g, hb, hu, fun p hp y hy ω hlo hhi C hC => hall p hp y hy ω hlo hhi C hC⟩

include Kt Kc in
theorem checkPMLeaf2_soundM {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {Sp : Spec n}
    {G : GainSpec n} {P : PMSpec} {gd : GainData} {ws mus : List ℕ} {dev : String}
    (hk : G.kind = .loop dev) (hinv : G.inverting = false) (hf : ∀ f, P.f = some f → 0 < f)
    (h : Dev.checkPMLeaf2 Cd N B L Sp G P gd ws mus = true) :
    LeafSemM Kt N Sp (ibox (7 + nx) B).toBox (leafCert N B L) ∧
      GainLeafSemM Kt N G (ibox (7 + nx) B).toBox (leafCert N B L) (GainCert.ofData gd) ∧
      Nonempty (PMLeafOutM Kt N dev (ibox (7 + nx) B).toBox (leafCert N B L) P.t P.f
        (capCcD Cd N L.regions) (capCrD Cd N L.regions)) := by
  simp only [Dev.checkPMLeaf2, Dev.pmLeafOk2, Bool.and_eq_true] at h
  obtain ⟨hg, ⟨⟨hsl, hfs⟩, hωp⟩, hμp⟩ := h
  obtain ⟨hdc, hgain⟩ := checkGLeaf_soundM Kt (by simp only [Dev.gainModelOk, hk]) hg
  have hst : structureOk N B L Sp = true := by
    simp only [Dev.checkGLeaf, Dev.checkLeaf, Bool.and_eq_true] at hg; exact hg.1.1
  have hL := LeafOK.of_structureOk hst
  have hspec : gainSpecOk N G = true := by
    simp only [Dev.checkGLeaf, Dev.checkGainLeaf, Bool.and_eq_true] at hg
    exact (gainStructureOk_spec hg.2.1.1).2.2
  obtain ⟨g, hb⟩ := gainSpecOk_loop hk hspec
  have hM : Dev.gainM Cd N G B L = Dev.brkJac Cd N dev g.val B L := by simp only [Dev.gainM, hk, hb]
  have hR : Dev.gainR Cd N G B L = Dev.brkR Cd N dev g.val B L := by simp only [Dev.gainR, hk, hb]
  have hO : gainOut N G = g.val := by simp only [gainOut, hk, hb]
  have hS : gainSg G = -1 := by simp [gainSg, hk, NetCheck.gainSign, hinv]
  rw [hM, hR, hO, hS] at hωp hμp
  obtain ⟨w, ws', m, mus', rfl, rfl, hrise, hriseμ, hscale⟩ := pmSlicesOk_spec hsl
  set Lt := tubeLt N
  have hCR := capCR_okM Kc N L.regions
  have hCc := fun i k => (hCR i k).1
  have hCr := fun i k => (hCR i k).2
  set Cc := (Dev.capCR Cd N L.regions).1
  set Cr := (Dev.capCR Cd N L.regions).2
  let fl : ℕ → Bool := fun a => match P.f with | some f => inUgfPrefix f a | none => false
  let cω : ℕ × ℕ → FreqCert n := fun pr =>
    pmCert n Lt (sliceA2 n Lt (Dev.brkJac Cd N dev g.val B L) Cc Cr pr.1 pr.2)
      (sliceB Lt (Dev.brkR Cd N dev g.val B L)) pr.1 pr.2
  let cμ : ℕ × ℕ → FreqCert n := fun pr =>
    pmCert n Lt (muA2 n Lt (Dev.brkJac Cd N dev g.val B L) Cc Cr pr.1 pr.2)
      (muB n Lt (Dev.brkR Cd N dev g.val B L) pr.1 pr.2) ((pr.1 : ℝ) / 10 ^ 15) ((pr.2 : ℝ) / 10 ^ 15)
  have hω1 : ∀ pr ∈ slicePairs 0 (w :: ws'), _ := fun pr hpr =>
    pmOmegaSlice_soundM Kt hL hb hCc hCr (risingFrom_lt 0 _ hrise pr hpr) P.t (fl pr.1)
      (omegaPass2_all 0 _ hωp pr hpr)
  have hwm := risingFrom_lt_last 0 w ws' hrise
  have hmm := risingFrom_lt_last 0 m mus' hriseμ
  set wm := (w :: ws').getLast (List.cons_ne_nil _ _)
  set mk := (m :: mus').getLast (List.cons_ne_nil _ _)
  refine ⟨hdc, hgain, ⟨{
    Sω := (slicePairs 0 (w :: ws')).map cω
    Sμ := (slicePairs 0 (m :: mus')).map cμ
    ωe := wm
    μe := (mk : ℝ) / 10 ^ 15
    hSω := ?_, hSμ := ?_, hωe := ?_, hμe := ?_, hcω := ?_, hcμ := ?_, hugf := ?_ }⟩⟩
  · intro Fc hFc
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hFc
    exact (hω1 pr hpr).1
  · intro Fc hFc
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hFc
    exact pmMuSlice_soundM Kt hL hb hCc hCr (risingFrom_lt 0 _ hriseμ pr hpr) P.t
      (muPass2_all 0 _ hμp pr hpr)
  · exact_mod_cast hwm
  · have : ((muScale : ℕ) : ℝ) ≤ ((mk * wm : ℕ) : ℝ) := by exact_mod_cast hscale
    rw [muScale_cast] at this
    push_cast at this
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
    linarith
  · rw [List.map_map]
    have := slicePairs_chain 0 w ws' _ (le_refl _)
    have hlo : ∀ pr, (cω pr).lo = pr.1 ∧ (cω pr).hi = pr.2 := fun pr => pmCert_lo _ _ _ _ _ _
    simpa [Function.comp_def, hlo] using this
  · rw [List.map_map]
    have := slicePairs_chain_div (10 ^ 15) (by norm_num) 0 m mus' ((mk : ℝ) / 10 ^ 15) (le_refl _)
    have hlo : ∀ pr, (cμ pr).lo = (pr.1 : ℝ) / 10 ^ 15 ∧ (cμ pr).hi = (pr.2 : ℝ) / 10 ^ 15 :=
      fun pr => pmCert_lo _ _ _ _ _ _
    simpa [Function.comp_def, hlo] using this
  · intro f hPf
    have hf0 := hf f hPf
    have hfl : ∀ a, fl a = inUgfPrefix f a := fun a => by simp only [fl, hPf]
    rw [hPf] at hfs
    obtain ⟨w0, ws0, hws, -, hend⟩ := slicesOk_spec hfs
    obtain ⟨rfl, rfl⟩ := List.cons.inj hws
    have hp0 : inUgfPrefix f 0 = true := by
      simp only [inUgfPrefix, decide_eq_true_eq]
      have : 0 < f.num := Rat.num_pos.mpr hf0
      push_cast; omega
    refine ⟨((slicePairs 0 (w :: ws')).filter fun pr => inUgfPrefix f pr.1).map cω, ?_, ?_⟩
    · intro Fc hFc
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hFc
      obtain ⟨hpr, hin⟩ := List.mem_filter.mp hpr
      have h1 := hω1 pr hpr
      exact freqLeafSem2M_of_pm Kt hb h1.1 (h1.2 (by rw [hfl]; exact hin))
    · rw [List.map_map]
      have := ugfPairs_chain f 0 w ws' hp0 hrise hend
      have hlo : ∀ pr, (cω pr).lo = pr.1 ∧ (cω pr).hi = pr.2 := fun pr => pmCert_lo _ _ _ _ _ _
      simpa [Function.comp_def, hlo] using this

theorem checkPTree2_allLeavesD (Cd : DevCheck) (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n) (P : PMSpec) :
    ∀ (k : ℕ) (t : PTree) (B : NetCheck.Box), Dev.checkPTree2 Cd N Sp G P k t B = true →
      B.length = 7 + nx →
      PTree.AllLeaves (fun IB d g ws mus => Dev.checkPMLeaf2 Cd N (boxOf IB) d Sp G P g ws mus = true) t
        (ibox (7 + nx) B)
  | _, .leaf d g ws mus, B, h, hl => by
    simp only [PTree.AllLeaves, boxOf_ibox hl]
    simpa [Dev.checkPTree2] using h
  | 0, .split _ _ _ _, _, h, _ => by simp [Dev.checkPTree2] at h
  | k + 1, .split dim cut lo hi, B, h, hl => by
    simp only [Dev.checkPTree2, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    refine ⟨hl ▸ hd, ?_, ?_⟩
    · rw [← ibox_lowerBox B dim cut hd]
      exact checkPTree2_allLeavesD Cd N Sp G P k lo _ hlo (by rw [lowerBox_length, hl])
    · rw [← ibox_upperBox B dim cut hd]
      exact checkPTree2_allLeavesD Cd N Sp G P k hi _ hhi (by rw [upperBox_length, hl])

theorem checkPMLeaf2_leafOKD {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {Sp : Spec n}
    {G : GainSpec n} {P : PMSpec} {gd : GainData} {ws mus : List ℕ}
    (h : Dev.checkPMLeaf2 Cd N B L Sp G P gd ws mus = true) : LeafOK N B L := by
  simp only [Dev.checkPMLeaf2, Dev.checkGLeaf, Dev.checkLeaf, Bool.and_eq_true] at h
  exact LeafOK.of_structureOk h.1.1.1

include Kt Kc in
/-- **The S3 PM checker is sound** (cover form): DC solution, spec, local uniqueness, gain, the
S2 phase margin, and the S2 UGF when the spec gives `f`. -/
theorem checkCoverPM2_sound_allM (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (P : PMSpec) (dev : String) (hk : G.kind = .loop dev)
    (t : PTree) (h : Dev.checkCoverPM2 Cd N R Sp G P t = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v ∧
      (∀ v', IsDCSolutionM Md N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGainM Md N G p v ∧ MeetsPM2M Md Mc N p v dev P.t ∧
      ∀ f, P.f = some f → MeetsUGF2M Md Mc N p v dev (f : ℝ) := by
  simp only [Dev.checkCoverPM2, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hst⟩, hR⟩, ht⟩ := h
  obtain ⟨hinv, hfd, hn, hcp, htp⟩ := pmStructureOk2_spec hst
  have hf : ∀ f, P.f = some f → 0 < f := fun f hPf => by
    rw [hPf, Option.getD_some] at hfd; exact_mod_cast hfd
  refine ⟨exists_in_of_rangesOk hR, fun p hp => ?_⟩
  obtain ⟨IB, d, g, ws, mus, hc, hmem⟩ := PTree.cover _ t _
    (checkPTree2_allLeavesD Cd N Sp G P _ t _ ht (rootBox_length hR)) p.toVec (rootBox_mem hR p hp)
  have hX := xNonneg_of_leaf (checkPMLeaf2_leafOKD hc) hn hcp
  obtain ⟨hL, hG, ⟨O⟩⟩ := checkPMLeaf2_soundM Kt Kc hk hinv hf hc
  rw [ibox_boxOf] at hL hG O
  -- the DC part and the gain, as in `gain_ugf2_of_leaf`
  obtain ⟨y, hy, hsol, hin, huniq⟩ := leaf_unique_in_tubeM Kt N Sp _ _ hL p hmem
  obtain ⟨-, -, -, -, hrad, Bm, ρ, -, -, hall⟩ := hL
  have hty := (hall p hmem).2 y hy
  have hbox : ∀ C, CapAdmM Md Mc N p ((leafCert N (boxOf IB) d).centre N.T0 p + y) C →
      InCapBox (capCcD Cd N (leafCert N (boxOf IB) d).regs) (capCrD Cd N (leafCert N (boxOf IB) d).regs) C :=
    fun C hC => capAdmM_boxM Kc N p _ _ hty.1 C hC
  have hne := capAdmM_nonemptyM Kc N p ((leafCert N (boxOf IB) d).centre N.T0 p + y) hX
  refine ⟨(leafCert N (boxOf IB) d).centre N.T0 p + y, hsol, hty.2.1, fun v' hv' hnear => ?_,
    meetsGainM_of_leaf Kt N G _ _ _ hG p hmem y hy hty.1,
    meetsPM2M_of_slices Kt Mc N dev _ _ P.t _ _ O.Sω O.Sμ O.hSω O.hSμ O.ωe O.μe O.hωe O.hμe O.hcω O.hcμ
      p hmem y hy hty.1 hbox hne htp,
    fun f hPf => ?_⟩
  · have hy' : v' - (leafCert N (boxOf IB) d).centre N.T0 p ∈ tube (leafCert N (boxOf IB) d).w := by
      refine mem_tube_of_near _ y (v' - (leafCert N (boxOf IB) d).centre N.T0 p)
        (leafCert N (boxOf IB) d).η hin fun i => ?_
      have := hnear i
      simp only [Pi.add_apply] at this
      simp only [Pi.sub_apply]
      calc |v' i - (leafCert N (boxOf IB) d).centre N.T0 p i - y i| =
            |v' i - ((leafCert N (boxOf IB) d).centre N.T0 p i + y i)| := by ring_nf
        _ ≤ ((Sp.rad i : ℚ) : ℝ) := this
        _ ≤ (leafCert N (boxOf IB) d).η * (leafCert N (boxOf IB) d).w i := hrad i
    have := huniq _ hy' (by simpa using hv')
    rw [← this]; simp
  · obtain ⟨S, hS, hch⟩ := O.hugf f hPf
    exact meetsUGF2M_of_slices Kt Mc N dev _ _ _ _ S hS _ (f : ℝ) (by exact_mod_cast hf f hPf) hch
      (le_refl _) p hmem y hy hty.1 hbox hne

include Kt Kc in
/-- **The S3 PM checker is sound**: `MeetsGain ∧ MeetsPM2`. -/
theorem checkCoverPM2_soundM (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (P : PMSpec) (dev : String) (hk : G.kind = .loop dev)
    (t : PTree) (h : Dev.checkCoverPM2 Cd N R Sp G P t = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v ∧
      (∀ v', IsDCSolutionM Md N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGainM Md N G p v ∧ MeetsPM2M Md Mc N p v dev P.t := by
  obtain ⟨hne, hall⟩ := checkCoverPM2_sound_allM Kt Kc N R Sp G P dev hk t h
  refine ⟨hne, fun p hp => ?_⟩
  obtain ⟨v, h1, h2, h3, h4, h5, -⟩ := hall p hp
  exact ⟨v, h1, h2, h3, h4, h5⟩

include Kt Kc in
/-- **The S3 PM checker with `[spec.ugf]` is sound**: `MeetsGain ∧ MeetsUGF2 ∧ MeetsPM2`. -/
theorem checkCoverPMUgf2_soundM (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (P : PMSpec) (f : ℚ) (hf : P.f = some f) (dev : String)
    (hk : G.kind = .loop dev) (t : PTree) (h : Dev.checkCoverPM2 Cd N R Sp G P t = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v ∧
      (∀ v', IsDCSolutionM Md N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGainM Md N G p v ∧ MeetsUGF2M Md Mc N p v dev (f : ℝ) ∧ MeetsPM2M Md Mc N p v dev P.t := by
  obtain ⟨hne, hall⟩ := checkCoverPM2_sound_allM Kt Kc N R Sp G P dev hk t h
  refine ⟨hne, fun p hp => ?_⟩
  obtain ⟨v, h1, h2, h3, h4, h5, h6⟩ := hall p hp
  exact ⟨v, h1, h2, h3, h4, h6 f hf, h5⟩

include Kt Kc in
/-- **The S3 PM checker is sound** (certificate text `NC5`). -/
theorem checkPMCert2_soundM (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (G : GainSpec n)
    (P : PMSpec) (dev : String) (hk : G.kind = .loop dev)
    (s : String) (h : Dev.checkPMCert2 Cd N R Sp G P s = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v ∧
      (∀ v', IsDCSolutionM Md N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGainM Md N G p v ∧ MeetsPM2M Md Mc N p v dev P.t := by
  unfold Dev.checkPMCert2 at h
  split at h
  · exact checkCoverPM2_soundM Kt Kc N R Sp G P dev hk _ h
  · exact absurd h (by simp)

include Kt Kc in
/-- **The S3 PM checker with `[spec.ugf]` is sound** (certificate text `NC5`). -/
theorem checkPMUgfCert2_soundM (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (P : PMSpec) (f : ℚ) (hf : P.f = some f) (dev : String)
    (hk : G.kind = .loop dev) (s : String) (h : Dev.checkPMCert2 Cd N R Sp G P s = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v ∧
      (∀ v', IsDCSolutionM Md N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGainM Md N G p v ∧ MeetsUGF2M Md Mc N p v dev (f : ℝ) ∧ MeetsPM2M Md Mc N p v dev P.t := by
  unfold Dev.checkPMCert2 at h
  split at h
  · exact checkCoverPMUgf2_soundM Kt Kc N R Sp G P f hf dev hk _ h
  · exact absurd h (by simp)


end NetSound
