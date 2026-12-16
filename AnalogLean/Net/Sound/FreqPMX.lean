import AnalogLean.Net.Sound.FreqPM
import AnalogLean.Net.Sound.Degrees
import AnalogLean.Net.FreqXover
import NetCheck.FreqPMX

/-!
# Soundness of the crossover checker (spec §13.13)

`checkPMXCert_sound`: a passing `checkPMXCert` gives, at every parameter point of the ranges, a DC
solution meeting the spec, locally unique, with `MeetsGain`, `MeetsUGF2 f`, `MeetsXover2 f fhi`
and `MeetsPMDeg2 θ`.

Layout:
* `pmxSliceOk` gives §13.11's `pmSliceOk` (`pmxSliceOk_pm`), so every §13.11 lemma applies, and
  the leaf check gives §13.11's leaf check (`checkPMXLeaf_pm`);
* a tail slice gives `‖T‖ < 1` on the slice (`TailSem2`, `pmxSliceOk_tail`): the axis box with
  `|T|²_hi < 1` (`norm_lt_one_of_encl`) or the rotated box with `|T'|²_hi < a² + b²`
  (`norm_lt_one_of_rot`);
* the leaf: every `ω ≥ 2π·fhi` lies in a tail `ω` slice or in the `μ` range (`checkPMXLeaf_tail`);
* the cover: the §13.11 conclusions at the leaf's point, the tail there, the crossing by
  `Net.exists_crossover`, the degrees by `Degrees.degOk_sound`.
-/

namespace NetSound

open NetCheck Net Matrix

variable {n r nx : ℕ}

/-! ## `pmxSliceOk` gives `pmSliceOk` -/

theorem pmxSliceOk_pm {n Lt o : ℕ} {σ : ℤ} {t : ℚ} {ugf tail : Bool}
    {A : List (ℕ × ℕ × NetCheck.Form)} {b : List (ℕ × NetCheck.Form)}
    (h : pmxSliceOk n Lt o σ t ugf tail A b = true) : pmSliceOk n Lt o σ t ugf A b = true := by
  unfold pmxSliceOk at h
  simp only at h
  split at h
  · exact absurd h (by simp)
  rename_i K hK
  split at h
  · exact absurd h (by simp)
  rename_i x u hxu
  simp only [pmSliceOk, hK, hxu]
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  obtain ⟨⟨hu, -⟩, hv⟩ := h
  refine ⟨hu, ?_⟩
  rcases hv with hv | hv
  · exact Or.inl hv
  · right
    by_cases hab : 0 < (rotPair n o σ x).1 * (rotPair n o σ x).1 +
        (rotPair n o σ x).2 * (rotPair n o σ x).2
    · simp only [hab, decide_true, ↓reduceIte] at hv ⊢
      refine ⟨trivial, ?_⟩
      split at hv
      · rename_i y v hyv
        simp only [hyv]
        exact hv
      · exact absurd hv (by simp)
    · simp [hab] at hv

/-! ## Below 1 -/

theorem norm_lt_one_of_rot {T : ℂ} {a b lr hr li hi : ℝ} (hab : 0 < a ^ 2 + b ^ 2)
    (hre : lr ≤ (((a : ℂ) - (b : ℂ) * Complex.I) * T).re ∧
      (((a : ℂ) - (b : ℂ) * Complex.I) * T).re ≤ hr)
    (him : li ≤ (((a : ℂ) - (b : ℂ) * Complex.I) * T).im ∧
      (((a : ℂ) - (b : ℂ) * Complex.I) * T).im ≤ hi)
    (h : magHi lr hr + magHi li hi < a ^ 2 + b ^ 2) : ‖T‖ < 1 := by
  set X := (((a : ℂ) - (b : ℂ) * Complex.I) * T).re with hX
  set Y := (((a : ℂ) - (b : ℂ) * Complex.I) * T).im with hY
  have eX : X = a * T.re + b * T.im := by simp [hX, Complex.mul_re]
  have eY : Y = a * T.im - b * T.re := by simp [hY, Complex.mul_im]; ring
  have hX2 := sq_le_magHi hre.1 hre.2
  have hY2 := sq_le_magHi him.1 him.2
  have hn : ‖T‖ ^ 2 = T.re ^ 2 + T.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hXY : X ^ 2 + Y ^ 2 = (a ^ 2 + b ^ 2) * (T.re ^ 2 + T.im ^ 2) := by rw [eX, eY]; ring
  have h2 : ‖T‖ ^ 2 < 1 := by
    rw [hn]
    by_contra hc
    push_neg at hc
    nlinarith
  nlinarith [norm_nonneg T]

/-- `belowAxis` (with `σ = −1`) gives `|T|²_hi < 1` on the box of `T = −x̃ ± u`. -/
theorem belowAxis_sound {g : ℕ} {x u : List ℤ} (h : belowAxis n g (-1) x u = true) :
    magHi (-ofFx (x.getD g 0) - ofFx (u.getD g 0)) (-ofFx (x.getD g 0) + ofFx (u.getD g 0)) +
      magHi (-ofFx (x.getD (n + g) 0) - ofFx (u.getD (n + g) 0))
        (-ofFx (x.getD (n + g) 0) + ofFx (u.getD (n + g) 0)) < 1 := by
  simp only [belowAxis, decide_eq_true_eq] at h
  have e : ∀ c w : ℤ, -ofFx c - ofFx w = ofFx (-1 * c - w) ∧ -ofFx c + ofFx w = ofFx (-1 * c + w) :=
    fun c w => by constructor <;> simp only [ofFx] <;> push_cast <;> ring
  rw [(e _ _).1, (e _ _).2, (e (x.getD (n + g) 0) _).1, (e (x.getD (n + g) 0) _).2]
  rw [magHi_cast, magHi_cast, ← add_div, div_lt_one (by positivity)]
  have : ((sqHi (-1 * x.getD g 0 - u.getD g 0) (-1 * x.getD g 0 + u.getD g 0) +
      sqHi (-1 * x.getD (n + g) 0 - u.getD (n + g) 0) (-1 * x.getD (n + g) 0 + u.getD (n + g) 0)
      : ℤ) : ℝ) < ((NetCheck.D * NetCheck.D : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at this; rw [D_cast] at this
  linarith

/-- `belowRot` (with `σ = −1`) gives `|T'|²_hi < a² + b²` on the box of `T' = −ỹ ± v`. -/
theorem belowRot_sound {g : ℕ} {a b : ℤ} {y v : List ℤ} (h : belowRot n g (-1) a b y v = true) :
    magHi (-ofFx (y.getD g 0) - ofFx (v.getD g 0)) (-ofFx (y.getD g 0) + ofFx (v.getD g 0)) +
      magHi (-ofFx (y.getD (n + g) 0) - ofFx (v.getD (n + g) 0))
        (-ofFx (y.getD (n + g) 0) + ofFx (v.getD (n + g) 0)) < (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
  simp only [belowRot, decide_eq_true_eq] at h
  have e : ∀ c w : ℤ, -ofFx c - ofFx w = ofFx (-1 * c - w) ∧ -ofFx c + ofFx w = ofFx (-1 * c + w) :=
    fun c w => by constructor <;> simp only [ofFx] <;> push_cast <;> ring
  rw [(e _ _).1, (e _ _).2, (e (y.getD (n + g) 0) _).1, (e (y.getD (n + g) 0) _).2]
  rw [magHi_cast, magHi_cast, ← add_div, div_lt_iff₀ (by positivity)]
  have : ((sqHi (-1 * y.getD g 0 - v.getD g 0) (-1 * y.getD g 0 + v.getD g 0) +
      sqHi (-1 * y.getD (n + g) 0 - v.getD (n + g) 0) (-1 * y.getD (n + g) 0 + v.getD (n + g) 0)
      : ℤ) : ℝ) < (((a * a + b * b) * (NetCheck.D * NetCheck.D) : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at this; rw [D_cast] at this
  nlinarith

/-- **What a tail slice means**: at every point of the leaf's box and tube where the guards hold,
every `s` of the slice and every `C` of the capacitance box, the loop gain at `pmOmega kind s`
exists and has modulus below 1. -/
def TailSem2 (N : Netlist n r nx) (dev : String) (B : Box (7 + nx)) (L : LeafCert n nx)
    (kind : SliceKind) (lo hi : ℝ) (Cc Cr : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ p : Params nx, B.Mem p.toVec → ∀ y ∈ tube L.w, Guards N p L.regs (L.centre N.T0 p + y) →
    ∀ s, lo ≤ s → s ≤ hi → (kind = .mu → 0 < s) → ∀ C, InCapBox Cc Cr C →
      ∃ T, LoopGainAtC N p (L.centre N.T0 p + y) dev C (pmOmega kind s) T ∧ ‖T‖ < 1

/-- A slice that passes `pmxSliceOk` with the tail test meets `TailSem2` (hypotheses as
`pmSliceOk_sound`). -/
theorem pmxSliceOk_tail {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {dev : String}
    {g : Fin n} (hb : N.brkGate dev = some g) {Ccr Crr : Matrix (Fin n) (Fin n) ℝ} (t : ℚ)
    (ugf : Bool) (kind : SliceKind) (lo hi : ℝ) (A : List (ℕ × ℕ × NetCheck.Form))
    (bv : List (ℕ × NetCheck.Form))
    (hpt : ∀ p : Params nx, (ibox (7 + nx) B).toBox.Mem p.toVec → ∀ y ∈ tube (leafCert N B L).w,
      ∀ s, lo ≤ s → s ≤ hi → ∀ Cm, InCapBox Ccr Crr Cm → ∃ σ'' : ℕ → ℝ, Val σ'' ∧
        JOK (n := n + n) (tubeLt N + 1) σ'' A
          (pmK kind (jacM (N.breakAt dev) (p.snocExt (((leafCert N B L).centre N.T0 p + y) g))
            (leafCert N B L).regs ((leafCert N B L).centre N.T0 p + y)) Cm s) ∧
        ROK (n := n + n) (tubeLt N + 1) σ'' bv
          (fun I => -(pmR kind (extDer (N.breakAt dev) (p.snocExt (((leafCert N B L).centre N.T0 p + y) g))
            (leafCert N B L).regs ((leafCert N B L).centre N.T0 p + y) (Fin.last nx)) s) I))
    (h : pmxSliceOk n (tubeLt N) g.val (-1) t ugf true A bv = true) :
    TailSem2 N dev (ibox (7 + nx) B).toBox (leafCert N B L) kind lo hi Ccr Crr := by
  set Lt := tubeLt N
  unfold pmxSliceOk at h
  simp only at h
  split at h
  · exact absurd h (by simp)
  rename_i K hK
  split at h
  · exact absurd h (by simp)
  rename_i x u hxu
  obtain ⟨-, hl, hpos, hrows⟩ := pmEncl_spec hxu
  obtain ⟨hBq, hself⟩ := encl_rows (Lt := Lt) K x u lo hi A bv hl hrows
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_true,
    Bool.false_or] at h
  obtain ⟨⟨-, htail⟩, -⟩ := h
  intro p hp y hy hG s hlo hhi hs C hC
  obtain ⟨σ'', hσ'', hJA, hRB⟩ := hpt p hp y hy s hlo hhi C hC
  have hw : ∀ i, 0 < (encCert (n := n) K x u lo hi).w i := gainW_pos (n := n + n) ⟨K, x, u⟩ hpos
  have hq : (encCert (n := n) K x u lo hi).q < 1 := by show (9 / 10 : ℝ) < 1; norm_num
  have hfx : ∀ (K' : List (List ℤ)) (x' u' : List ℤ),
      (encCert (n := n) K' x' u' lo hi).xt (reIx g) = ofFx (x'.getD g.val 0) ∧
      (encCert (n := n) K' x' u' lo hi).xt (imIx g) = ofFx (x'.getD (n + g.val) 0) ∧
      (encCert (n := n) K' x' u' lo hi).w (reIx g) = ofFx (u'.getD g.val 0) ∧
      (encCert (n := n) K' x' u' lo hi).w (imIx g) = ofFx (u'.getD (n + g.val) 0) :=
    fun K' x' u' => ⟨rfl, rfl, rfl, rfl⟩
  rcases htail with hax | hrot
  · have hbd := encl_bounds hσ'' K x u lo hi hJA hRB
    rw [← rotR_one_zero (pmR kind _ s)] at hbd
    obtain ⟨T, hT, hre, him⟩ := loopGainAtC_of_slice_rot N p dev hb (leafCert N B L).regs _ hG C
      kind s hs 1 0 (by norm_num) _ _ _ hw hq hBq hself hbd
    have e : ((1 : ℝ) : ℂ) - ((0 : ℝ) : ℂ) * Complex.I = 1 := by simp
    rw [e, one_mul] at hre him
    obtain ⟨e1, e2, e3, e4⟩ := hfx K x u
    rw [e1, e3] at hre
    rw [e2, e4] at him
    have hre' := abs_le.mp hre
    have him' := abs_le.mp him
    have hm := belowAxis_sound hax
    refine ⟨T, hT, norm_lt_one_of_encl ⟨?_, ?_⟩ ⟨?_, ?_⟩ hm⟩ <;>
      linarith [hre'.1, hre'.2, him'.1, him'.2]
  · split at hrot
    · rename_i y' v' hyv
      set ab := rotPair n g.val (-1) x
      split at hyv
      · rename_i hab
        simp only [decide_eq_true_eq] at hab
        obtain ⟨-, hl', hpos', hrows'⟩ := pmEncl_spec hyv
        obtain ⟨hBq', hself'⟩ :=
          encl_rows (Lt := Lt) K y' v' lo hi A (rotB n ab.1 ab.2 bv) hl' hrows'
        have hbd := encl_bounds hσ'' K y' v' lo hi hJA (rotB_rok hRB ab.1 ab.2)
        have hab' : (0 : ℝ) < (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2 := by
          exact_mod_cast (show 0 < ab.1 ^ 2 + ab.2 ^ 2 by nlinarith [hab])
        obtain ⟨T, hT, hre, him⟩ := loopGainAtC_of_slice_rot N p dev hb (leafCert N B L).regs _
          hG C kind s hs (ab.1 : ℝ) (ab.2 : ℝ) hab' _ _ _
          (gainW_pos (n := n + n) ⟨K, y', v'⟩ hpos') (by show (9 / 10 : ℝ) < 1; norm_num)
          hBq' hself' hbd
        obtain ⟨e1, e2, e3, e4⟩ := hfx K y' v'
        rw [e1, e3] at hre
        rw [e2, e4] at him
        have hre' := abs_le.mp hre
        have him' := abs_le.mp him
        have hm := belowRot_sound hrot
        refine ⟨T, hT, norm_lt_one_of_rot hab' ⟨?_, ?_⟩ ⟨?_, ?_⟩ hm⟩ <;>
          linarith [hre'.1, hre'.2, him'.1, him'.2]
      · exact absurd hyv (by simp)
    · exact absurd hrot (by simp)

/-! ## The slice lists -/

theorem omegaPassX_all {n Lt o : ℕ} {σ : ℤ} {f : ℚ} {P : PMSpec} {X : XSpec}
    {M : List (ℕ × ℕ × NetCheck.Form)} {r : List (ℕ × NetCheck.Form)} {Cc Cr : List (List ℚ)} :
    ∀ (p : ℕ) (ws : List ℕ), omegaPassX n Lt o σ f P X M r Cc Cr p ws = true →
      ∀ pr ∈ slicePairs p ws, pmxSliceOk n Lt o σ P.t (inUgfPrefix f pr.1) (inTail X.fhi pr.2)
        (sliceA2 n Lt M Cc Cr pr.1 pr.2) (sliceB Lt r) = true
  | _, [], _, pr, hpr => by simp [slicePairs] at hpr
  | p, w :: ws, h, pr, hpr => by
    simp only [omegaPassX, Bool.and_eq_true] at h
    simp only [slicePairs, List.mem_cons] at hpr
    rcases hpr with rfl | hpr
    · exact h.1
    · exact omegaPassX_all w ws h.2 pr hpr

theorem muPassX_all {n Lt o : ℕ} {σ : ℤ} {t : ℚ} {M : List (ℕ × ℕ × NetCheck.Form)}
    {r : List (ℕ × NetCheck.Form)} {Cc Cr : List (List ℚ)} :
    ∀ (p : ℕ) (ws : List ℕ), muPassX n Lt o σ t M r Cc Cr p ws = true →
      ∀ pr ∈ slicePairs p ws, pmxSliceOk n Lt o σ t false true
        (muA2 n Lt M Cc Cr pr.1 pr.2) (muB n Lt r pr.1 pr.2) = true
  | _, [], _, pr, hpr => by simp [slicePairs] at hpr
  | p, w :: ws, h, pr, hpr => by
    simp only [muPassX, Bool.and_eq_true] at h
    simp only [slicePairs, List.mem_cons] at hpr
    rcases hpr with rfl | hpr
    · exact h.1
    · exact muPassX_all w ws h.2 pr hpr

theorem omegaPassX_pm {n Lt o : ℕ} {σ : ℤ} {f : ℚ} {P : PMSpec} {X : XSpec}
    {M : List (ℕ × ℕ × NetCheck.Form)} {r : List (ℕ × NetCheck.Form)} {Cc Cr : List (List ℚ)}
    (hf : P.f = some f) :
    ∀ (p : ℕ) (ws : List ℕ), omegaPassX n Lt o σ f P X M r Cc Cr p ws = true →
      omegaPass2 n Lt o σ P M r Cc Cr p ws = true
  | _, [], _ => by simp [omegaPass2]
  | p, w :: ws, h => by
    simp only [omegaPassX, Bool.and_eq_true] at h
    simp only [omegaPass2, Bool.and_eq_true, hf]
    exact ⟨pmxSliceOk_pm h.1, omegaPassX_pm hf w ws h.2⟩

theorem muPassX_pm {n Lt o : ℕ} {σ : ℤ} {t : ℚ} {M : List (ℕ × ℕ × NetCheck.Form)}
    {r : List (ℕ × NetCheck.Form)} {Cc Cr : List (List ℚ)} :
    ∀ (p : ℕ) (ws : List ℕ), muPassX n Lt o σ t M r Cc Cr p ws = true →
      muPass2 n Lt o σ t M r Cc Cr p ws = true
  | _, [], _ => by simp [muPass2]
  | p, w :: ws, h => by
    simp only [muPassX, Bool.and_eq_true] at h
    simp only [muPass2, Bool.and_eq_true]
    exact ⟨pmxSliceOk_pm h.1, muPassX_pm w ws h.2⟩

/-! ## Leaf, tree, cover: the §13.11 check -/

theorem pmxStructureOk_spec {N : Netlist n r nx} {G : GainSpec n} {P : PMSpec} {X : XSpec}
    (h : pmxStructureOk N G P X = true) :
    ∃ f, P.f = some f ∧ pmStructureOk2 N G P = true ∧ f ≤ X.fhi ∧ degOk P.t X.deg X.us = true := by
  unfold pmxStructureOk at h
  split at h
  · rename_i f hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨f, hf, h.1.1, h.1.2, h.2⟩
  · exact absurd h (by simp)

theorem pmxLeafOk_pm {N : Netlist n r nx} {G : GainSpec n} {P : PMSpec} {X : XSpec}
    {B : NetCheck.Box} {L : LeafData} {ws mus : List ℕ}
    (h : pmxLeafOk N G P X B L ws mus = true) : pmLeafOk2 N G P B L ws mus = true := by
  unfold pmxLeafOk at h
  simp only at h
  split at h
  · exact absurd h (by simp)
  rename_i f hf
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsl, hfs⟩, hω⟩, hμ⟩ := h
  simp only [pmLeafOk2, Bool.and_eq_true, hf]
  exact ⟨⟨⟨hsl, hfs⟩, omegaPassX_pm hf 0 _ hω⟩, muPassX_pm 0 _ hμ⟩

theorem checkPMXLeaf_pm {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {Sp : Spec n}
    {G : GainSpec n} {P : PMSpec} {X : XSpec} {gd : GainData} {ws mus : List ℕ}
    (h : checkPMXLeaf N B L Sp G P X gd ws mus = true) : checkPMLeaf2 N B L Sp G P gd ws mus = true := by
  simp only [checkPMXLeaf, Bool.and_eq_true] at h
  simp only [checkPMLeaf2, Bool.and_eq_true]
  exact ⟨h.1, pmxLeafOk_pm h.2⟩

theorem checkPXTree_allLeaves (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n) (P : PMSpec)
    (X : XSpec) :
    ∀ (k : ℕ) (t : PTree) (B : NetCheck.Box), checkPXTree N Sp G P X k t B = true →
      B.length = 7 + nx →
      PTree.AllLeaves (fun IB d g ws mus => checkPMXLeaf N (boxOf IB) d Sp G P X g ws mus = true) t
        (ibox (7 + nx) B)
  | _, .leaf d g ws mus, B, h, hl => by
    simp only [PTree.AllLeaves, boxOf_ibox hl]
    simpa [checkPXTree] using h
  | 0, .split _ _ _ _, _, h, _ => by simp [checkPXTree] at h
  | k + 1, .split dim cut lo hi, B, h, hl => by
    simp only [checkPXTree, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    refine ⟨hl ▸ hd, ?_, ?_⟩
    · rw [← ibox_lowerBox B dim cut hd]
      exact checkPXTree_allLeaves N Sp G P X k lo _ hlo (by rw [lowerBox_length, hl])
    · rw [← ibox_upperBox B dim cut hd]
      exact checkPXTree_allLeaves N Sp G P X k hi _ hhi (by rw [upperBox_length, hl])

/-! ## The tail at a leaf -/

/-- `inTail fhi w` when `2·3.1415·fhi < w`. -/
theorem inTail_of_lt {fhi : ℚ} {w : ℕ} (h : 2 * (3.1415 : ℝ) * (fhi : ℝ) < w) :
    inTail fhi w = true := by
  simp only [inTail, decide_eq_true_eq]
  have hd : (0 : ℝ) < fhi.den := by exact_mod_cast fhi.den_pos
  have e : (fhi : ℝ) = fhi.num / fhi.den := Rat.cast_def fhi
  rw [e] at h
  have h' : (2 * 31415 * fhi.num : ℝ) < (w : ℝ) * 10000 * fhi.den := by
    have := mul_lt_mul_of_pos_right h (show (0 : ℝ) < 10000 * fhi.den by positivity)
    field_simp at this
    nlinarith
  exact_mod_cast h'

/-- Hypotheses of `pmSliceOk_sound` for an `ω` slice (as in `pmOmegaSlice_sound`). -/
theorem omega_hpt {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData}
    (hL : LeafOK N B L) {dev : String} {g : Fin n}
    {Cc Cr : List (List ℚ)} {Ccr Crr : Matrix (Fin n) (Fin n) ℝ}
    (hCc : ∀ i k : Fin n, (((Cc.getD i.val []).getD k.val 0 : ℚ) : ℝ) = Ccr i k)
    (hCr : ∀ i k : Fin n, (((Cr.getD i.val []).getD k.val 0 : ℚ) : ℝ) = Crr i k)
    {wa wb : ℕ} (hab : wa < wb) :
    ∀ p : Params nx, (ibox (7 + nx) B).toBox.Mem p.toVec → ∀ y ∈ tube (leafCert N B L).w,
      ∀ s, (wa : ℝ) ≤ s → s ≤ wb → ∀ Cm, InCapBox Ccr Crr Cm → ∃ σ'' : ℕ → ℝ, Val σ'' ∧
        JOK (n := n + n) (tubeLt N + 1) σ'' (sliceA2 n (tubeLt N) (brkJac N dev g.val B L) Cc Cr wa wb)
          (pmK .omega (jacM (N.breakAt dev) (p.snocExt (((leafCert N B L).centre N.T0 p + y) g))
            (leafCert N B L).regs ((leafCert N B L).centre N.T0 p + y)) Cm s) ∧
        ROK (n := n + n) (tubeLt N + 1) σ'' (sliceB (tubeLt N) (brkR N dev g.val B L))
          (fun I => -(pmR .omega (extDer (N.breakAt dev) (p.snocExt (((leafCert N B L).centre N.T0 p + y) g))
            (leafCert N B L).regs ((leafCert N B L).centre N.T0 p + y) (Fin.last nx)) s) I) := by
  intro p hp y hy ω hlo hhi Cm hCm
  set Lt := tubeLt N
  obtain ⟨σ', hσ', -, hJ, hP⟩ := brkJac_encl hL hp hy dev g
  have hRk := extR_ok hP (Fin.last nx) (lamExt_breakAt_last N dev)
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

/-- Hypotheses of `pmSliceOk_sound` for a `μ` slice (as in `pmMuSlice_sound`). -/
theorem mu_hpt {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData}
    (hL : LeafOK N B L) {dev : String} {g : Fin n}
    {Cc Cr : List (List ℚ)} {Ccr Crr : Matrix (Fin n) (Fin n) ℝ}
    (hCc : ∀ i k : Fin n, (((Cc.getD i.val []).getD k.val 0 : ℚ) : ℝ) = Ccr i k)
    (hCr : ∀ i k : Fin n, (((Cr.getD i.val []).getD k.val 0 : ℚ) : ℝ) = Crr i k)
    {ma mb : ℕ} (hab : ma < mb) :
    ∀ p : Params nx, (ibox (7 + nx) B).toBox.Mem p.toVec → ∀ y ∈ tube (leafCert N B L).w,
      ∀ s, (ma : ℝ) / 10 ^ 15 ≤ s → s ≤ (mb : ℝ) / 10 ^ 15 → ∀ Cm, InCapBox Ccr Crr Cm →
        ∃ σ'' : ℕ → ℝ, Val σ'' ∧
        JOK (n := n + n) (tubeLt N + 1) σ'' (muA2 n (tubeLt N) (brkJac N dev g.val B L) Cc Cr ma mb)
          (pmK .mu (jacM (N.breakAt dev) (p.snocExt (((leafCert N B L).centre N.T0 p + y) g))
            (leafCert N B L).regs ((leafCert N B L).centre N.T0 p + y)) Cm s) ∧
        ROK (n := n + n) (tubeLt N + 1) σ'' (muB n (tubeLt N) (brkR N dev g.val B L) ma mb)
          (fun I => -(pmR .mu (extDer (N.breakAt dev) (p.snocExt (((leafCert N B L).centre N.T0 p + y) g))
            (leafCert N B L).regs ((leafCert N B L).centre N.T0 p + y) (Fin.last nx)) s) I) := by
  intro p hp y hy μ hlo hhi Cm hCm
  set Lt := tubeLt N
  obtain ⟨σ', hσ', -, hJ, hP⟩ := brkJac_encl hL hp hy dev g
  have hRk := extR_ok hP (Fin.last nx) (lamExt_breakAt_last N dev)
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

/-- **The tail at a leaf.** A passing leaf (with `0 < fhi`) gives, at every point of its box and
tube where the guards hold and every `C` of its capacitance box, `‖T(jω)‖ < 1` for every
`ω ≥ 2π·fhi`. -/
theorem checkPMXLeaf_tail {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {Sp : Spec n}
    {G : GainSpec n} {P : PMSpec} {X : XSpec} {gd : GainData} {ws mus : List ℕ} {dev : String}
    (hk : G.kind = .loop dev) (hinv : G.inverting = false) (hfhi : 0 < X.fhi)
    (h : checkPMXLeaf N B L Sp G P X gd ws mus = true) :
    ∀ p : Params nx, (ibox (7 + nx) B).toBox.Mem p.toVec → ∀ y ∈ tube (leafCert N B L).w,
      Guards N p (leafCert N B L).regs ((leafCert N B L).centre N.T0 p + y) →
      ∀ C, InCapBox (capCc N L.regions) (capCr N L.regions) C →
      ∀ ω : ℝ, 2 * Real.pi * (X.fhi : ℝ) ≤ ω →
        ∃ T, LoopGainAtC N p ((leafCert N B L).centre N.T0 p + y) dev C ω T ∧ ‖T‖ < 1 := by
  simp only [checkPMXLeaf, Bool.and_eq_true] at h
  obtain ⟨hg, hx⟩ := h
  unfold pmxLeafOk at hx
  simp only at hx
  split at hx
  · exact absurd hx (by simp)
  rename_i f hPf
  simp only [Bool.and_eq_true] at hx
  obtain ⟨⟨⟨hsl, -⟩, hωp⟩, hμp⟩ := hx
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
  rw [hM, hR, hO, hS] at hωp hμp
  obtain ⟨w, ws', m, mus', rfl, rfl, hrise, hriseμ, hscale⟩ := pmSlicesOk_spec hsl
  have hCR := capCR_ok N L.regions
  have hCc := fun i k => (hCR i k).1
  have hCr := fun i k => (hCR i k).2
  have hwm := risingFrom_lt_last 0 w ws' hrise
  set wm := (w :: ws').getLast (List.cons_ne_nil _ _)
  set mk := (m :: mus').getLast (List.cons_ne_nil _ _)
  have hfhi' : (0 : ℝ) < X.fhi := by exact_mod_cast hfhi
  intro p hp y hy hG C hC ω hω
  by_cases hle : ω ≤ wm
  · have hch := slicePairs_chain 0 w ws' (wm : ℝ) (le_refl _)
    have hω0 : (0 : ℝ) ≤ ω := le_trans (by positivity) hω
    obtain ⟨s, hs, hlo, hhi⟩ := sliceChain_cover _ _ _ hch ω (by simpa using hω0) hle
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hs
    have hlt := risingFrom_lt 0 _ hrise pr hpr
    have htail : inTail X.fhi pr.2 = true := by
      refine inTail_of_lt ?_
      have hpi := Real.pi_gt_d4
      have : 2 * (3.1415 : ℝ) * X.fhi < 2 * Real.pi * X.fhi := by nlinarith
      linarith
    have hpx := omegaPassX_all 0 _ hωp pr hpr
    rw [htail] at hpx
    have hT := pmxSliceOk_tail hb P.t (inUgfPrefix f pr.1) .omega pr.1 pr.2 _ _
      (omega_hpt hL hCc hCr hlt) hpx
    simpa [pmOmega] using hT p hp y hy hG ω hlo hhi (fun h => nomatch h) C hC
  · have hμe : 1 ≤ ((mk : ℝ) / 10 ^ 15) * (wm : ℝ) := by
      have : ((muScale : ℕ) : ℝ) ≤ ((mk * wm : ℕ) : ℝ) := by exact_mod_cast hscale
      rw [muScale_cast] at this
      push_cast at this
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
      linarith
    have hwm' : (0 : ℝ) < wm := by exact_mod_cast hwm
    obtain ⟨hpos, hinv⟩ := inv_mem_tail hwm' hμe (not_le.mp hle)
    have hch := slicePairs_chain_div (10 ^ 15) (by norm_num) 0 m mus' ((mk : ℝ) / 10 ^ 15)
      (le_refl _)
    obtain ⟨s, hs, hlo, hhi⟩ := sliceChain_cover _ _ _ hch ω⁻¹ (by simpa using hpos.le) hinv
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hs
    have hlt := risingFrom_lt 0 _ hriseμ pr hpr
    have hT := pmxSliceOk_tail hb P.t false .mu ((pr.1 : ℝ) / 10 ^ 15) ((pr.2 : ℝ) / 10 ^ 15) _ _
      (mu_hpt hL hCc hCr hlt) (muPassX_all 0 _ hμp pr hpr)
    simpa [pmOmega, inv_inv] using hT p hp y hy hG ω⁻¹ hlo hhi (fun _ => hpos) C hC

/-! ## The cover and the final theorems -/

/-- **The crossover checker is sound** (cover form). -/
theorem checkCoverPMX_sound (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (P : PMSpec) (X : XSpec) (f : ℚ) (hPf : P.f = some f) (dev : String)
    (hk : G.kind = .loop dev) (t : PTree) (h : checkCoverPMX N R Sp G P X t = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGain N G p v ∧ MeetsUGF2 N p v dev (f : ℝ) ∧
      MeetsXover2 N p v dev (f : ℝ) (X.fhi : ℝ) ∧ MeetsPMDeg2 N p v dev X.deg := by
  simp only [checkCoverPMX, Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, hst⟩, hR⟩, ht⟩ := h
  obtain ⟨f', hPf', hst2, hffhi, hdeg⟩ := pmxStructureOk_spec hst
  rw [hPf, Option.some.injEq] at hPf'
  subst hPf'
  obtain ⟨hinv, hfd, hn, hcp, htp⟩ := pmStructureOk2_spec hst2
  have hf0 : 0 < f := by rw [hPf, Option.getD_some] at hfd; exact_mod_cast hfd
  have hf : ∀ f', P.f = some f' → 0 < f' := fun f' h' => by
    rw [hPf, Option.some.injEq] at h'; exact h' ▸ hf0
  have hfhi : 0 < X.fhi := lt_of_lt_of_le hf0 hffhi
  obtain ⟨hθ, hθa⟩ := Degrees.degOk_sound hdeg
  refine ⟨exists_in_of_rangesOk hR, fun p hp => ?_⟩
  obtain ⟨IB, d, g, ws, mus, hc, hmem⟩ := PTree.cover _ t _
    (checkPXTree_allLeaves N Sp G P X _ t _ ht (rootBox_length hR)) p.toVec (rootBox_mem hR p hp)
  have hc2 := checkPMXLeaf_pm hc
  have hX := xNonneg_of_leaf (checkPMLeaf2_leafOK hc2) hn hcp
  have htail := checkPMXLeaf_tail hk hinv hfhi hc
  obtain ⟨hL, hG, ⟨O⟩⟩ := checkPMLeaf2_sound hk hinv hf hc2
  rw [ibox_boxOf] at hL hG O htail
  obtain ⟨y, hy, hsol, hin, huniq⟩ := leaf_unique_in_tube N Sp _ _ hL p hmem
  obtain ⟨-, -, -, -, hrad, Bm, ρ, -, -, hall⟩ := hL
  have hty := (hall p hmem).2 y hy
  set v := (leafCert N (boxOf IB) d).centre N.T0 p + y
  have hbox : ∀ C, CapAdm N p v C →
      InCapBox (capCc N (leafCert N (boxOf IB) d).regs) (capCr N (leafCert N (boxOf IB) d).regs) C :=
    fun C hC => capAdm_box N p _ _ hty.1 C hC
  have hne := capAdm_nonempty N p v hX
  have hPM : MeetsPM2 N p v dev P.t :=
    meetsPM2_of_slices N dev _ _ P.t _ _ O.Sω O.Sμ O.hSω O.hSμ O.ωe O.μe O.hωe O.hμe O.hcω O.hcμ
      p hmem y hy hty.1 hbox hne htp
  have hUGF : MeetsUGF2 N p v dev (f : ℝ) := by
    obtain ⟨S, hS, hch⟩ := O.hugf f hPf
    exact meetsUGF2_of_slices N dev _ _ _ _ S hS _ (f : ℝ) (by exact_mod_cast hf0) hch
      (le_refl _) p hmem y hy hty.1 hbox hne
  have hfr : (0 : ℝ) < f := by exact_mod_cast hf0
  have hffr : (f : ℝ) ≤ X.fhi := by exact_mod_cast hffhi
  have hbelow : ∀ C, CapAdm N p v C → ∀ ω : ℝ, 2 * Real.pi * (X.fhi : ℝ) ≤ ω →
      ∃ T, LoopGainAtC N p v dev C ω T ∧ ‖T‖ < 1 := fun C hC ω hω =>
    htail p hmem y hy hty.1 C (hbox C hC) ω hω
  refine ⟨v, hsol, hty.2.1, fun v' hv' hnear => ?_, meetsGain_of_leaf N G _ _ _ hG p hmem y hy hty.1,
    hUGF, ⟨hfr, hffr, hne, fun C hC => ⟨hbelow C hC, ?_⟩⟩, ⟨hθ, hne, fun C hC ω hω => ?_⟩⟩
  · have hy' : v' - (leafCert N (boxOf IB) d).centre N.T0 p ∈ tube (leafCert N (boxOf IB) d).w := by
      refine mem_tube_of_near _ y (v' - (leafCert N (boxOf IB) d).centre N.T0 p)
        (leafCert N (boxOf IB) d).η hin fun i => ?_
      have := hnear i
      simp only [v, Pi.add_apply] at this
      simp only [Pi.sub_apply]
      calc |v' i - (leafCert N (boxOf IB) d).centre N.T0 p i - y i| =
            |v' i - ((leafCert N (boxOf IB) d).centre N.T0 p i + y i)| := by ring_nf
        _ ≤ ((Sp.rad i : ℚ) : ℝ) := this
        _ ≤ (leafCert N (boxOf IB) d).η * (leafCert N (boxOf IB) d).w i := hrad i
    have := huniq _ hy' (by simpa using hv')
    show v' = (leafCert N (boxOf IB) d).centre N.T0 p + y
    rw [← this]; simp
  · have hpi := Real.pi_pos
    refine exists_crossover (by nlinarith) (fun ω h1 _ => ?_) ?_ (hbelow C hC _ le_rfl)
    · obtain ⟨T, hT, -⟩ := hPM.2.2 C hC ω (le_trans (by positivity) h1)
      exact ⟨T, hT⟩
    · exact hUGF.2.2 C hC _ (by positivity) le_rfl
  · obtain ⟨T, hT, hm⟩ := hPM.2.2 C hC ω hω
    exact ⟨T, hT, fun h1 => hθa.le.trans (hm h1)⟩

/-- **The crossover checker is sound** (certificate text `NC5`). -/
theorem checkPMXCert_sound (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (P : PMSpec) (X : XSpec) (f : ℚ) (hPf : P.f = some f) (dev : String)
    (hk : G.kind = .loop dev) (s : String) (h : checkPMXCert N R Sp G P X s = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGain N G p v ∧ MeetsUGF2 N p v dev (f : ℝ) ∧
      MeetsXover2 N p v dev (f : ℝ) (X.fhi : ℝ) ∧ MeetsPMDeg2 N p v dev X.deg := by
  unfold checkPMXCert at h
  split at h
  · exact checkCoverPMX_sound N R Sp G P X f hPf dev hk _ h
  · exact absurd h (by simp)

end NetSound
