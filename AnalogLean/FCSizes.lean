import AnalogLean.FoldedCascode
/-
  From transistor sizes to the gain bound `gain_cert`, under hand-entered square-law relations.

  Each device is described by process + geometry + bias:
    μCox (A/V² → µA/V²), W/L, L (µm), drain current I (µA),
    λ = λ0 / L  (channel-length modulation),  gmb = η·gm (body effect)
  and its small-signal parameters are tied to them by the square-law relations
    gm² = 2·μCox·(W/L)·I ,   gds·L = λ0·I ,   gmb = η·gm.
  Ranges on every physical quantity ⇒ boxes on gm, gmb, gds ⇒ `gain_cert`.
-/

set_option linter.unusedVariables false

namespace FC

structure Dev where
  mu  : ℝ   -- μCox   (µA/V²)
  wl  : ℝ   -- W/L
  L   : ℝ   -- channel length (µm)
  i   : ℝ   -- drain current (µA)
  lam0 : ℝ  -- λ0 (µm/V), λ = λ0/L
  eta : ℝ   -- body-effect ratio gmb/gm
  gm  : ℝ
  gmb : ℝ
  gds : ℝ
  sq   : gm * gm = 2 * mu * wl * i
  gmnn : 0 ≤ gm
  clm  : gds * L = lam0 * i
  body : gmb = eta * gm

abbrev In (x lo hi : ℝ) : Prop := lo ≤ x ∧ x ≤ hi

/-! ### Generic interval lemmas (proved once, reused for every device) -/

theorem le_of_sq_le {v h : ℝ} (hv : 0 ≤ v) (hh : 0 ≤ h) (hs : v * v ≤ h * h) : v ≤ h := by
  apply Classical.byContradiction; intro hn
  have hp : 0 < v := by grind
  have a := mul_lt_mul_of_pos_left (show h < v by grind) hp
  have b := mul_le_mul_of_nonneg_right (show h ≤ v by grind) hh
  grind

theorem prod3_le {a b c a' b' c' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c') : a * b * c ≤ a' * b' * c' := by
  have x1 := mul_le_mul_of_nonneg_right h1 hb
  have x2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ a' by grind)
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have x3 := mul_le_mul_of_nonneg_right (show a * b ≤ a' * b' by grind) hc
  have x4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by grind) (by grind) : 0 ≤ a' * b')
  grind

/-- gm interval from μCox, W/L and I intervals. -/
theorem gm_box (d : Dev) {mlo mhi wlo whi ilo ihi lo hi : ℝ}
    (hm : In d.mu mlo mhi) (hw : In d.wl wlo whi) (hi_ : In d.i ilo ihi)
    (pm : 0 ≤ mlo) (pw : 0 ≤ wlo) (pi : 0 ≤ ilo) (plo : 0 ≤ lo) (phi : 0 ≤ hi)
    (clo : lo * lo ≤ 2 * mlo * wlo * ilo) (chi : 2 * mhi * whi * ihi ≤ hi * hi) :
    In d.gm lo hi := by
  unfold In at *
  have s := d.sq
  have L := prod3_le pm pw pi hm.1 hw.1 hi_.1
  have U := prod3_le (by grind : 0 ≤ d.mu) (by grind : 0 ≤ d.wl) (by grind : 0 ≤ d.i) hm.2 hw.2 hi_.2
  exact ⟨le_of_sq_le plo d.gmnn (by grind), le_of_sq_le d.gmnn phi (by grind)⟩

/-- gds interval from L and I intervals. -/
theorem gds_box (d : Dev) {lam Llo Lhi ilo ihi lo hi : ℝ} (hlam : d.lam0 = lam)
    (hL : In d.L Llo Lhi) (hi_ : In d.i ilo ihi) (pL : 0 < Llo) (plam : 0 ≤ lam)
    (plo : 0 ≤ lo) (phi : 0 ≤ hi)
    (clo : lo * Lhi ≤ lam * ilo) (chi : lam * ihi ≤ hi * Llo) :
    In d.gds lo hi := by
  unfold In at *
  have c := d.clm
  rw [hlam] at c
  have a1 := mul_le_mul_of_nonneg_left hi_.1 plam
  have a2 := mul_le_mul_of_nonneg_left hi_.2 plam
  have hLpos : 0 < d.L := by grind
  constructor
  · apply Classical.byContradiction; intro hn
    have := mul_lt_mul_of_pos_left (show d.gds < lo by grind) hLpos
    have := mul_le_mul_of_nonneg_left hL.2 plo
    grind
  · apply Classical.byContradiction; intro hn
    have := mul_lt_mul_of_pos_left (show hi < d.gds by grind) hLpos
    have := mul_le_mul_of_nonneg_left hL.1 phi
    grind

/-- gmb interval from η interval and gm interval. -/
theorem gmb_box (d : Dev) {elo ehi glo ghi lo hi : ℝ}
    (he : In d.eta elo ehi) (hg : In d.gm glo ghi) (pe : 0 ≤ elo) (pg : 0 ≤ glo)
    (clo : lo ≤ elo * glo) (chi : ehi * ghi ≤ hi) : In d.gmb lo hi := by
  unfold In at *
  have b := d.body
  have x1 := mul_le_mul_of_nonneg_right he.1 pg
  have x2 := mul_le_mul_of_nonneg_left hg.1 (show 0 ≤ d.eta by grind)
  have x3 := mul_le_mul_of_nonneg_right he.2 (show 0 ≤ d.gm by grind)
  have x4 := mul_le_mul_of_nonneg_left hg.2 (show 0 ≤ ehi by grind)
  constructor <;> grind

/-- Exact determinant regrouped (used for D > 0 and for route 2). -/
theorem D_norton (gm1 gm5 gm7 gmb5 gmb7 gds1 gds3 gds5 gds7 gds9 gL : ℝ) :
    D gm1 gm5 gm7 gmb5 gmb7 gds1 gds3 gds5 gds7 gds9 gL =
      gL * (X gm5 gmb5 gds5 + (gds1 + gds3)) * Y gm7 gmb7 gds7 gds9
      + gds5 * (gds1 + gds3) * Y gm7 gmb7 gds7 gds9
      + gds7 * gds9 * (X gm5 gmb5 gds5 + (gds1 + gds3)) := by
  unfold D X Y; grind

/-! ### Top theorem: sizes ⇒ differential gain ≥ 900 (59.1 dB)

  Process (180 nm-class): μnCox ∈ [270,330], μpCox ∈ [63,77] µA/V²,
  λ0n = 0.08, λ0p = 0.10 µm/V, η ∈ [0.15, 0.25].
  Sizing/bias ranges (±10 %):
    M1 (in)   W/L ∈ [45,55]   L ∈ [0.45,0.55]  I ∈ [90,110]
    M3 (src)                  L ∈ [0.9,1.1]    I ∈ [180,220]
    M5 (pcas) W/L ∈ [45,55]   L ∈ [0.45,0.55]  I ∈ [90,110]
    M7 (ncas) W/L ∈ [22.5,27.5] L ∈ [0.45,0.55] I ∈ [90,110]
    M9 (sink)                 L ∈ [0.9,1.1]    I ∈ [90,110]
    load gL ∈ [0, 0.1] µS
  For every combination, every small-signal solution has |vout| ≥ 900·|vin|. -/
theorem gain_from_sizes (m1 m3 m5 m7 m9 : Dev) (gL vin vF vO vX : ℝ)
    -- M1 NMOS input
    (a1 : In m1.mu 270 330) (b1 : In m1.wl 45 55) (c1 : In m1.L (45/100) (55/100))
    (d1 : In m1.i 90 110) (e1 : m1.lam0 = 8/100)
    -- M3 PMOS fold source
    (c3 : In m3.L (9/10) (11/10)) (d3 : In m3.i 180 220) (e3 : m3.lam0 = 1/10)
    -- M5 PMOS cascode
    (a5 : In m5.mu 63 77) (b5 : In m5.wl 45 55) (c5 : In m5.L (45/100) (55/100))
    (d5 : In m5.i 90 110) (e5 : m5.lam0 = 1/10) (f5 : In m5.eta (15/100) (25/100))
    -- M7 NMOS cascode
    (a7 : In m7.mu 270 330) (b7 : In m7.wl (45/2) (55/2)) (c7 : In m7.L (45/100) (55/100))
    (d7 : In m7.i 90 110) (e7 : m7.lam0 = 8/100) (f7 : In m7.eta (15/100) (25/100))
    -- M9 NMOS sink
    (c9 : In m9.L (9/10) (11/10)) (d9 : In m9.i 90 110) (e9 : m9.lam0 = 8/100)
    (hL : In gL 0 (1/10))
    -- small-signal KCL of the half circuit
    (kF : (m1.gm * vin + m1.gds * vF) + m3.gds * vF
          + ((m5.gm + m5.gmb) * vF + m5.gds * (vF - vO)) = 0)
    (kO : ((m5.gm + m5.gmb) * vF + m5.gds * (vF - vO))
          = (-(m7.gm + m7.gmb) * vX + m7.gds * (vO - vX)) + gL * vO)
    (kX : (-(m7.gm + m7.gmb) * vX + m7.gds * (vO - vX)) = m9.gds * vX)
    (hvin : 0 < vin) :
    900 * vin ≤ -vO := by
  have g1 := gm_box m1 a1 b1 d1 (by grind) (by grind) (by grind) (lo := 1478) (hi := 1999)
    (by grind) (by grind) (by grind) (by grind)
  have g5 := gm_box m5 a5 b5 d5 (by grind) (by grind) (by grind) (lo := 714) (hi := 966)
    (by grind) (by grind) (by grind) (by grind)
  have g7 := gm_box m7 a7 b7 d7 (by grind) (by grind) (by grind) (lo := 1045) (hi := 1414)
    (by grind) (by grind) (by grind) (by grind)
  have q5 := gmb_box m5 f5 g5 (by grind) (by grind) (lo := 107) (hi := 242) (by grind) (by grind)
  have q7 := gmb_box m7 f7 g7 (by grind) (by grind) (lo := 156) (hi := 354) (by grind) (by grind)
  have o1 := gds_box m1 e1 c1 d1 (by grind) (by grind) (lo := 13) (hi := 20)
    (by grind) (by grind) (by grind) (by grind)
  have o3 := gds_box m3 e3 c3 d3 (by grind) (by grind) (lo := 16) (hi := 25)
    (by grind) (by grind) (by grind) (by grind)
  have o5 := gds_box m5 e5 c5 d5 (by grind) (by grind) (lo := 16) (hi := 25)
    (by grind) (by grind) (by grind) (by grind)
  have o7 := gds_box m7 e7 c7 d7 (by grind) (by grind) (lo := 13) (hi := 20)
    (by grind) (by grind) (by grind) (by grind)
  have o9 := gds_box m9 e9 c9 d9 (by grind) (by grind) (lo := 6) (hi := 10)
    (by grind) (by grind) (by grind) (by grind)
  -- proved bound on the transfer function
  have cert := gain_cert m1.gm m5.gm m7.gm m5.gmb m7.gmb m1.gds m3.gds m5.gds m7.gds m9.gds gL
    g1 g5 g7 q5 q7 o1 o3 o5 o7 o9 hL
  -- exact gain relation from KCL
  have ex := kcl_gain m1.gm m5.gm m7.gm m5.gmb m7.gmb m1.gds m3.gds m5.gds m7.gds m9.gds gL
    vin vF vO vX kF kO kX
  -- D > 0
  have hD : 0 < D m1.gm m5.gm m7.gm m5.gmb m7.gmb m1.gds m3.gds m5.gds m7.gds m9.gds gL := by
    rw [D_norton]; unfold X Y
    have p1 : 0 ≤ gL * (m5.gm + m5.gmb + m5.gds + (m1.gds + m3.gds))
        * (m7.gm + m7.gmb + m7.gds + m9.gds) :=
      mul_nonneg (mul_nonneg (by grind) (by grind)) (by grind)
    have p2 : 0 ≤ m5.gds * (m1.gds + m3.gds) * (m7.gm + m7.gmb + m7.gds + m9.gds) :=
      mul_nonneg (mul_nonneg (by grind) (by grind)) (by grind)
    have p3 : 0 < m7.gds * m9.gds * (m5.gm + m5.gmb + m5.gds + (m1.gds + m3.gds)) :=
      mul_pos (mul_pos (by grind) (by grind)) (by grind)
    grind
  generalize D m1.gm m5.gm m7.gm m5.gmb m7.gmb m1.gds m3.gds m5.gds m7.gds m9.gds gL = Dv at *
  generalize m1.gm * X m5.gm m5.gmb m5.gds * Y m7.gm m7.gmb m7.gds m9.gds = Nv at *
  -- −vO·D = N·vin ≥ 900·D·vin  ⇒  −vO ≥ 900·vin
  have := mul_le_mul_of_nonneg_right cert (show 0 ≤ vin by grind)
  apply Classical.byContradiction; intro hn
  have := mul_lt_mul_of_pos_left (show -vO < 900 * vin by grind) hD
  grind

end FC
