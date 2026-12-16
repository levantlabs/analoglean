import AnalogLean.Net.Dev.FitDevice
import NetCheck.Dev.FitPVT
import AnalogLean.Net.Dev.FitPVTNonvac

/-!
# The coordinate-fit check's device forms are sound (spec §18.8 items 2–6)

Per MOS, over any pass arithmetic with an enclosure predicate `G` (`ArOK`) and a sound `widen`:
the coordinate forms enclose the normalised coordinates (`coordForm_ok`), `cpoly` encloses
`CPoly.eval` (`cpoly_ok`), the moving-window bias encloses the centred bias (`coordsC_ok`),
`curC` encloses any value within `epsI` of the polynomial (`curC_ok`), and `derC` encloses any
partials within their bands (`derC_ok`). The polynomial's partials in closed form:
`atPt_poly_fderiv`.
-/

namespace NetSound.FitPVT

open NetCheck Net NetCheck.Dev.FitPVT NetSound.Fit
open NetCheck.Dev.Fit (exactD fx)

variable {n r nx : ℕ}

/-! ## Real-side lists -/

theorem facs_prod (s : List ℝ) (e : List ℕ) :
    (facs s e).prod = (List.zipWith (fun e x => x ^ e) e s).prod := by
  induction s generalizing e with
  | nil => cases e <;> simp [facs]
  | cons x s ih =>
      cases e with
      | nil => simp [facs]
      | cons k e =>
          have := ih e
          simp only [facs, List.zipWith_cons_cons, List.flatten_cons, List.prod_append,
            List.prod_replicate, List.prod_cons] at this ⊢
          rw [this]

theorem facs_forall₂ {α : Type} {G : α → ℝ → Prop} {S : List α} {s : List ℝ}
    (h : List.Forall₂ G S s) (e : List ℕ) : List.Forall₂ G (facs S e) (facs s e) := by
  induction h generalizing e with
  | nil => cases e <;> simp [facs]
  | cons hab _ ih =>
      cases e with
      | nil => simp [facs]
      | cons k e =>
          simp only [facs, List.zipWith_cons_cons, List.flatten_cons] at ih ⊢
          refine List.rel_append ?_ (ih e)
          clear ih
          induction k with
          | zero => exact .nil
          | succ k ihk => simpa [List.replicate_succ] using List.Forall₂.cons hab ihk

theorem sum_filterMap {β : Type*} (L : List β) (f : β → Option ℝ) :
    (L.filterMap f).sum = (L.map fun t => (f t).getD 0).sum := by
  induction L with
  | nil => rfl
  | cons a t ih =>
      cases h : f a <;> simp [List.filterMap_cons, h, ih]

section Forms

variable {α : Type} {ar : Ar α} {σ : ℕ → ℝ} {Lb : ℕ} {G : α → ℝ → Prop}

theorem foldl_mul_ok (hok : ArOK ar σ Lb G) :
    ∀ {T : List α} {t : List ℝ}, List.Forall₂ G T t → ∀ {A : α} {y : ℝ}, G A y →
      G (T.foldl ar.mul A) (y * t.prod)
  | _, _, .nil, _, y, hA => by simpa using hA
  | _, _, .cons hb hr, _, y, hA => by
      simp only [List.foldl_cons, List.prod_cons]
      have := foldl_mul_ok hok hr (hok.mul hA hb)
      simpa [mul_assoc] using this

theorem foldl_add_ok (hok : ArOK ar σ Lb G) :
    ∀ {T : List α} {t : List ℝ}, List.Forall₂ G T t → ∀ {A : α} {y : ℝ}, G A y →
      G (T.foldl ar.add A) (y + t.sum)
  | _, _, .nil, _, y, hA => by simpa using hA
  | _, _, .cons hb hr, _, y, hA => by
      simp only [List.foldl_cons, List.sum_cons]
      have := foldl_add_ok hok hr (hok.add hA hb)
      simpa [add_assoc] using this

theorem prodF_ok (hok : ArOK ar σ Lb G) {F : List α} {f : List ℝ} (h : List.Forall₂ G F f)
    (hne : F ≠ []) : G (prodF ar F) f.prod := by
  cases h with
  | nil => exact absurd rfl hne
  | cons ha hr => simpa [prodF] using foldl_mul_ok hok hr ha

theorem sumF_ok (hok : ArOK ar σ Lb G) {F : List α} {f : List ℝ} (h : List.Forall₂ G F f) :
    G (sumF ar F) f.sum := by
  cases h with
  | nil => simpa [sumF] using hok.constQ 0
  | cons ha hr => simpa [sumF] using foldl_add_ok hok hr ha

theorem monoC_ok (hok : ArOK ar σ Lb G) {S : List α} {s : List ℝ} (h : List.Forall₂ G S s)
    (m : List ℕ × ℚ) :
    G (monoC ar S m) (((m.2 : ℚ) : ℝ) * (List.zipWith (fun e x => x ^ e) m.1 s).prod) := by
  have hf := facs_forall₂ h m.1
  rw [← facs_prod]
  unfold monoC
  split
  · rename_i hF
    have hl := hf.length_eq
    rw [hF] at hl
    have h0 : facs s m.1 = [] := List.eq_nil_of_length_eq_zero hl.symm
    rw [h0]
    simpa using hok.constQ m.2
  · rename_i hF
    exact G_congr (sc_ok hok (prodF_ok hok hf hF) m.2) (by ring)

theorem cpoly_ok (hok : ArOK ar σ Lb G) {S : List α} {s : List ℝ} (h : List.Forall₂ G S s)
    (q : CPoly) : G (cpoly ar S q) (CPoly.eval q s) := by
  unfold cpoly CPoly.eval
  apply sumF_ok hok
  induction q with
  | nil => exact .nil
  | cons m q ih => exact .cons (monoC_ok hok h m) ih

/-- The coordinate form encloses the normalised coordinate. -/
theorem coordForm_ok (hok : ArOK ar σ Lb G) {N : Netlist n r nx} {p : Params nx}
    {v : Fin n → ℝ} {I : Inputs α} (hI : InputsOK ar G I N p v) (c : Coord nx × ℚ × ℚ)
    (hc : 0 < c.2.2) (hm : exactD c.2.1 = true) : G (coordForm ar I c) (normCoord p c) := by
  have hv : G (match c.1 with
      | .temp => I.P.getD tIdx ar.zero
      | .ext k => I.P.getD (7 + k.val) ar.zero) (coordVal p c.1) := by
    rcases c with ⟨_ | k, mid, half⟩
    · simpa [coordVal, tIdx, pvec_T] using hI.P 6
    · simpa [coordVal, pvec_ext] using hI.P (7 + k.val)
  have hnum : (0 : ℤ) < c.2.2.num := Rat.num_pos.mpr hc
  refine G_congr (hok.scale (c.2.2.den : ℤ) hnum (hok.addConst (-fx c.2.1) hv)) ?_
  rw [ofFx_neg, fx_cast hm, normCoord]
  have hh : ((c.2.2 : ℚ) : ℝ) = (c.2.2.num : ℝ) / (c.2.2.den : ℝ) := by
    rw [Rat.cast_def]
  have hn : (c.2.2.num : ℝ) ≠ 0 := by exact_mod_cast hnum.ne'
  have hd : (c.2.2.den : ℝ) ≠ 0 := by exact_mod_cast c.2.2.den_pos.ne'
  rw [hh]
  push_cast
  field_simp
  ring

theorem coords_forall₂ (hok : ArOK ar σ Lb G) {N : Netlist n r nx} {p : Params nx}
    {v : Fin n → ℝ} {I : Inputs α} (hI : InputsOK ar G I N p v) :
    ∀ cs : List (Coord nx × ℚ × ℚ), (∀ c ∈ cs, 0 < c.2.2 ∧ exactD c.2.1 = true) →
      List.Forall₂ G (cs.map (coordForm ar I)) (cs.map (normCoord p))
  | [], _ => .nil
  | c :: cs, hw => .cons (coordForm_ok hok hI c (hw c (by simp)).1 (hw c (by simp)).2)
      (coords_forall₂ hok hI cs fun c' h => hw c' (by simp [h]))

/-- The coordinate forms of an admissible fit enclose its normalised coordinates. -/
theorem sOf_ok (hok : ArOK ar σ Lb G) {N : Netlist n r nx} {p : Params nx}
    {v : Fin n → ℝ} {I : Inputs α} (hI : InputsOK ar G I N p v) (w : FitDataC nx)
    (hw : ∀ c ∈ w.coords, 0 < c.2.2 ∧ exactD c.2.1 = true) :
    List.Forall₂ G (sOf ar I w) (w.coords.map (normCoord p)) :=
  coords_forall₂ hok hI w.coords hw

/-- The moving-window bias encloses the bias centred at the fit's centre at `p`. -/
theorem coordsC_ok (hok : ArOK ar σ Lb G) {N : Netlist n r nx} {p : Params nx}
    {v : Fin n → ℝ} {I : Inputs α} (hI : InputsOK ar G I N p v) (M : Mos n r)
    (w : FitDataC nx) (hw : ∀ c ∈ w.coords, 0 < c.2.2 ∧ exactD c.2.1 = true) :
    let u := fitBias M.pol (volt N p v M.d) (volt N p v M.g) (volt N p v M.s) (volt N p v M.b)
    let s := w.coords.map (normCoord p)
    G (coordsC ar N I M w).1 (u.1 - CPoly.eval w.g0 s) ∧
      G (coordsC ar N I M w).2.1 (u.2.1 - CPoly.eval w.d0 s) ∧
      G (coordsC ar N I M w).2.2 (u.2.2 - CPoly.eval w.b0 s) := by
  intro u s
  have hs := sOf_ok hok hI w hw
  obtain ⟨b1, b2, b3⟩ := biasForms_ok hok M.pol (nodeForm_ok hok hI M.d) (nodeForm_ok hok hI M.g)
    (nodeForm_ok hok hI M.s) (nodeForm_ok hok hI M.b)
  refine ⟨G_congr (hok.sub b1 (cpoly_ok hok hs w.g0)) ?_,
    G_congr (hok.sub b2 (cpoly_ok hok hs w.d0)) ?_,
    G_congr (hok.sub (hok.neg b3) (cpoly_ok hok hs w.b0)) ?_⟩
  · simp only [u, fitBias, orientedBias, Env.Bias.vgs]; ring
  · simp only [u, fitBias, orientedBias, Env.Bias.vds]; ring
  · simp only [u, fitBias, orientedBias, Env.Bias.vsb]; ring

theorem replicate_forall₂ {A : α} {x : ℝ} (h : G A x) (k : ℕ) :
    List.Forall₂ G (List.replicate k A) (List.replicate k x) := by
  induction k with
  | zero => exact .nil
  | succ k ih => simpa [List.replicate_succ] using List.Forall₂.cons h ih

/-- The real monomial `a^i · b^j · c^k`. -/
def mon (a b c : ℝ) (e : ℕ × ℕ × ℕ) : ℝ := a ^ e.1 * b ^ e.2.1 * c ^ e.2.2

theorem bfacs_prod (a b c : ℝ) (e : ℕ × ℕ × ℕ) : (bfacs (a, b, c) e).prod = mon a b c e := by
  simp [bfacs, mon, List.prod_append, List.prod_replicate]
  ring

theorem termF_ok (hok : ArOK ar σ Lb G) {U : α × α × α} {a b c : ℝ}
    (ha : G U.1 a) (hb : G U.2.1 b) (hc : G U.2.2 c) {A : α} {y : ℝ} (hA : G A y)
    (e : ℕ × ℕ × ℕ) : G (termF ar U A e) (y * mon a b c e) := by
  have hf : List.Forall₂ G (bfacs U e) (bfacs (a, b, c) e) :=
    List.rel_append (List.rel_append (replicate_forall₂ ha _) (replicate_forall₂ hb _))
      (replicate_forall₂ hc _)
  rw [← bfacs_prod]
  unfold termF
  split
  · rename_i hF
    have hl := hf.length_eq
    rw [hF] at hl
    have h0 : bfacs (a, b, c) e = [] := List.eq_nil_of_length_eq_zero hl.symm
    rw [h0]
    simpa using hA
  · rename_i hF
    exact hok.mul hA (prodF_ok hok hf hF)

/-- The fitted polynomial at `p` in the centred coordinates. -/
theorem atPt_poly_eq (w : FitDataC nx) (p : Params nx) (u : ℝ × ℝ × ℝ) :
    (w.atPt p).poly u = (w.terms.map fun t =>
      CPoly.eval t.2 (w.coords.map (normCoord p)) *
        mon (u.1 - (w.atPt p).g0) (u.2.1 - (w.atPt p).d0) (u.2.2 - (w.atPt p).b0) t.1).sum := by
  simp only [FitDataC.atPt, mon]
  congr 1
  apply List.map_congr_left
  intro t _
  ring

/-- The current form encloses any value within `epsI` of the polynomial at the centred bias. -/
theorem curC_ok (hok : ArOK ar σ Lb G) {wid : α → ℤ → α} (hwid : WidenOK G wid)
    {w : FitDataC nx} (he : exactD w.epsI = true) {S : List α} {s : List ℝ}
    (hs : List.Forall₂ G S s) {U : α × α × α} {a b c I : ℝ}
    (ha : G U.1 a) (hb : G U.2.1 b) (hc : G U.2.2 c)
    (hI : |I - (w.terms.map fun t => CPoly.eval t.2 s * mon a b c t.1).sum| ≤ w.epsI) :
    G (curC ar wid S U w) I := by
  have hsum : G (sumF ar (w.terms.map fun t => termF ar U (cpoly ar S t.2) t.1))
      (w.terms.map fun t => CPoly.eval t.2 s * mon a b c t.1).sum := by
    apply sumF_ok hok
    induction w.terms with
    | nil => exact .nil
    | cons t ts ih => exact .cons (termF_ok hok ha hb hc (cpoly_ok hok hs t.2) t.1) ih
  refine hwid hsum ?_
  rw [fx_cast he]
  exact hI

/-- The exponent in bias coordinate `j`. -/
def sel (j : ℕ) (e : ℕ × ℕ × ℕ) : ℕ := match j with | 0 => e.1 | 1 => e.2.1 | _ => e.2.2

/-- The exponent lowered by one in bias coordinate `j`. -/
def low (j : ℕ) (e : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := match j with
  | 0 => (e.1 - 1, e.2.1, e.2.2)
  | 1 => (e.1, e.2.1 - 1, e.2.2)
  | _ => (e.1, e.2.1, e.2.2 - 1)

/-- The real partial of one term in bias coordinate `j`. -/
noncomputable def dReal (s : List ℝ) (a b c : ℝ) (j : ℕ) (t : (ℕ × ℕ × ℕ) × CPoly) : ℝ :=
  (sel j t.1 : ℝ) * CPoly.eval t.2 s * mon a b c (low j t.1)

theorem dTerm_eq (S : List α) (U : α × α × α) (j : ℕ) (t : (ℕ × ℕ × ℕ) × CPoly) :
    dTerm ar S U j t = if sel j t.1 = 0 then none else
      some (termF ar U (ar.scale (cpoly ar S t.2) (sel j t.1 : ℤ) 1) (low j t.1)) := by
  rcases j with _ | _ | j <;> rfl

theorem dSum_ok (hok : ArOK ar σ Lb G) {S : List α} {s : List ℝ} (hs : List.Forall₂ G S s)
    {U : α × α × α} {a b c : ℝ} (ha : G U.1 a) (hb : G U.2.1 b) (hc : G U.2.2 c)
    (w : FitDataC nx) (j : ℕ) :
    G (dSum ar S U w j) (w.terms.map (dReal s a b c j)).sum := by
  unfold dSum
  have key : ∀ ts : List ((ℕ × ℕ × ℕ) × CPoly),
      List.Forall₂ G (ts.filterMap (dTerm ar S U j))
        (ts.filterMap fun t => if sel j t.1 = 0 then none else some (dReal s a b c j t)) := by
    intro ts
    induction ts with
    | nil => exact .nil
    | cons t ts ih =>
        by_cases h0 : sel j t.1 = 0
        · simp only [List.filterMap_cons, dTerm_eq, h0, if_true]
          exact ih
        · simp only [List.filterMap_cons, dTerm_eq, h0, if_false]
          refine .cons ?_ ih
          refine G_congr (termF_ok hok ha hb hc
            (hok.scale (sel j t.1 : ℤ) (by norm_num) (cpoly_ok hok hs t.2)) (low j t.1)) ?_
          simp only [dReal]; push_cast; ring
  refine G_congr (sumF_ok hok (key w.terms)) ?_
  rw [sum_filterMap]
  congr 1
  apply List.map_congr_left
  intro t _
  by_cases h0 : sel j t.1 = 0
  · simp [h0, dReal]
  · simp [h0]

/-- The derivative forms enclose any partials within their bands of the polynomial's
(`gsb` is minus the `vbs` partial). -/
theorem derC_ok (hok : ArOK ar σ Lb G) {wid : α → ℤ → α} (hwid : WidenOK G wid)
    {w : FitDataC nx} (he : exactD w.epsGm = true ∧ exactD w.epsGds = true ∧
      exactD w.epsGmb = true) {S : List α} {s : List ℝ} (hs : List.Forall₂ G S s)
    {U : α × α × α} {a b c gm gds gb : ℝ}
    (ha : G U.1 a) (hb : G U.2.1 b) (hc : G U.2.2 c)
    (hgm : |gm - (w.terms.map (dReal s a b c 0)).sum| ≤ w.epsGm)
    (hgds : |gds - (w.terms.map (dReal s a b c 1)).sum| ≤ w.epsGds)
    (hgb : |gb - (w.terms.map (dReal s a b c 2)).sum| ≤ w.epsGmb) :
    G (derC ar wid S U w).1 gm ∧ G (derC ar wid S U w).2.1 gds ∧
      G (derC ar wid S U w).2.2 (-gb) := by
  refine ⟨hwid (dSum_ok hok hs ha hb hc w 0) ?_, hwid (dSum_ok hok hs ha hb hc w 1) ?_,
    hwid (hok.neg (dSum_ok hok hs ha hb hc w 2)) ?_⟩
  · rw [fx_cast he.1]; exact hgm
  · rw [fx_cast he.2.1]; exact hgds
  · rw [fx_cast he.2.2, show -gb - -(w.terms.map (dReal s a b c 2)).sum =
      -(gb - (w.terms.map (dReal s a b c 2)).sum) by ring, abs_neg]
    exact hgb

end Forms

/-! ## The polynomial's partials -/

theorem hasDerivAt_list_sum {β : Type*} (L : List β) (f : β → ℝ → ℝ) (f' : β → ℝ) (x : ℝ)
    (h : ∀ t ∈ L, HasDerivAt (f t) (f' t) x) :
    HasDerivAt (fun y => (L.map fun t => f t y).sum) (L.map f').sum x := by
  induction L with
  | nil => simpa using hasDerivAt_const x (0 : ℝ)
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem mon_line_hasDerivAt (a b c : ℝ) (e : ℕ × ℕ × ℕ) (d : ℝ × ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => mon (a + t * d.1) (b + t * d.2.1) (c + t * d.2.2) e)
      ((e.1 : ℝ) * a ^ (e.1 - 1) * d.1 * b ^ e.2.1 * c ^ e.2.2 +
        a ^ e.1 * ((e.2.1 : ℝ) * b ^ (e.2.1 - 1) * d.2.1) * c ^ e.2.2 +
        a ^ e.1 * b ^ e.2.1 * ((e.2.2 : ℝ) * c ^ (e.2.2 - 1) * d.2.2)) 0 := by
  have l : ∀ (x y : ℝ), HasDerivAt (fun t : ℝ => x + t * y) y 0 := fun x y => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
  have p1 := (l a d.1).pow e.1
  have p2 := (l b d.2.1).pow e.2.1
  have p3 := (l c d.2.2).pow e.2.2
  have := (p1.mul p2).mul p3
  convert this using 1
  · funext t; simp only [mon, Pi.mul_apply, Pi.pow_apply]
  · simp only [Pi.mul_apply, Pi.pow_apply, zero_mul, add_zero]; ring

/-- The polynomial at `p` along a line through the centred bias. -/
theorem atPt_poly_line (w : FitDataC nx) (p : Params nx) (u d : ℝ × ℝ × ℝ) (t : ℝ) :
    (w.atPt p).poly (u + t • d) = (w.terms.map fun x =>
      CPoly.eval x.2 (w.coords.map (normCoord p)) *
        mon (u.1 - (w.atPt p).g0 + t * d.1) (u.2.1 - (w.atPt p).d0 + t * d.2.1)
          (u.2.2 - (w.atPt p).b0 + t * d.2.2) x.1).sum := by
  rw [atPt_poly_eq]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  congr 2 <;> ring

/-- `fderiv` of the polynomial at `p` in the three unit directions. -/
theorem atPt_poly_fderiv (w : FitDataC nx) (p : Params nx) (u : ℝ × ℝ × ℝ) :
    let s := w.coords.map (normCoord p)
    let a := u.1 - (w.atPt p).g0
    let b := u.2.1 - (w.atPt p).d0
    let c := u.2.2 - (w.atPt p).b0
    fderiv ℝ (w.atPt p).poly u (1, 0, 0) = (w.terms.map (dReal s a b c 0)).sum ∧
      fderiv ℝ (w.atPt p).poly u (0, 1, 0) = (w.terms.map (dReal s a b c 1)).sum ∧
      fderiv ℝ (w.atPt p).poly u (0, 0, 1) = (w.terms.map (dReal s a b c 2)).sum := by
  intro s a b c
  have hdir : ∀ (d : ℝ × ℝ × ℝ) (j : ℕ),
      (∀ x : (ℕ × ℕ × ℕ) × CPoly, CPoly.eval x.2 s *
        ((x.1.1 : ℝ) * a ^ (x.1.1 - 1) * d.1 * b ^ x.1.2.1 * c ^ x.1.2.2 +
          a ^ x.1.1 * ((x.1.2.1 : ℝ) * b ^ (x.1.2.1 - 1) * d.2.1) * c ^ x.1.2.2 +
          a ^ x.1.1 * b ^ x.1.2.1 * ((x.1.2.2 : ℝ) * c ^ (x.1.2.2 - 1) * d.2.2)) =
        dReal s a b c j x) →
      fderiv ℝ (w.atPt p).poly u d = (w.terms.map (dReal s a b c j)).sum := by
    intro d j hx
    have hl : HasDerivAt (fun t : ℝ => u + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add u
    have h1 : HasDerivAt (fun t : ℝ => (w.atPt p).poly (u + t • d))
        (fderiv ℝ (w.atPt p).poly u d) 0 :=
      ((Net.atPt_poly_differentiable w p) u).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
        (by simp)
    have h2 : HasDerivAt (fun t : ℝ => (w.atPt p).poly (u + t • d))
        (w.terms.map (dReal s a b c j)).sum 0 := by
      have := hasDerivAt_list_sum w.terms
        (fun x t => CPoly.eval x.2 s * mon (a + t * d.1) (b + t * d.2.1) (c + t * d.2.2) x.1)
        (dReal s a b c j) 0 (fun x _ => by
          rw [← hx x]
          exact (mon_line_hasDerivAt a b c x.1 d).const_mul _)
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      exact atPt_poly_line w p u d t
    exact h1.unique h2
  refine ⟨hdir _ 0 fun x => ?_, hdir _ 1 fun x => ?_, hdir _ 2 fun x => ?_⟩ <;>
    simp only [dReal, sel, low, mon] <;> ring

end NetSound.FitPVT
