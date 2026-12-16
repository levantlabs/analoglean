import AnalogLean.Net.Dev.GainXLemmas
import AnalogLean.Net.Dev.LeafX
import NetCheck.Dev.GainX
import AnalogLean.Net.Dev.GainSound

/-!
# Gain with offsets over a device contract: the source derivative, the broken netlist, the leaf

The gain semantics with offsets (`GainSemX`) at the points the X checker reasons about:

* `transferGainX_of_bounds`: the linear-algebra core of a gain leaf, for any residual
  derivative `J` and source derivative `b` (no tagged Jacobian in the statement);
* the source derivative of the X residual in an external parameter that no offset expression
  reads and no device record reads (`residualX_ext_hasDerivAt`, closed form `extDerX`): each
  device keeps its own point, only the terminal voltages move;
* the broken netlist's element–offset pairs (`offElems_breakAt`) and points (`ptE_breakAt`);
* `GainLeafSemX`, what a passing gain leaf with offsets means, and the cover theorem
  `dc_gain_of_checkX`.

The gain check with offsets (spec §16.9) accepts no ranged resistor and no diode (`resx = []`,
`diodes = []`), so the X residual is its element sum.
-/

namespace NetSound

open NetCheck Net Filter Topology Matrix NetCheck.Dev

variable {n r nx : ℕ} {Md : DevModel} {Cd : DevCheck}

/-! ## The linear-algebra core -/

/-- The matrix of a linear map on `Fin n → ℝ` (column `k` is the image of `e_k`). -/
noncomputable def matOf (J : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k => J (Pi.single k 1) i

/-- **A gain from its enclosure.** If `J` is the derivative of the X residual at `x` and `b`
its derivative in external parameter `k`, and a preconditioner `C` makes `I − C·J` small and the
gain system's residual at `xt` small (the §9.4–§9.5 bounds), the transfer gain exists and is
within `w o` of `xt o`. -/
theorem transferGainX_of_bounds (Md : DevModel) (Dd : DiodeModel) {r' nx' : ℕ}
    (N : Netlist n r' nx') (p : Params nx') (k : Fin nx') (x : Fin n → ℝ)
    (J : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (b : Fin n → ℝ)
    (hJ : HasFDerivAt (residualX Md Dd N p) J x)
    (hb : HasDerivAt (fun u => residualX Md Dd N (p.setExt k u) x) b (p.ext k))
    (C Bm : Matrix (Fin n) (Fin n) ℝ) (xt w R : Fin n → ℝ) (q : ℝ) (hw : ∀ i, 0 < w i)
    (hq : q < 1) (hBq : ∀ i, (Bm *ᵥ w) i ≤ q * w i) (hself : ∀ i, R i + (Bm *ᵥ w) i ≤ w i)
    (hB : ∀ i k', |(1 - C * matOf J) i k'| ≤ Bm i k')
    (hR : ∀ i, |(C *ᵥ (matOf J *ᵥ xt + b)) i| ≤ R i)
    (o : Fin n) : ∃ a, TransferGainX Md Dd N p x k o a ∧ |a - xt o| ≤ w o := by
  set M := matOf J
  obtain ⟨hU, hbd⟩ := linsolve_enclosure M C Bm (-b) xt w R q hw hq hB
    (by simpa [sub_neg_eq_add] using hR) hBq hself
  have hJM : ∀ z, J z = M *ᵥ z := fun z => clm_apply_eq_mulVec J z
  refine ⟨(M⁻¹ *ᵥ -b) o, ⟨J, b, M⁻¹ *ᵥ -b, hJ, hb, ⟨fun z z' hz => ?_, fun z => ?_⟩, ?_, rfl⟩,
    hbd o⟩
  · rw [hJM, hJM] at hz
    exact Matrix.mulVec_injective_iff_isUnit.mpr hU hz
  · obtain ⟨z', hz'⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hU z
    exact ⟨z', by rw [hJM, hz']⟩
  · rw [hJM, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hU), Matrix.one_mulVec]

/-! ## Offsets that do not read the source -/

section Free

theorem getD_usesExt {l : List (PExpr nx)} {k : ℕ} (h : l.any (PExpr.usesExt k) = false)
    (j : ℕ) : (l.getD j (.const 0)).usesExt k = false := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : l[j]? with
  | none => rfl
  | some e =>
    have he : e ∈ l := List.mem_of_getElem? hj
    rw [List.any_eq_false] at h
    simpa using h e he

theorem offElemsFrom_usesExt {vo bo : List (PExpr nx)} {k : ℕ}
    (hv : vo.any (PExpr.usesExt k) = false) (hb : bo.any (PExpr.usesExt k) = false) :
    ∀ (i : ℕ) (es : List (Elem n r nx)), ∀ eo ∈ offElemsFrom vo bo i es,
      eo.2.1.usesExt k = false ∧ eo.2.2.usesExt k = false
  | _, [], eo, h => by simp [offElemsFrom] at h
  | i, e :: es, eo, h => by
    simp only [offElemsFrom, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨getD_usesExt hv i, getD_usesExt hb i⟩
    · exact offElemsFrom_usesExt hv hb (i + 1) es eo h

theorem offElems_usesExt {N : Netlist n r nx} {k : ℕ} (h : N.offUses k = false) :
    ∀ eo ∈ offElems N, eo.2.1.usesExt k = false ∧ eo.2.2.usesExt k = false := by
  simp only [Netlist.offUses, Bool.or_eq_false_iff] at h
  exact offElemsFrom_usesExt h.1 h.2 0 N.elems

theorem setExt_vtAdd (p : Params nx) (k : Fin nx) (u : ℝ) (pol : Pol) (δ : ℝ) :
    (p.setExt k u).vtAdd pol δ = (p.vtAdd pol δ).setExt k u := by
  cases pol <;> rfl

theorem setExt_muScale (p : Params nx) (k : Fin nx) (u : ℝ) (pol : Pol) (δ : ℝ) :
    (p.setExt k u).muScale pol δ = (p.muScale pol δ).setExt k u := by
  cases pol <;> rfl

theorem ptE_ext (p : Params nx) (eo : Elem n r nx × Off nx) : (ptE p eo).ext = p.ext := by
  rcases eo with ⟨⟨name, model, pol, d, g, s, b, wl, l⟩ | _ | _ | _, o⟩
  · cases pol <;> rfl
  all_goals rfl

/-- With offsets free of `k`, moving `p.ext k` moves an element's point only in `ext k`. -/
theorem ptE_setExt {k : Fin nx} (p : Params nx) (u : ℝ) (eo : Elem n r nx × Off nx)
    (h : eo.2.1.usesExt k.val = false ∧ eo.2.2.usesExt k.val = false) :
    ptE (p.setExt k u) eo = (ptE p eo).setExt k u := by
  rcases eo with ⟨⟨name, model, pol, d, g, s, b, wl, l⟩ | _ | _ | _, o⟩
  · simp only [ptE, eval_setExt_of_usesExt p u _ h.1, eval_setExt_of_usesExt p u _ h.2,
      setExt_vtAdd, setExt_muScale]
  all_goals rfl

end Free

/-! ## The source derivative with offsets -/

section Ext

variable (Kt : Contract Md Cd)

/-- The source derivative of the tagged X residual at `x` in external parameter `k`: every
MOS's column at its own point for the terminal weights of `k`, then the linear elements. -/
noncomputable def extDerX (N : Netlist n r nx) (p : Params nx) (regs : List Region)
    (x : Fin n → ℝ) (k : Fin nx) (i : Fin n) : ℝ :=
  (((mosPairs (offElems N)).zip regs).map (fun yt =>
      mosColM Kt N (ptM p yt.1) (volt N p x) yt.1.1 yt.2 (extW N k) i.val)).sum +
    (N.elems.map (linCol N k i.val)).sum

theorem residualTagX_ext_hasDerivAt (N : Netlist n r nx) (p : Params nx) (regs : List Region)
    (x : Fin n → ℝ) (k : Fin nx) (hk : ExtFree Md N k.val) (ho : N.offUses k.val = false) :
    HasDerivAt (fun u : ℝ => residualTagX Kt N (p.setExt k u) regs x)
      (extDerX Kt N p regs x k) (p.ext k) := by
  rw [hasDerivAt_pi]
  intro i
  have hfree := offElems_usesExt ho
  have hterm : ∀ y ∈ (offElems N).zip (expandTags ((offElems N).map Prod.fst) regs),
      HasDerivAt (fun u : ℝ => elemOutTagM Kt N (ptE (p.setExt k u) y.1)
          (volt N (p.setExt k u) x) i y.2 y.1.1)
        ((match mosOf y.1.1 with
          | some M => mosColM Kt N (ptE p y.1) (volt N p x) M y.2 (extW N k) i.val
          | none => 0) + linCol N k i.val y.1.1) (p.ext k) := by
    intro y hy
    have h := elemOutTagM_ext_hasDerivAt Kt N (ptE p y.1) k hk x y.1.1 y.2 i
    have hpt : ∀ u, ptE (p.setExt k u) y.1 = (ptE p y.1).setExt k u := fun u =>
      ptE_setExt p u y.1 (hfree y.1 (List.of_mem_zip hy).1)
    have hv : ∀ u, volt N (p.setExt k u) x = volt N ((ptE p y.1).setExt k u) x := fun u => by
      rw [← hpt u, volt_ptE]
    have he : (ptE p y.1).ext k = p.ext k := by rw [ptE_ext]
    simp only [hpt, hv]
    rw [← he]
    rw [volt_ptE] at h
    exact h
  have hsum : ∀ l : List ((Elem n r nx × Off nx) × Region),
      (∀ y ∈ l, y ∈ (offElems N).zip (expandTags ((offElems N).map Prod.fst) regs)) →
      HasDerivAt (fun u : ℝ => (l.map (fun y => elemOutTagM Kt N (ptE (p.setExt k u) y.1)
          (volt N (p.setExt k u) x) i y.2 y.1.1)).sum)
        ((l.map (fun y => (match mosOf y.1.1 with
          | some M => mosColM Kt N (ptE p y.1) (volt N p x) M y.2 (extW N k) i.val
          | none => 0) + linCol N k i.val y.1.1)).sum) (p.ext k) := by
    intro l hl
    induction l with
    | nil => simpa using hasDerivAt_const (p.ext k) (0 : ℝ)
    | cons y l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hterm y (hl y (by simp))).add (ih fun z hz => hl z (by simp [hz]))
  have h := hsum _ (fun y hy => hy)
  have hval : ((((offElems N).zip (expandTags ((offElems N).map Prod.fst) regs)).map
      (fun y => (match mosOf y.1.1 with
        | some M => mosColM Kt N (ptE p y.1) (volt N p x) M y.2 (extW N k) i.val
        | none => 0) + linCol N k i.val y.1.1)).sum) = extDerX Kt N p regs x k i := by
    rw [List.sum_map_add, extDerX]
    congr 1
    · exact sum_zip_expandTagsP
        (fun y t => match mosOf y.1 with
          | some M => mosColM Kt N (ptE p y) (volt N p x) M t (extW N k) i.val | none => 0)
        (fun y t => mosColM Kt N (ptM p y) (volt N p x) y.1 t (extW N k) i.val)
        (fun eo t => by
          cases hm : mosOf eo.1 with
          | none => rfl
          | some M => simp only [ptE_mos p hm])
        (fun y => mosColM_cutoff Kt N _ _ _ _ _) (offElems N) regs
    · rw [sum_zip_expandTagsP_fst (fun e => linCol N k i.val e), offElems_fst]
  rw [← hval]
  exact h

theorem brList_nil (Dd : DiodeModel) {N : Netlist n r nx} (hrx : N.resx = [])
    (hdi : N.diodes = []) : brList Dd N = [] := by
  simp [brList, hrx, hdi]

/-- Without branches the X residual is its element sum over the element–offset pairs. -/
theorem residualX_eq_pairs_nil (Dd : DiodeModel) {N : Netlist n r nx} (hrx : N.resx = [])
    (hdi : N.diodes = []) (p : Params nx) (v : Fin n → ℝ) :
    residualX Md Dd N p v = fun i =>
      ((offElems N).map (fun eo => elemOutM Md N (ptE p eo) (volt N p v) i eo.1)).sum := by
  funext i
  rw [residualX_eq_pairs, brList_nil Dd hrx hdi]
  simp

theorem list_out_ext_eventuallyEqX (N : Netlist n r nx) (p : Params nx) (k : Fin nx)
    (hk : ExtFree Md N k.val) (x : Fin n → ℝ) :
    ∀ (l : List (Elem n r nx × Off nx)) (tags : List Region), tags.length = l.length →
      (∀ y ∈ l, y.2.1.usesExt k.val = false ∧ y.2.2.usesExt k.val = false) →
      (∀ y ∈ l.zip tags, elemGuardM Kt N (ptE p y.1) (volt N p x) y.2 y.1.1) →
      (fun u => fun i => (l.map (fun eo => elemOutM Md N (ptE (p.setExt k u) eo)
          (volt N (p.setExt k u) x) i eo.1)).sum) =ᶠ[𝓝 (p.ext k)] fun u => fun i =>
        ((l.zip tags).map (fun y => elemOutTagM Kt N (ptE (p.setExt k u) y.1)
          (volt N (p.setExt k u) x) i y.2 y.1.1)).sum
  | [], _, _, _, _ => Eventually.of_forall fun _ => by funext i; simp
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | eo :: l, t :: ts, hlen, hfree, hg => by
    have hg1 := hg (eo, t) (by simp)
    rw [← volt_ptE N p eo] at hg1
    have h1 := elem_out_ext_eventuallyEqM Kt N (ptE p eo) k hk x t eo.1 hg1
    have hpt : ∀ u, ptE (p.setExt k u) eo = (ptE p eo).setExt k u := fun u =>
      ptE_setExt p u eo (hfree eo (by simp))
    have hv : ∀ u, volt N (p.setExt k u) x = volt N ((ptE p eo).setExt k u) x := fun u => by
      rw [← hpt u, volt_ptE]
    have he : (ptE p eo).ext k = p.ext k := by rw [ptE_ext]
    rw [he] at h1
    have h2 := list_out_ext_eventuallyEqX N p k hk x l ts (by simpa using hlen)
      (fun y hy => hfree y (by simp [hy])) (fun y hy => hg y (by simp [hy]))
    filter_upwards [h1, h2] with u hu1 hu2
    funext i
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [congrFun hu2 i, hpt u, hv u]
    rw [congrFun hu1 i]

/-- **The source derivative of the X residual** in an external parameter that no device record
and no offset expression reads, where the strict guards hold (no branches). -/
theorem residualX_ext_hasDerivAt (Dd : DiodeModel) {N : Netlist n r nx} (hrx : N.resx = [])
    (hdi : N.diodes = []) (p : Params nx) (regs : List Region) (k : Fin nx)
    (hk : ExtFree Md N k.val) (ho : N.offUses k.val = false) (x : Fin n → ℝ)
    (hg : GuardsX Kt N p regs x) :
    HasDerivAt (fun u => residualX Md Dd N (p.setExt k u) x) (extDerX Kt N p regs x k)
      (p.ext k) := by
  have h := residualTagX_ext_hasDerivAt Kt N p regs x k hk ho
  refine h.congr_of_eventuallyEq ?_
  have hev := list_out_ext_eventuallyEqX Kt N p k hk x (offElems N)
    (expandTags ((offElems N).map Prod.fst) regs) (by rw [length_expandTags, List.length_map])
    (offElems_usesExt ho) hg
  filter_upwards [hev] with u hu
  rw [residualX_eq_pairs_nil Dd hrx hdi]
  exact hu

end Ext

/-! ## The tube pass with the partials, each device on its own inputs -/

section Parts

variable (Kt : Contract Md Cd)

/-- The lifted partials of every conducting MOS of a pair list (device `j` first), each on its
own inputs `inX`, enclose the contract's region partials at its own point `ptM`. -/
def PartsAllDX (σ' : ℕ → ℝ) (Lt : ℕ) (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ)
    (I : Inputs NetCheck.Form) (L0 : ℕ) :
    ℕ → List (Mos n r × Off nx) → List Region → Prop
  | j, y :: ys, t :: ts =>
      (t ≠ .cutoff → PartsEncl σ' Lt
        (liftPartsD Cd N (inX (tubeAr L0 Lt) I y) L0 Lt j y.1
          (Cd.dv (tubeAr L0 Lt) (devIn Cd (tubeAr L0 Lt) N (inX (tubeAr L0 Lt) I y) y.1)) t)
        (Kt.gm (devP Md N (ptM p y) y.1.pol y.1.wl y.1.l) (ptM p y).T (mosBias y.1 (volt N p v)) t)
        (Kt.gds (devP Md N (ptM p y) y.1.pol y.1.wl y.1.l) (ptM p y).T
          (mosBias y.1 (volt N p v)) t)
        (Kt.gsb (devP Md N (ptM p y) y.1.pol y.1.wl y.1.l) (ptM p y).T
          (mosBias y.1 (volt N p v)) t)) ∧
      PartsAllDX σ' Lt N p v I L0 (j + 1) ys ts
  | _, _, _ => True

theorem mosJsX_ok_parts {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ}
    {I : Inputs NetCheck.Form} {σ : ℕ → ℝ} {L0 Lt : ℕ} (hσ : Val σ)
    (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N p v) (hLt : L0 ≤ Lt) (hPl : 4 < I.P.length) :
    ∀ (ys : List (Mos n r × Off nx)), (∀ y ∈ ys, mosOk y.1 = true) →
      ∀ (ts : List Region) (j : ℕ), ys.map Prod.snd = (N.mosOffs.zip N.mosBetas).drop j →
      ∃ τ : ℕ → ℝ, (∀ s, |τ s| ≤ 1) ∧ ∀ σ' : ℕ → ℝ, (∀ s < L0, σ' s = σ s) →
        (∀ s, L0 + 3 * j ≤ s → σ' s = τ s) →
        JOK Lt σ' (Dev.mosJsX Cd (tubeAr L0 Lt) N I L0 j (ys.map Prod.fst)
            (ys.map fun y => Cd.dv (tubeAr L0 Lt)
              (devIn Cd (tubeAr L0 Lt) N (inX (tubeAr L0 Lt) I y) y.1)) ts)
          (fun (i k : Fin n) => ((ys.zip ts).map (fun yt =>
            mosJacM Kt N (ptM p yt.1) (volt N p v) yt.1.1 yt.2 i.val k.val)).sum) ∧
        PartsAllDX Kt σ' Lt N p v I L0 j ys ts
  | [], _, ts, j, _ => ⟨fun _ => 0, by simp, fun σ' _ _ =>
      ⟨JOK.nil.congr (funext fun i => funext fun k => by simp), by simp [PartsAllDX]⟩⟩
  | y :: ys, hms, [], j, _ => ⟨fun _ => 0, by simp, fun σ' _ _ =>
      ⟨JOK.nil.congr (funext fun i => funext fun k => by simp), by simp [PartsAllDX]⟩⟩
  | y :: ys, hms, t :: ts, j, hd => by
    obtain ⟨hoff, hd'⟩ := offIn_eq (tubeAr L0 Lt) N I hd
    have hI' := inputsOK_inX (tubeAr_ok hσ L0 Lt) hI hPl y
    obtain ⟨t0, t1, t2, h0, h1, h2, hM⟩ := mosJ_ok_genM Kt hσ hI' hLt (hms y (by simp)) t j
    obtain ⟨τ, hτ, hrest⟩ := mosJsX_ok_parts hσ hI hLt hPl ys (fun y' h => hms y' (by simp [h]))
      ts (j + 1) hd'
    refine ⟨fun s => if s = L0 + 3 * j then t0 else if s = L0 + 3 * j + 1 then t1 else
      if s = L0 + 3 * j + 2 then t2 else τ s, fun s => by
        dsimp only; split_ifs <;> simp_all, fun σ' hag hτ' => ?_⟩
    have e0 : σ' (L0 + 3 * j) = t0 := by rw [hτ' _ (by omega)]; simp
    have e1 : σ' (L0 + 3 * j + 1) = t1 := by rw [hτ' _ (by omega)]; simp
    have e2 : σ' (L0 + 3 * j + 2) = t2 := by rw [hτ' _ (by omega)]; simp
    have er : ∀ s, L0 + 3 * (j + 1) ≤ s → σ' s = τ s := fun s hs => by
      rw [hτ' s (by omega)]
      simp [show s ≠ L0 + 3 * j by omega, show s ≠ L0 + 3 * j + 1 by omega,
        show s ≠ L0 + 3 * j + 2 by omega]
    obtain ⟨hJ, hP⟩ := hM σ' hag e0 e1 e2
    rw [volt_ptM] at hJ hP
    obtain ⟨hJr, hPr⟩ := hrest σ' hag er
    simp only [List.map_cons, Dev.mosJsX, hoff]
    refine ⟨(JOK.append hJ hJr).congr (funext fun i => funext fun k => ?_), hP, hPr⟩
    simp [List.map_cons]

/-- **Tube pass of the X check without branches**, with the partials: the `J` entries enclose
the tagged X residual's partials, and every conducting device's lifted partials enclose its
region partials at its own point. -/
theorem jacX_encl_parts {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ}
    {I : Inputs NetCheck.Form} {σ : ℕ → ℝ} {L0 Lt : ℕ} (hσ : Val σ)
    (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N p v) (hLt : L0 ≤ Lt) (hPl : 4 < I.P.length)
    (hmos : ∀ M ∈ N.mosList, mosOk M = true) (regs : List Region) :
    ∃ σ' : ℕ → ℝ, Val σ' ∧ (∀ s < L0, σ' s = σ s) ∧
      JOK Lt σ' (Dev.jacOfX Cd N L0 Lt I regs)
        (fun i k => fderiv ℝ (residualTagX Kt N p regs) v (Pi.single k 1) i) ∧
      PartsAllDX Kt σ' Lt N p v I L0 0 (mosPairs (offElems N)) regs := by
  obtain ⟨τ, hτ, hm⟩ := mosJsX_ok_parts Kt hσ hI hLt hPl (mosPairs (offElems N))
    (fun y hy => mosOk_of_pairs hmos hy) regs 0 (by rw [mosPairs_offElems_snd]; rfl)
  set σ' : ℕ → ℝ := fun s => if s < L0 then σ s else τ s
  have hval : Val σ' := fun s => by
    simp only [σ']; split_ifs
    · exact hσ s
    · exact hτ s
  have hag : ∀ s < L0, σ' s = σ s := fun s hs => by simp [σ', hs]
  obtain ⟨h1, hP⟩ := hm σ' hag (fun s hs => by simp [σ', show ¬ s < L0 by omega])
  refine ⟨σ', hval, hag, ?_, hP⟩
  have h2 := elemJs_ok (n := n) (Lt := Lt) (σ := σ') L0 N.elems
  have hb : ∀ M ∈ N.mosList, M.b.idx = none := fun M hM => (mosOk_spec (hmos M hM)).2.2
  rw [mosPairs_offElems_fst] at h1
  simp only [Dev.jacOfX]
  rw [devFormsX_eq]
  refine (JOK.append h1 h2).congr (funext fun i => funext fun k => ?_)
  rw [fderiv_residualTagX_eq Kt N p regs v hb i k]
  rfl

end Parts

/-! ## The right-hand side, each device on its own inputs -/

section RHS

variable (Kt : Contract Md Cd) {Lt : ℕ} {σ : ℕ → ℝ}

theorem mosRsX_ok {N : Netlist n r nx} {p : Params nx} {x : Fin n → ℝ}
    {I : Inputs NetCheck.Form} {L0 : ℕ} (v : Node n r) :
    ∀ (ys : List (Mos n r × Off nx)) (ts : List Region) (j : ℕ),
      ys.map Prod.snd = (N.mosOffs.zip N.mosBetas).drop j →
      PartsAllDX Kt σ Lt N p x I L0 j ys ts →
      ROK (n := n) Lt σ (Dev.mosRsX Cd N I L0 Lt v j (ys.map Prod.fst)
          (ys.map fun y => Cd.dv (tubeAr L0 Lt)
            (devIn Cd (tubeAr L0 Lt) N (inX (tubeAr L0 Lt) I y) y.1)) ts)
        (fun i => -((ys.zip ts).map (fun yt =>
          mosColM Kt N (ptM p yt.1) (volt N p x) yt.1.1 yt.2 (nodeE v) i.val)).sum)
  | [], ts, j, _, _ => ROK.nil.congr (funext fun i => by cases ts <;> simp)
  | y :: ys, [], j, _, _ => ROK.nil.congr (funext fun i => by simp)
  | y :: ys, t :: ts, j, hd, hP => by
    obtain ⟨hoff, hd'⟩ := offIn_eq (tubeAr L0 Lt) N I hd
    obtain ⟨hM, hrest⟩ := hP
    simp only [List.map_cons, Dev.mosRsX, Dev.mosPartsX, hoff]
    have ih := mosRsX_ok v ys ts (j + 1) hd' hrest
    by_cases ht : t = .cutoff
    · subst ht
      have h0 : Dev.mosParts Cd N (inX (tubeAr L0 Lt) I y) L0 Lt j y.1
          (Cd.dv (tubeAr L0 Lt) (devIn Cd (tubeAr L0 Lt) N (inX (tubeAr L0 Lt) I y) y.1))
          .cutoff = none := rfl
      rw [h0]
      refine (ROK.append (ROK.nil (n := n)) ih).congr (funext fun i => ?_)
      simp [mosColM_cutoff]
    · rw [mosParts_eqD _ _ _ _ _ _ _ ht]
      refine (ROK.append (mosR_ok v y.1 (hM ht)) ih).congr (funext fun i => ?_)
      simp only [Pi.add_apply, List.zip_cons_cons, List.map_cons, List.sum_cons, mosColM]
      ring

theorem nodeRX_ok {N : Netlist n r nx} {p : Params nx} {x : Fin n → ℝ}
    {I : Inputs NetCheck.Form} {L0 : ℕ} {regs : List Region}
    (hP : PartsAllDX Kt σ Lt N p x I L0 0 (mosPairs (offElems N)) regs) (v : Node n r)
    (hv : v.idx = none) :
    ROK (n := n) Lt σ (Dev.nodeRX Cd N I L0 Lt (Dev.devFormsX Cd (tubeAr L0 Lt) N I) regs v)
      (fun i => -((((mosPairs (offElems N)).zip regs).map (fun yt =>
          mosColM Kt N (ptM p yt.1) (volt N p x) yt.1.1 yt.2 (nodeE v) i.val)).sum +
        (N.elems.map (resCol v i.val)).sum)) := by
  have h1 := mosRsX_ok Kt v (mosPairs (offElems N)) regs 0
    (by rw [mosPairs_offElems_snd]; rfl) hP
  rw [mosPairs_offElems_fst] at h1
  simp only [Dev.nodeRX]
  rw [devFormsX_eq]
  refine (ROK.append h1
    (ROK.flatMap _ _ N.elems fun e _ => elemR_ok (Lt := Lt) (σ := σ) v hv e)).congr
    (funext fun i => ?_)
  simp only [Pi.add_apply, list_sum_map_neg, neg_add]

/-- **The right-hand side of external parameter `k`** with offsets: `extRX` encloses
`−extDerX`. -/
theorem extRX_ok {N : Netlist n r nx} {p : Params nx} {x : Fin n → ℝ}
    {I : Inputs NetCheck.Form} {L0 : ℕ} {regs : List Region}
    (hP : PartsAllDX Kt σ Lt N p x I L0 0 (mosPairs (offElems N)) regs) (k : Fin nx) :
    ROK (n := n) Lt σ (Dev.extRX Cd N I L0 Lt (Dev.devFormsX Cd (tubeAr L0 Lt) N I) regs k.val)
      (fun i => -extDerX Kt N p regs x k i) := by
  set ms := (mosPairs (offElems N)).zip regs
  set V := volt N p x
  have h1 := ROK.flatMap (Lt := Lt) (σ := σ) (n := n)
    (fun j => if (N.railVal j).isExt k.val = true then
      Dev.nodeRX Cd N I L0 Lt (Dev.devFormsX Cd (tubeAr L0 Lt) N I) regs (.rail j) else [])
    (fun j i => if (N.railVal j).isExt k.val = true then
      -((ms.map (fun yt =>
          mosColM Kt N (ptM p yt.1) V yt.1.1 yt.2 (nodeE (.rail j)) i.val)).sum +
        (N.elems.map (resCol (.rail j) i.val)).sum) else 0)
    (List.finRange r) (fun j _ => ROK.ite fun _ => nodeRX_ok Kt hP (.rail j) rfl)
  have h2 := ROK.flatMap (Lt := Lt) (σ := σ) (n := n) (isrcR Lt k.val) _ N.elems
    fun e _ => isrcR_ok k e
  refine (ROK.append h1 h2).congr (funext fun i => ?_)
  simp only [extDerX, Pi.add_apply]
  rw [← Fin.sum_univ_def]
  have e1 : ∀ j : Fin r, (if (N.railVal j).isExt k.val = true then
      -((ms.map (fun yt =>
          mosColM Kt N (ptM p yt.1) V yt.1.1 yt.2 (nodeE (.rail j)) i.val)).sum +
        (N.elems.map (resCol (.rail j) i.val)).sum) else 0) =
      -((if N.railVal j = .ext k then (1 : ℝ) else 0) *
        (ms.map (fun yt =>
          mosColM Kt N (ptM p yt.1) V yt.1.1 yt.2 (nodeE (.rail j)) i.val)).sum +
       (if N.railVal j = .ext k then (1 : ℝ) else 0) *
        (N.elems.map (resCol (.rail j) i.val)).sum) := fun j => by
    by_cases h : N.railVal j = .ext k
    · have h' : (N.railVal j).isExt k.val = true := (isExt_iff _ k).mpr h
      simp only [h', ↓reduceIte]; simp only [h, ↓reduceIte]; ring
    · have h' : ¬ (N.railVal j).isExt k.val = true := fun h'' => h ((isExt_iff _ k).mp h'')
      simp only [h', Bool.false_eq_true, ↓reduceIte]; simp only [h, ↓reduceIte]; ring
  simp only [e1, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [sum_fin_list_comm (fun j => if N.railVal j = .ext k then (1 : ℝ) else 0)
      (fun (yt : (Mos n r × Off nx) × Region) (j : Fin r) =>
        mosColM Kt N (ptM p yt.1) V yt.1.1 yt.2 (nodeE (.rail j)) i.val),
    sum_fin_list_comm (fun j => if N.railVal j = .ext k then (1 : ℝ) else 0)
      (fun (e : Elem n r nx) (j : Fin r) => resCol (.rail j) i.val e)]
  simp only [mosColM_rails, resCol_rails]
  have e2 : (N.elems.map (linCol N k i.val)).sum =
      (N.elems.map (fun e => match e with
        | .res _ a b g => (ind a i.val - ind b i.val) * ((g : ℝ) * (extW N k a - extW N k b))
        | _ => 0)).sum +
      (N.elems.map (fun e => match e with
        | .isrc _ a b val => (ind a i.val - ind b i.val) * srcW k val
        | _ => 0)).sum := by
    rw [← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    cases e <;> simp [linCol]
  rw [e2]
  simp only [list_sum_map_neg]
  ring_nf
  rfl

end RHS

/-! ## The broken netlist with offsets -/

section Broken

variable (Kt : Contract Md Cd)

/-- An element–offset pair of the broken netlist. -/
def liftEO (dev : String) (eo : Elem n r nx × Off nx) : Elem n (r + 1) (nx + 1) × Off (nx + 1) :=
  (eo.1.breakGate dev, (eo.2.1.liftExt, eo.2.2.liftExt))

theorem offElemsFrom_breakAt (dev : String) (vo bo : List (PExpr nx)) :
    ∀ (i : ℕ) (es : List (Elem n r nx)),
      offElemsFrom (vo.map PExpr.liftExt) (bo.map PExpr.liftExt) i (es.map (Elem.breakGate dev)) =
        (offElemsFrom vo bo i es).map (liftEO dev)
  | _, [] => rfl
  | i, e :: es => by
    have h0 : (PExpr.const 0 : PExpr (nx + 1)) = PExpr.liftExt (.const 0) := rfl
    simp only [List.map_cons, offElemsFrom, liftEO]
    rw [h0, List.getD_map, List.getD_map, offElemsFrom_breakAt dev vo bo (i + 1) es]

theorem offElems_breakAt (N : Netlist n r nx) (dev : String) :
    offElems (N.breakAt dev) = (offElems N).map (liftEO dev) :=
  offElemsFrom_breakAt dev N.vtOff N.betaOff 0 N.elems

theorem ptE_breakAt (p : Params nx) (vt : ℝ) (dev : String) (eo : Elem n r nx × Off nx) :
    ptE (p.snocExt vt) (liftEO dev eo) = (ptE p eo).snocExt vt := by
  rcases eo with ⟨⟨name, model, pol, d, g, s, b, wl, l⟩ | _ | _ | _, o⟩
  · simp only [liftEO, Elem.breakGate, ptE, PExpr.eval_liftExt, snocExt_vtAdd, snocExt_muScale]
  all_goals rfl

theorem usesExt_liftExt : ∀ e : PExpr nx, e.liftExt.usesExt nx = false
  | .const _ => rfl
  | .ext k => by simp [PExpr.liftExt, PExpr.usesExt, Nat.ne_of_lt k.isLt]
  | .add a b => by simp [PExpr.liftExt, PExpr.usesExt, usesExt_liftExt a, usesExt_liftExt b]
  | .sub a b => by simp [PExpr.liftExt, PExpr.usesExt, usesExt_liftExt a, usesExt_liftExt b]
  | .mul a b => by simp [PExpr.liftExt, PExpr.usesExt, usesExt_liftExt a, usesExt_liftExt b]

/-- No offset of the broken netlist reads its test voltage. -/
theorem offUses_breakAt_last (N : Netlist n r nx) (dev : String) :
    (N.breakAt dev).offUses nx = false := by
  simp [Netlist.offUses, Netlist.breakAt, List.any_map, Function.comp_def, usesExt_liftExt]

theorem breakAt_resx_nil {N : Netlist n r nx} (h : N.resx = []) (dev : String) :
    (N.breakAt dev).resx = [] := by
  simp [Netlist.breakAt, h]

theorem breakAt_diodes_nil {N : Netlist n r nx} (h : N.diodes = []) (dev : String) :
    (N.breakAt dev).diodes = [] := by
  rw [breakAt_diodes, h, List.map_nil]

/-- At `vt = v g` the broken netlist meets the strict guards where `N` does, each device at its
own point. -/
theorem guardsX_breakAt {N : Netlist n r nx} {dev : String} {g : Fin n}
    (hb : N.brkGate dev = some g) (p : Params nx) (regs : List Region) (v : Fin n → ℝ)
    (hG : GuardsX Kt N p regs v) : GuardsX Kt (N.breakAt dev) (p.snocExt (v g)) regs v := by
  intro y hy
  have hfst : (offElems (N.breakAt dev)).map Prod.fst =
      ((offElems N).map Prod.fst).map (Elem.breakGate dev) := by
    rw [offElems_breakAt, List.map_map, List.map_map]; rfl
  rw [hfst, expandTags_breakAt, offElems_breakAt, List.zip_map_left, List.mem_map] at hy
  obtain ⟨⟨eo, t⟩, het, rfl⟩ := hy
  have hg := hG (eo, t) het
  have hmem : eo.1 ∈ N.elems := by
    rw [← offElems_fst N]; exact List.mem_map_of_mem (List.of_mem_zip het).1
  simp only [Prod.map, id]
  rw [ptE_breakAt]
  rcases eo with ⟨⟨name, m, pol, d, g0, s, b, wl, l⟩ | _ | _ | _, o⟩
  · simp only [liftEO, Elem.breakGate, elemGuardM] at hg ⊢
    rw [devP_breakAt, Params.snocExt_T, volt_breakAt_lift, volt_breakAt_lift,
      volt_breakAt_lift, volt_breakAt_gate hb p v hmem]
    exact hg
  all_goals trivial

end Broken

/-! ## The per-leaf gain contract with offsets -/

section Leaf

/-- Where the strict guards hold, the X residual (no branches) has the tagged residual's
derivative. -/
theorem residualX_hasFDerivAt_nil (Kt : Contract Md Cd) (Dd : DiodeModel) {N : Netlist n r nx}
    (hrx : N.resx = []) (hdi : N.diodes = []) (p : Params nx) (regs : List Region)
    (x : Fin n → ℝ) (hg : GuardsX Kt N p regs x) :
    HasFDerivAt (residualX Md Dd N p) (fderiv ℝ (residualTagX Kt N p regs) x) x := by
  have h := list_out_eventuallyEqX (Md := Md) Kt N p x (offElems N) _
    (by rw [length_expandTags, List.length_map]) hg
  refine ((residualTagX_differentiable Kt N p regs) x).hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [h] with v hv
  rw [residualX_eq_pairs_nil Dd hrx hdi]
  exact hv

/-- The two enclosure bounds of a gain system at one point, for the X residual's derivative `J`
and source derivative `b`. -/
def GainBoundsX (Md : DevModel) {r' nx' : ℕ} (N : Netlist n r' nx') (p : Params nx')
    (k : Fin nx') (x : Fin n → ℝ) (Gc : GainCert n) (Bm : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin n → ℝ) : Prop :=
  ∃ (J : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (b : Fin n → ℝ),
    HasFDerivAt (residualX Md Net.Dev.Shockley.model N p) J x ∧
    HasDerivAt (fun u => residualX Md Net.Dev.Shockley.model N (p.setExt k u) x) b (p.ext k) ∧
    (∀ i k', |(1 - Gc.C * matOf J) i k'| ≤ Bm i k') ∧
    ∀ i, |(Gc.C *ᵥ (matOf J *ᵥ Gc.xt + b)) i| ≤ R i

/-- What a passing gain leaf with offsets means. -/
def GainLeafSemX (Md : DevModel) (N : Netlist n r nx) (G : GainSpec n) (B : Box (7 + nx))
    (L : LeafCert n nx) (Gc : GainCert n) : Prop :=
  (∀ i, 0 < Gc.w i) ∧ Gc.q < 1 ∧
  ∃ (Bm : Matrix (Fin n) (Fin n) ℝ) (R : Fin n → ℝ),
    (∀ i, (Bm *ᵥ Gc.w) i ≤ Gc.q * Gc.w i) ∧ (∀ i, R i + (Bm *ᵥ Gc.w) i ≤ Gc.w i) ∧
    match G.kind with
    | .transfer src o =>
        ∃ h : src < nx, ((G.min : ℚ) : ℝ) ≤ Net.gainSign G * Gc.xt o - Gc.w o ∧
          ∀ p : Params nx, B.Mem p.toVec → ∀ y ∈ tube L.w,
            GainBoundsX Md N p ⟨src, h⟩ (L.centre N.T0 p + y) Gc Bm R
    | .loop dev =>
        ∃ g, N.brkGate dev = some g ∧ ((G.min : ℚ) : ℝ) ≤ Net.gainSign G * (-Gc.xt g) - Gc.w g ∧
          ∀ p : Params nx, B.Mem p.toVec → ∀ y ∈ tube L.w,
            GainBoundsX Md (N.breakAt dev) (p.snocExt ((L.centre N.T0 p + y) g)) (Fin.last nx)
              (L.centre N.T0 p + y) Gc Bm R

theorem meetsGainX_of_leaf (Md : DevModel) (N : Netlist n r nx) (G : GainSpec n)
    (B : Box (7 + nx)) (L : LeafCert n nx) (Gc : GainCert n) (h : GainLeafSemX Md N G B L Gc)
    (p : Params nx) (hp : B.Mem p.toVec) (y : Fin n → ℝ) (hy : y ∈ tube L.w) :
    MeetsGainX Md Net.Dev.Shockley.model N G p (L.centre N.T0 p + y) := by
  obtain ⟨hw, hq, Bm, R, hBq, hself, hk⟩ := h
  unfold MeetsGainX
  revert hk
  cases hkind : G.kind with
  | transfer src o =>
    rintro ⟨hsrc, hmin, hall⟩
    obtain ⟨J, b, hJ, hb, hB, hR⟩ := hall p hp y hy
    obtain ⟨a, ha, hab⟩ := transferGainX_of_bounds Md _ N p ⟨src, hsrc⟩ _ J b hJ hb Gc.C Bm
      Gc.xt Gc.w R Gc.q hw hq hBq hself hB hR o
    exact ⟨hsrc, a, ha, hmin.trans (Net.gainSign_le G hab)⟩
  | loop dev =>
    rintro ⟨g, hg, hmin, hall⟩
    obtain ⟨J, b, hJ, hb, hB, hR⟩ := hall p hp y hy
    obtain ⟨a, ha, hab⟩ := transferGainX_of_bounds Md _ (N.breakAt dev)
      (p.snocExt ((L.centre N.T0 p + y) g)) (Fin.last nx) _ J b hJ hb Gc.C Bm Gc.xt Gc.w R Gc.q
      hw hq hBq hself hB hR g
    refine ⟨-a, (loopGainX_iff Md _ N p _ dev (-a)).mpr ⟨g, hg, by rwa [neg_neg]⟩, ?_⟩
    refine hmin.trans (Net.gainSign_le G ?_)
    rw [show -a - -Gc.xt g = -(a - Gc.xt g) by ring, abs_neg]
    exact hab

theorem gain_of_leafX (Md : DevModel) (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n)
    (B : Box (7 + nx)) (L : LeafCert n nx) (Gc : GainCert n) (h : LeafSemX Md N Sp B L)
    (hg : GainLeafSemX Md N G B L Gc) (p : Params nx) (hp : B.Mem p.toVec) :
    ∃ v, IsDCSolutionX Md Net.Dev.Shockley.model N p v ∧
      MeetsSpecX Md Net.Dev.Shockley.model N Sp p v ∧
      (∀ v', IsDCSolutionX Md Net.Dev.Shockley.model N p v' →
        (∀ i, |v' i - v i| ≤ ((Sp.rad i : ℚ) : ℝ)) → v' = v) ∧
      MeetsGainX Md Net.Dev.Shockley.model N G p v := by
  obtain ⟨hw, hq, hη, -, hrad, Bm, ρ, hBq, hself, hall⟩ := h
  obtain ⟨hres, htube⟩ := hall p hp
  have hJ : ∀ y ∈ tube L.w, HasFDerivAt
      (fun y => residualX Md Net.Dev.Shockley.model N p (L.centre N.T0 p + y))
      (fderiv ℝ (residualX Md Net.Dev.Shockley.model N p) (L.centre N.T0 p + y)) y := by
    intro y hy
    have h1 := (htube y hy).1.hasFDerivAt
    have h2 := h1.comp y ((hasFDerivAt_id y).const_add (L.centre N.T0 p))
    simpa using h2
  obtain ⟨y, hy, hG, hin, huniq⟩ := leaf_core
    (fun y => residualX Md Net.Dev.Shockley.model N p (L.centre N.T0 p + y)) L.C Bm L.w ρ
    hw L.q L.η hq hη _ hJ (fun y hy => (htube y hy).2.2) (by simpa using hres) hBq hself
  refine ⟨L.centre N.T0 p + y, (isDCSolutionX_iff _ _ _ _ _).mpr hG, (htube y hy).2.1,
    fun v' hv' hnear => ?_, meetsGainX_of_leaf Md N G B L Gc hg p hp y hy⟩
  have hy' : v' - L.centre N.T0 p ∈ tube L.w := by
    refine mem_tube_of_near L.w y (v' - L.centre N.T0 p) L.η hin fun i => ?_
    have := hnear i
    simp only [Pi.add_apply] at this
    simp only [Pi.sub_apply]
    calc |v' i - L.centre N.T0 p i - y i| = |v' i - (L.centre N.T0 p i + y i)| := by ring_nf
      _ ≤ ((Sp.rad i : ℚ) : ℝ) := this
      _ ≤ L.η * L.w i := hrad i
  have := huniq _ hy' (by simpa using (isDCSolutionX_iff _ _ _ _ _).mp hv')
  rw [← this]; simp

theorem dc_gain_of_checkX (Md : DevModel) (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (check : IBox (7 + nx) → LeafData → GainData → Bool)
    (check_sound : ∀ B d g, check B d g = true → ∃ (L : LeafCert n nx) (Gc : GainCert n),
      LeafSemX Md N Sp B.toBox L ∧ GainLeafSemX Md N G B.toBox L Gc)
    (B0 : IBox (7 + nx)) (hroot : ∀ p : Params nx, p.In R → B0.toBox.Mem p.toVec) (cov : GTree)
    (hcov : GTree.AllLeaves (fun B d g => check B d g = true) cov B0) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionX Md Net.Dev.Shockley.model N p v ∧
      MeetsSpecX Md Net.Dev.Shockley.model N Sp p v ∧
      (∀ v', IsDCSolutionX Md Net.Dev.Shockley.model N p v' →
        (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGainX Md Net.Dev.Shockley.model N G p v := by
  intro p hp
  obtain ⟨B, d, g, hc, hmem⟩ := GTree.cover _ cov B0 hcov p.toVec (hroot p hp)
  obtain ⟨L, Gc, hL, hG⟩ := check_sound B d g hc
  exact gain_of_leafX Md N Sp G B.toBox L Gc hL hG p hmem

end Leaf

end NetSound
