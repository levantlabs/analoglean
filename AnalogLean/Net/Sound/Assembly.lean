import AnalogLean.Net.Sound.Device

/-!
# Soundness of the circuit forms, layer 3: assembly (spec §5.5)

The checker's assembled entry lists enclose the tagged residual and its Jacobian:

* `FOK`: the residual pass's `F` entries `(row, form)` (`residualForms`) enclose, row by row,
  `Net.residualTag` at the centre `c(p)` (`resForms_encl`);
* `JOK`: the tube pass's `J` entries `(row, column, form)` (`circuitForms`) enclose, entry by
  entry, `fderiv ℝ (Net.residualTag …) (c(p) + y) (Pi.single k 1) i` (`jacForms_encl`).

An entry list stands for the sum of its entries at each position (spec §5.5; a position without
an entry is 0). `FOK` / `JOK` carry a real value per entry, the enclosure of each entry at a
valuation that extends the pass's base valuation by the aux symbols (one per MOS current in
the residual pass, three per MOS in the tube pass), the full-length shape of each form, and
that the per-position sums of the values are the true quantity.

The element list is handled in two parts, as the checker emits it: all MOS first (`mosFs`,
`mosJs`, in `N.mosList` order with one tag each), then every element's linear part (`elemF`,
`elemJ`). `sum_zip_expandTags` relates the MOS part to `residualTag`'s per-element sum with
`expandTags`.
-/

namespace NetSound

open NetCheck Net

variable {n r nx : ℕ}

/-! ## Entry lists with values -/

/-- `F` entries enclose the row function `f`: every entry has a value its form encloses at
`σ`, the form has the full shape (linear length `Lt`, triangle over `K`), its row is a node,
and the values of the entries of row `i` sum to `f i`. -/
def FOK (K Lt : ℕ) (σ : ℕ → ℝ) (F : List (ℕ × NetCheck.QForm)) (f : Fin n → ℝ) : Prop :=
  ∃ ent : List (ℕ × NetCheck.QForm × ℝ), ent.map (fun e => (e.1, e.2.1)) = F ∧
    (∀ e ∈ ent, e.1 < n ∧ QForm.Encl K e.2.1 σ e.2.2 ∧ QForm.WF K Lt e.2.1) ∧
    ∀ i : Fin n, (ent.map (fun e => if e.1 = i.val then e.2.2 else 0)).sum = f i

/-- `J` entries enclose the matrix function `f`: every entry has a value its form encloses at
`σ`, the form has length `Lt`, row and column are nodes, and the values of the entries at
`(i, k)` sum to `f i k`. -/
def JOK (Lt : ℕ) (σ : ℕ → ℝ) (J : List (ℕ × ℕ × NetCheck.Form)) (f : Fin n → Fin n → ℝ) :
    Prop :=
  ∃ ent : List (ℕ × ℕ × NetCheck.Form × ℝ), ent.map (fun e => (e.1, e.2.1, e.2.2.1)) = J ∧
    (∀ e ∈ ent, e.1 < n ∧ e.2.1 < n ∧ Form.Encl e.2.2.1 σ e.2.2.2 ∧ Form.WF Lt e.2.2.1) ∧
    ∀ i k : Fin n,
      (ent.map (fun e => if e.1 = i.val ∧ e.2.1 = k.val then e.2.2.2 else 0)).sum = f i k

theorem FOK.nil {K Lt : ℕ} {σ : ℕ → ℝ} : FOK (n := n) K Lt σ [] 0 :=
  ⟨[], rfl, by simp, fun i => by simp⟩

theorem FOK.append {K Lt : ℕ} {σ : ℕ → ℝ} {F1 F2 : List (ℕ × NetCheck.QForm)}
    {f1 f2 : Fin n → ℝ} (h1 : FOK K Lt σ F1 f1) (h2 : FOK K Lt σ F2 f2) :
    FOK K Lt σ (F1 ++ F2) (f1 + f2) := by
  obtain ⟨e1, m1, p1, s1⟩ := h1
  obtain ⟨e2, m2, p2, s2⟩ := h2
  refine ⟨e1 ++ e2, by simp [m1, m2], fun e he => ?_, fun i => ?_⟩
  · rcases List.mem_append.mp he with h | h
    · exact p1 e h
    · exact p2 e h
  · simp [s1 i, s2 i]

theorem FOK.congr {K Lt : ℕ} {σ : ℕ → ℝ} {F : List (ℕ × NetCheck.QForm)} {f g : Fin n → ℝ}
    (h : FOK K Lt σ F f) (e : f = g) : FOK K Lt σ F g := e ▸ h

theorem JOK.nil {Lt : ℕ} {σ : ℕ → ℝ} : JOK (n := n) Lt σ [] 0 :=
  ⟨[], rfl, by simp, fun i k => by simp⟩

theorem JOK.append {Lt : ℕ} {σ : ℕ → ℝ} {J1 J2 : List (ℕ × ℕ × NetCheck.Form)}
    {f1 f2 : Fin n → Fin n → ℝ} (h1 : JOK Lt σ J1 f1) (h2 : JOK Lt σ J2 f2) :
    JOK Lt σ (J1 ++ J2) (f1 + f2) := by
  obtain ⟨e1, m1, p1, s1⟩ := h1
  obtain ⟨e2, m2, p2, s2⟩ := h2
  refine ⟨e1 ++ e2, by simp [m1, m2], fun e he => ?_, fun i k => ?_⟩
  · rcases List.mem_append.mp he with h | h
    · exact p1 e h
    · exact p2 e h
  · simp [s1 i k, s2 i k]

theorem JOK.congr {Lt : ℕ} {σ : ℕ → ℝ} {J : List (ℕ × ℕ × NetCheck.Form)}
    {f g : Fin n → Fin n → ℝ} (h : JOK Lt σ J f) (e : f = g) : JOK Lt σ J g := e ▸ h

/-! ## Node indicators -/

/-- `1` if the terminal is unknown node `i`, else `0`. -/
def ind (a : Node n r) (i : ℕ) : ℝ := if a.idx = some i then 1 else 0

theorem idx_eq_some_iff (a : Node n r) (i : Fin n) : a.idx = some i.val ↔ a = .free i := by
  cases a with
  | gnd => simp [Node.idx]
  | rail j => simp [Node.idx]
  | free k => simp [Node.idx, Fin.ext_iff]

theorem ite_free (a : Node n r) (i : Fin n) (x : ℝ) :
    (if a = .free i then x else 0) = ind a i.val * x := by
  simp only [ind, ← idx_eq_some_iff a i]
  split_ifs <;> simp

theorem idx_lt {a : Node n r} {i : ℕ} (h : a.idx = some i) : i < n := by
  cases a with
  | gnd => simp [Node.idx] at h
  | rail j => simp [Node.idx] at h
  | free k => simp only [Node.idx, Option.some.injEq] at h; omega

/-! ## The MOS part of a per-element sum -/

/-- A per-element quantity that vanishes on non-MOS elements and depends on a MOS only through
its `Mos` view: its sum over `zip elems (expandTags elems ts)` is the sum over the MOS list
zipped with `ts` (a MOS left without a tag gets `cutoff`, where `g` must vanish). -/
theorem sum_zip_expandTags {β : Type} [AddCommMonoid β] (f : Elem n r nx → Region → β)
    (g : Mos n r → Region → β)
    (hf : ∀ e t, f e t = match mosOf e with | some M => g M t | none => 0)
    (hg0 : ∀ M, g M .cutoff = 0) :
    ∀ (es : List (Elem n r nx)) (ts : List Region),
      ((es.zip (expandTags es ts)).map (fun et => f et.1 et.2)).sum =
        (((es.filterMap mosOf).zip ts).map (fun Mt => g Mt.1 Mt.2)).sum
  | [], _ => by simp [expandTags]
  | e :: es, ts => by
    cases e with
    | mos name model pol d g' s b wl l =>
      cases ts with
      | nil =>
        have ih := sum_zip_expandTags f g hf hg0 es []
        simp only [expandTags, isMos, ↓reduceIte, List.headD_nil, List.tail_nil, List.zip_cons_cons,
          List.map_cons, List.sum_cons, List.filterMap_cons, mosOf, List.zip_nil_right,
          List.map_nil, List.sum_nil] at ih ⊢
        rw [ih, hf]; simp [mosOf, hg0]
      | cons t ts =>
        have ih := sum_zip_expandTags f g hf hg0 es ts
        simp only [expandTags, isMos, ↓reduceIte, List.headD_cons, List.tail_cons,
          List.zip_cons_cons, List.map_cons, List.sum_cons, List.filterMap_cons, mosOf]
        rw [ih, hf]; rfl
    | res name a b gg =>
      have ih := sum_zip_expandTags f g hf hg0 es ts
      simp only [expandTags, isMos, Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons,
        List.map_cons, List.sum_cons, List.filterMap_cons, mosOf]
      rw [ih, hf]; simp [mosOf]
    | isrc name a b v =>
      have ih := sum_zip_expandTags f g hf hg0 es ts
      simp only [expandTags, isMos, Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons,
        List.map_cons, List.sum_cons, List.filterMap_cons, mosOf]
      rw [ih, hf]; simp [mosOf]
    | cap name a b c =>
      have ih := sum_zip_expandTags f g hf hg0 es ts
      simp only [expandTags, isMos, Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons,
        List.map_cons, List.sum_cons, List.filterMap_cons, mosOf]
      rw [ih, hf]; simp [mosOf]

/-! ## The tagged residual, split into MOS and linear parts -/

section Split

variable (N : Netlist n r nx) (p : Params nx) (V : Node n r → ℝ)

/-- Drain current of a MOS in its region (sign-normalised for PMOS), as `regionDrainCur`. -/
noncomputable def mosCur (M : Mos n r) (tag : Region) : ℝ :=
  sgn M.pol * regionId (mosP N p M) p.T (mosBias M V) tag

/-- What a MOS takes out of node `i`: its drain current at the drain, minus it at the source. -/
noncomputable def mosOut (M : Mos n r) (tag : Region) (i : Fin n) : ℝ :=
  (ind M.d i.val - ind M.s i.val) * mosCur N p V M tag

/-- What a resistor or current source takes out of node `i` (MOS: `0`). -/
noncomputable def linOut (i : Fin n) : Elem n r nx → ℝ
  | .mos .. => 0
  | e => elemOutTag N p V i .cutoff e

theorem elemOutTag_split (i : Fin n) (tag : Region) (e : Elem n r nx) :
    elemOutTag N p V i tag e =
      (match mosOf e with | some M => mosOut N p V M tag i | none => 0) + linOut N p V i e := by
  cases e with
  | mos name model pol d g s b wl l =>
    simp only [elemOutTag, mosOf, mosOut, linOut, mosCur, add_zero, regionDrainCur, mosP,
      mosBias, ite_free]
    ring
  | res => simp [mosOf, linOut, elemOutTag]
  | isrc => simp [mosOf, linOut, elemOutTag]
  | cap => simp [mosOf, linOut, elemOutTag]

theorem mosOut_cutoff (M : Mos n r) (i : Fin n) : mosOut N p V M .cutoff i = 0 := by
  simp [mosOut, mosCur, regionId]

/-- `residualTag` row `i` = the MOS currents (MOS list zipped with the tags) + the linear
elements. -/
theorem residualTag_split (regs : List Region) (v : Fin n → ℝ) (i : Fin n) :
    residualTag N p regs v i =
      ((N.mosList.zip regs).map (fun Mt => mosOut N p (volt N p v) Mt.1 Mt.2 i)).sum +
        (N.elems.map (linOut N p (volt N p v) i)).sum := by
  simp only [residualTag]
  rw [List.map_congr_left (fun et _ => elemOutTag_split N p (volt N p v) i et.2 et.1),
    List.sum_map_add]
  congr 1
  · exact sum_zip_expandTags _ (fun M t => mosOut N p (volt N p v) M t i) (fun _ _ => rfl)
      (fun M => mosOut_cutoff N p _ M i) N.elems regs
  · have h := List.map_fst_zip (l₁ := N.elems) (l₂ := expandTags N.elems regs)
      (by rw [length_expandTags])
    conv_rhs => rw [← h]
    rw [List.map_map]; rfl

end Split

/-! ## Residual pass: `F` entries -/

section ResF

variable {K Lt : ℕ} {σ : ℕ → ℝ}

/-- At most one entry, at row `o`. -/
def optEnt {β : Type} (o : Option ℕ) (A : β) : List (ℕ × β) :=
  match o with
  | some i => [(i, A)]
  | none => []

theorem pairF_eq {α : Type} (ar : Ar α) (a b : Node n r) (cur : α) :
    pairF ar a b cur = optEnt a.idx cur ++ optEnt b.idx (ar.neg cur) := by
  unfold pairF optEnt; rfl

/-- An optional single entry. -/
theorem FOK.opt {o : Option ℕ} (ho : ∀ i, o = some i → i < n) {A : NetCheck.QForm} {x : ℝ}
    (hA : QForm.Encl K A σ x) (hw : QForm.WF K Lt A) :
    FOK (n := n) K Lt σ (optEnt o A) (fun i => (if o = some i.val then 1 else 0) * x) := by
  unfold optEnt
  cases o with
  | none => exact ⟨[], rfl, by simp, fun i => by simp⟩
  | some i0 =>
    refine ⟨[(i0, A, x)], rfl, by simp [hA, hw, ho i0 rfl], fun i => ?_⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Option.some.injEq]
    split_ifs <;> simp_all [eq_comm]

/-- A two-terminal contribution (`pairF`): `cur` into row `a`, `neg(cur)` into row `b`. -/
theorem pairF_ok {a b : Node n r} {A : NetCheck.QForm} {x : ℝ} (hA : QForm.Encl K A σ x)
    (hw : QForm.WF K Lt A) :
    FOK (n := n) K Lt σ (pairF (resAr K Lt) a b A) (fun i => (ind a i.val - ind b i.val) * x) := by
  rw [pairF_eq]
  refine (FOK.append (FOK.opt (fun i h => idx_lt h) hA hw)
    (FOK.opt (fun i h => idx_lt h) (QForm.neg_encl hA) (QForm.neg_wf hw))).congr ?_
  funext i; simp only [Pi.add_apply, ind]; ring

end ResF

section ResPass

variable {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {p : Params nx}

/-- The signed current `sI` of `mosF`: `I` (n) or `neg(I)` (p). -/
def sIof {α : Type} (ar : Ar α) : Pol → α → α
  | .n, c => c
  | .p, c => ar.neg c

theorem mosF_eq {α : Type} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) (K j : ℕ)
    (M : Mos n r) (dv : α × α) {tag : Region} (htag : tag ≠ .cutoff) :
    mosF ar N I K j M dv tag =
      pairF ar M.d M.s (sIof ar M.pol
        (ar.lift (devI ar tag (kForm ar (I.P.getD (polBase M.pol) ar.zero) I.TH M.wl)
          dv.1 dv.2 (sForm ar dv.2 (lamOf ar N I M))) (some (K + j)))) := by
  cases tag with
  | cutoff => exact absurd rfl htag
  | triode => obtain ⟨_, pol, _, _, _, _, _, _⟩ := M; cases pol <;> rfl
  | sat => obtain ⟨_, pol, _, _, _, _, _, _⟩ := M; cases pol <;> rfl

theorem mosF_cutoff {α : Type} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) (K j : ℕ)
    (M : Mos n r) (dv : α × α) : mosF ar N I K j M dv .cutoff = [] := rfl

/-! ### The residual pass on any netlist and inputs

The pass is taken for any netlist `N₀` and inputs `I` whose quadratic forms enclose
(`InputsOK`, `ResG`) the parameters `p₀` and node voltages `v` at a base valuation `σ` over `K`
product symbols, every MOS with `mosOk`. The leaf's DC residual pass (`resForms_encl`) is the
instance at the leaf's own inputs; the output-forced pass (gain form 3) is the instance with the
output node's and the solved source's forms swapped. -/

/-- `ResG` reads only the `K` base symbols. -/
theorem ResG.congr {σ σ' : ℕ → ℝ} {K : ℕ} {A : NetCheck.QForm} {x : ℝ}
    (hag : ∀ s < K, σ' s = σ s) (h : ResG σ K A x) : ResG σ' K A x := by
  refine ⟨(QForm.encl_congr (fun i hi => ?_) (fun i hi => (hag i hi).symm)).mp h.1, h.2⟩
  by_contra hne
  have hlt : i < A.a.length := by
    by_contra hge
    exact hi (List.getD_eq_default _ _ (not_lt.mp hge))
  exact hne (hag i (h.2.1 ▸ hlt)).symm

theorem InputsOK.resCongr {σ σ' : ℕ → ℝ} {K Lt : ℕ} {I : Inputs NetCheck.QForm}
    {N₀ : Netlist n r nx} {p₀ : Params nx} {v : Fin n → ℝ} (hag : ∀ s < K, σ' s = σ s)
    (h : InputsOK (resAr K Lt) (ResG σ K) I N₀ p₀ v) :
    InputsOK (resAr K Lt) (ResG σ' K) I N₀ p₀ v :=
  ⟨fun j => (h.P j).congr hag, h.TH.congr hag, fun i => (h.X i).congr hag, h.Tm.congr hag⟩

section Generic

variable {N₀ : Netlist n r nx} {p₀ : Params nx} {v : Fin n → ℝ} {I : Inputs NetCheck.QForm}
  {σ : ℕ → ℝ} {K Lt : ℕ}

/-- One MOS's `F` entries at any inputs: the current lifted to aux symbol `K + j`, into the
drain and source rows. -/
theorem mosF_ok_gen (hσ : Val σ) (hI : InputsOK (resAr K Lt) (ResG σ K) I N₀ p₀ v)
    (hLt : K ≤ Lt) {M : Mos n r} (hM : mosOk M = true) (tag : Region) (j : ℕ) :
    ∃ t : ℝ, |t| ≤ 1 ∧ ∀ σ' : ℕ → ℝ, (∀ s < K, σ' s = σ s) → σ' (K + j) = t →
      FOK K Lt σ' (mosF (resAr K Lt) N₀ I K j M (devDV (resAr K Lt) N₀ I M) tag)
        (mosOut N₀ p₀ (volt N₀ p₀ v) M tag) := by
  by_cases htag : tag = .cutoff
  · subst htag
    refine ⟨0, by simp, fun σ' _ _ => ?_⟩
    rw [mosF_cutoff]
    exact FOK.nil.congr (funext fun i => (mosOut_cutoff N₀ p₀ _ M i).symm)
  have hcur := (device_ok (resAr_ok hσ K Lt) hI hM htag).1
  obtain ⟨t, ht, hf⟩ := QForm.lift_some_encl (K := K) Lt (K + j)
    (by rw [hcur.2.1]; omega) hcur.1
  refine ⟨t, ht, fun σ' hag hj => ?_⟩
  have h1 := hf σ' (fun i hi => hag i (hcur.2.1 ▸ hi)) (fun i hi => hag i hi) hj
  have hw := QForm.lift_wf (Lt := Lt) (some (K + j)) hcur.2 hLt
  rw [mosF_eq _ _ _ _ _ _ _ htag]
  have hs : ∀ pol : Pol, ∀ {A : NetCheck.QForm} {x : ℝ}, QForm.Encl K A σ' x →
      QForm.WF K Lt A → QForm.Encl K (sIof (resAr K Lt) pol A) σ'
        (sgn pol * x) ∧ QForm.WF K Lt (sIof (resAr K Lt) pol A) := by
    intro pol A x hA hwA
    cases pol
    · exact ⟨by simpa [sgn, sIof] using hA, hwA⟩
    · exact ⟨by simpa [sgn, sIof, resAr] using QForm.neg_encl hA, QForm.neg_wf hwA⟩
  obtain ⟨hs1, hs2⟩ := hs M.pol h1 hw
  exact (pairF_ok hs1 hs2).congr rfl

/-- The MOS part of `F` (`mosFs`) at any inputs: one aux symbol per device, `K + j` for
device `j`. -/
theorem mosFs_ok_gen (hσ : Val σ) (hI : InputsOK (resAr K Lt) (ResG σ K) I N₀ p₀ v)
    (hLt : K ≤ Lt) :
    ∀ (ms : List (Mos n r)), (∀ M ∈ ms, mosOk M = true) → ∀ (ts : List Region) (j : ℕ),
      ∃ τ : ℕ → ℝ, (∀ s, |τ s| ≤ 1) ∧ ∀ σ' : ℕ → ℝ, (∀ s < K, σ' s = σ s) →
        (∀ s, K + j ≤ s → σ' s = τ s) →
        FOK K Lt σ' (mosFs (resAr K Lt) N₀ I K j ms (ms.map (devDV (resAr K Lt) N₀ I)) ts)
          (fun i => ((ms.zip ts).map (fun Mt => mosOut N₀ p₀ (volt N₀ p₀ v) Mt.1 Mt.2 i)).sum)
  | [], _, ts, j => ⟨fun _ => 0, by simp, fun σ' _ _ =>
      FOK.nil.congr (funext fun i => by simp)⟩
  | M :: ms, hms, [], j => ⟨fun _ => 0, by simp, fun σ' _ _ =>
      FOK.nil.congr (funext fun i => by simp)⟩
  | M :: ms, hms, t :: ts, j => by
    obtain ⟨t0, ht0, h0⟩ := mosF_ok_gen hσ hI hLt (hms M (by simp)) t j
    obtain ⟨τ, hτ, hrest⟩ := mosFs_ok_gen hσ hI hLt ms (fun M' h => hms M' (by simp [h])) ts
      (j + 1)
    refine ⟨fun s => if s = K + j then t0 else τ s, fun s => by
      dsimp only; split_ifs <;> simp_all,
      fun σ' hag hτ' => ?_⟩
    have e0 : σ' (K + j) = t0 := by rw [hτ' _ le_rfl]; simp
    have e1 : ∀ s, K + (j + 1) ≤ s → σ' s = τ s := fun s hs => by
      rw [hτ' s (by omega)]; simp [show s ≠ K + j by omega]
    refine (FOK.append (h0 σ' hag e0) (hrest σ' hag e1)).congr (funext fun i => ?_)
    simp [List.map_cons]

/-- The linear elements' `F` entries (`elemF`) at any inputs: resistors and current sources. -/
theorem elemFs_ok_gen (hσ : Val σ) (hI : InputsOK (resAr K Lt) (ResG σ K) I N₀ p₀ v)
    (hLt : K ≤ Lt) :
    ∀ es : List (Elem n r nx),
      FOK K Lt σ (es.flatMap (elemF (resAr K Lt) N₀ I))
        (fun i => (es.map (linOut N₀ p₀ (volt N₀ p₀ v) i)).sum)
  | [] => FOK.nil.congr (funext fun i => by simp)
  | e :: es => by
    have hok := resAr_ok hσ K Lt
    have hx := nodeForm_ok hok hI
    have h1 : FOK K Lt σ (elemF (resAr K Lt) N₀ I e)
        (fun i => linOut N₀ p₀ (volt N₀ p₀ v) i e) := by
      cases e with
      | mos => exact FOK.nil.congr (funext fun i => by simp [linOut])
      | cap => exact FOK.nil.congr (funext fun i => by simp [linOut, elemOutTag])
      | res name a b g =>
        have h := hok.scale g.num (show (0 : ℤ) < (g.den : ℤ) by exact_mod_cast g.den_pos)
          (hok.sub (hx a) (hx b))
        refine (pairF_ok (QForm.lift_none_encl Lt h.1) (QForm.lift_wf none h.2 hLt)).congr
          (funext fun i => ?_)
        simp only [linOut, elemOutTag, ite_free, ind]
        rw [Rat.cast_def g]
        push_cast
        split_ifs <;> ring
      | isrc name a b val =>
        have h : ResG σ K (srcForm (resAr K Lt) I.P val) (srcVal p₀ val) := by
          cases val with
          | const c => exact hok.constQ c
          | ext k =>
            refine G_congr (hI.P (7 + k.val)) ?_
            simp only [pvec, show 7 + k.val < 7 + nx by omega, ↓reduceDIte, srcVal]
            show p₀.toVec (Fin.natAdd 7 k) = _
            simp [Params.toVec]
        refine (pairF_ok (QForm.lift_none_encl Lt h.1) (QForm.lift_wf none h.2 hLt)).congr
          (funext fun i => ?_)
        simp only [linOut, elemOutTag, ite_free, ind]
        split_ifs <;> ring
    exact (FOK.append h1 (elemFs_ok_gen hσ hI hLt es)).congr
      (funext fun i => by simp [List.map_cons])

/-- **Residual pass on any netlist and inputs**: there is a valuation extending `σ` (below `K`)
by one aux symbol per MOS, under which the `F` entries enclose, row by row, the tagged residual
of `N₀` at `p₀`, `v`. -/
theorem resPass_encl_gen (hσ : Val σ) (hI : InputsOK (resAr K Lt) (ResG σ K) I N₀ p₀ v)
    (hLt : K ≤ Lt) (hmos : ∀ M ∈ N₀.mosList, mosOk M = true) (regs : List Region) :
    ∃ σ' : ℕ → ℝ, Val σ' ∧ (∀ s < K, σ' s = σ s) ∧
      FOK K Lt σ' (mosFs (resAr K Lt) N₀ I K 0 N₀.mosList
          (N₀.mosList.map (devDV (resAr K Lt) N₀ I)) regs ++
          N₀.elems.flatMap (elemF (resAr K Lt) N₀ I))
        (residualTag N₀ p₀ regs v) := by
  obtain ⟨τ, hτ, hm⟩ := mosFs_ok_gen hσ hI hLt N₀.mosList hmos regs 0
  set σ' : ℕ → ℝ := fun s => if s < K then σ s else τ s
  have hval : Val σ' := fun s => by
    simp only [σ']; split_ifs
    · exact hσ s
    · exact hτ s
  have hag : ∀ s < K, σ' s = σ s := fun s hs => by simp [σ', hs]
  refine ⟨σ', hval, hag, ?_⟩
  have h1 := hm σ' hag (fun s hs => by simp [σ', show ¬ s < K by omega])
  have h2 := elemFs_ok_gen hval (hI.resCongr hag) hLt N₀.elems
  exact (FOK.append h1 h2).congr (funext fun i => (residualTag_split N₀ p₀ _ _ i).symm)

end Generic

/-! ### The leaf's residual pass (instances) -/

/-- Inputs of the residual pass at any valuation that agrees with `resVal` on the product
symbols (the aux symbols do not matter to the inputs). -/
theorem resInputs_ok' (hL : LeafOK N B L) (hp : InBox B p) {σ : ℕ → ℝ} (_hσ : Val σ)
    (hag : ∀ s < resK nx, σ s = resVal N B p s) (Lt : ℕ) :
    InputsOK (resAr (resK nx) Lt) (ResG σ (resK nx)) (resInputs N B L Lt) N p
      ((leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p) :=
  (resInputs_ok hL hp Lt).resCongr hag

/-- One MOS's `F` entries (spec §5.4, §5.5): the current lifted to aux symbol `K + j`, into the
drain and source rows. -/
theorem mosF_ok (hL : LeafOK N B L) (hp : InBox B p) {Lt : ℕ} (hLt : resK nx ≤ Lt)
    {M : Mos n r} (hM : M ∈ N.mosList) (tag : Region) (j : ℕ) :
    ∃ t : ℝ, |t| ≤ 1 ∧ ∀ σ' : ℕ → ℝ, (∀ s < resK nx, σ' s = resVal N B p s) →
      σ' (resK nx + j) = t →
      FOK (resK nx) Lt σ'
        (mosF (resAr (resK nx) Lt) N (resInputs N B L Lt) (resK nx) j M
          (devDV (resAr (resK nx) Lt) N (resInputs N B L Lt) M) tag)
        (mosOut N p (volt N p ((leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p)) M tag) :=
  mosF_ok_gen (resVal_val hL hp) (resInputs_ok hL hp Lt) hLt (hL.mosOk hM) tag j

/-- The MOS part of `F` (`mosFs`): one aux symbol per device, `K + j` for device `j`. -/
theorem mosFs_ok (hL : LeafOK N B L) (hp : InBox B p) {Lt : ℕ} (hLt : resK nx ≤ Lt) :
    ∀ (ms : List (Mos n r)), (∀ M ∈ ms, M ∈ N.mosList) → ∀ (ts : List Region) (j : ℕ),
      ∃ τ : ℕ → ℝ, (∀ s, |τ s| ≤ 1) ∧ ∀ σ' : ℕ → ℝ, (∀ s < resK nx, σ' s = resVal N B p s) →
        (∀ s, resK nx + j ≤ s → σ' s = τ s) →
        FOK (resK nx) Lt σ'
          (mosFs (resAr (resK nx) Lt) N (resInputs N B L Lt) (resK nx) j ms
            (ms.map (devDV (resAr (resK nx) Lt) N (resInputs N B L Lt))) ts)
          (fun i => ((ms.zip ts).map (fun Mt => mosOut N p
            (volt N p ((leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p)) Mt.1 Mt.2 i)).sum) :=
  fun ms hms => mosFs_ok_gen (resVal_val hL hp) (resInputs_ok hL hp Lt) hLt ms
    (fun M hM => hL.mosOk (hms M hM))

/-- The linear elements' `F` entries (`elemF`, spec §5.5): resistors and current sources. -/
theorem elemFs_ok (hL : LeafOK N B L) (hp : InBox B p) {Lt : ℕ} (hLt : resK nx ≤ Lt)
    {σ : ℕ → ℝ} (hσ : Val σ) (hag : ∀ s < resK nx, σ s = resVal N B p s) :
    ∀ es : List (Elem n r nx),
      FOK (resK nx) Lt σ (es.flatMap (elemF (resAr (resK nx) Lt) N (resInputs N B L Lt)))
        (fun i => (es.map (linOut N p (volt N p ((leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p))
          i)).sum) :=
  elemFs_ok_gen hσ (resInputs_ok' hL hp hσ hag Lt) hLt

/-- **Residual pass** (spec §5.5, §6.5): there is a valuation that extends the residual pass's
base valuation (parameters and θ) by one aux symbol per MOS, under which the `F` entries of
`residualForms` enclose, row by row, the tagged residual at the centre `c(p)`. Every entry has
the full shape (linear length `K + nM`, triangle over `K`) and a node row. The instance of
`resPass_encl_gen` at the leaf's own inputs. -/
theorem resForms_encl (hL : LeafOK N B L) (hp : InBox B p) :
    ∃ σ' : ℕ → ℝ, Val σ' ∧ (∀ s < resK nx, σ' s = resVal N B p s) ∧
      FOK (resK nx) (resK nx + N.mosList.length) σ' (residualForms N B L)
        (residualTag N p L.regions ((leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p)) :=
  resPass_encl_gen (resVal_val hL hp) (resInputs_ok hL hp _) (by omega)
    (fun M hM => hL.mosOk hM) L.regions

end ResPass

end NetSound
