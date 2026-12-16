import AnalogLean.Net.Sound.GainForms

/-!
# Soundness of the gain stage: right-hand side and `Rg3` (spec §9.3, §9.4)

* `extR_ok`: the checker's right-hand-side entries `extR` (the V-source rule per rail driven by
  external parameter `k`, `nodeR` = `mosRs` + `elemR`, and the current sources `isrcR`) enclose
  `−Net.extDer` row by row, at the valuation of `jacOf_encl_gen` (whose lifted partials,
  `PartsAll`, are the column forms). Matched against `extDer_eq`.
* `gainRg_sound`: `Rg3 / D³` bounds `|C·(M·x̃ + b)|` entrywise, from `J` entries (`JOK`) and
  right-hand-side entries (`ROK`) at one valuation (`eTerms`, `rowSumF`, `rgEntry`).
-/

namespace NetSound

open NetCheck Net Matrix

variable {n r nx : ℕ}

/-! ## Right-hand-side entry lists -/

/-- Right-hand-side entries enclose the vector `f`: every entry has a value its form encloses
at `σ`, the form has length `Lt`, its row is a node, and the values at row `i` sum to `f i`. -/
def ROK (Lt : ℕ) (σ : ℕ → ℝ) (R : List (ℕ × NetCheck.Form)) (f : Fin n → ℝ) : Prop :=
  ∃ ent : List (ℕ × NetCheck.Form × ℝ), ent.map (fun e => (e.1, e.2.1)) = R ∧
    (∀ e ∈ ent, e.1 < n ∧ Form.Encl e.2.1 σ e.2.2 ∧ Form.WF Lt e.2.1) ∧
    ∀ i : Fin n, (ent.map (fun e => if e.1 = i.val then e.2.2 else 0)).sum = f i

section ROK

variable {Lt : ℕ} {σ : ℕ → ℝ}

theorem list_sum_map_mul_left {α : Type} (a : ℝ) (f : α → ℝ) :
    ∀ l : List α, (l.map (fun x => a * f x)).sum = a * (l.map f).sum
  | [] => by simp
  | x :: l => by simp [list_sum_map_mul_left a f l]; ring

theorem ROK.nil : ROK (n := n) Lt σ [] 0 := ⟨[], rfl, by simp, fun i => by simp⟩

theorem ROK.append {R1 R2 : List (ℕ × NetCheck.Form)} {f1 f2 : Fin n → ℝ}
    (h1 : ROK Lt σ R1 f1) (h2 : ROK Lt σ R2 f2) : ROK Lt σ (R1 ++ R2) (f1 + f2) := by
  obtain ⟨e1, m1, p1, s1⟩ := h1
  obtain ⟨e2, m2, p2, s2⟩ := h2
  refine ⟨e1 ++ e2, by simp [m1, m2], fun e he => ?_, fun i => ?_⟩
  · rcases List.mem_append.mp he with h | h
    · exact p1 e h
    · exact p2 e h
  · simp [List.map_append, List.sum_append, s1, s2]

theorem ROK.congr {R : List (ℕ × NetCheck.Form)} {f g : Fin n → ℝ} (h : ROK Lt σ R f)
    (e : f = g) : ROK Lt σ R g := e ▸ h

theorem ROK.ite {c : Prop} [Decidable c] {R : List (ℕ × NetCheck.Form)} {f : Fin n → ℝ}
    (h : c → ROK Lt σ R f) : ROK Lt σ (if c then R else []) (fun i => if c then f i else 0) := by
  by_cases hc : c
  · simp only [hc]; exact (h hc).congr (funext fun _ => by simp)
  · simp only [hc]; exact ROK.nil.congr (funext fun _ => by simp)

theorem list_sum_map_neg {α : Type} (f : α → ℝ) :
    ∀ l : List α, (l.map (fun a => -f a)).sum = -(l.map f).sum
  | [] => by simp
  | a :: l => by simp [list_sum_map_neg f l]; ring

/-- One optional entry at row `o`. -/
theorem ROK.opt {o : Option ℕ} (ho : ∀ i, o = some i → i < n) {A : NetCheck.Form} {x : ℝ}
    (hA : Form.Encl A σ x) (hw : Form.WF Lt A) :
    ROK (n := n) Lt σ (match (generalizing := false) o with | some i => [(i, A)] | none => [])
      (fun i' => (if o = some i'.val then 1 else 0) * x) := by
  cases o with
  | none => exact ROK.nil.congr (funext fun _ => by simp)
  | some i =>
    refine ⟨[(i, A, x)], rfl, fun e he => ?_, fun i' => ?_⟩
    · simp only [List.mem_singleton] at he; subst he; exact ⟨ho i rfl, hA, hw⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Option.some.injEq]
      by_cases h : i = i'.val <;> simp [h]

theorem ROK.flatMap {α : Type} (F : α → List (ℕ × NetCheck.Form)) (f : α → Fin n → ℝ) :
    ∀ l : List α, (∀ a ∈ l, ROK Lt σ (F a) (f a)) →
      ROK Lt σ (l.flatMap F) (fun i => (l.map (fun a => f a i)).sum)
  | [], _ => ROK.nil.congr (funext fun _ => by simp)
  | a :: l, h => by
    rw [List.flatMap_cons]
    refine (ROK.append (h a (by simp)) (ROK.flatMap F f l fun b hb => h b (by simp [hb]))).congr
      (funext fun i => ?_)
    simp [List.map_cons]

end ROK

/-! ## The column of a fixed node -/

/-- Terminal weights of a fixed node `v`: `1` on `v`. -/
def nodeE (v : Node n r) : Node n r → ℝ := fun a => if a = v then 1 else 0

/-- The resistor column of a fixed node `v` at row `i` (`linCol`'s resistor term with the
weights `nodeE v`). -/
noncomputable def resCol (v : Node n r) (i : ℕ) : Elem n r nx → ℝ
  | .res _ a b g => (ind a i - ind b i) * ((g : ℝ) * (nodeE v a - nodeE v b))
  | _ => 0

theorem ind_of_idx_none {a : Node n r} (h : a.idx = none) (i : ℕ) : ind a i = 0 := by
  simp [ind, h]

theorem ind_idx_lt (a : Node n r) : ∀ i, a.idx = some i → i < n := fun _ h => idx_lt h

section Node

variable {Lt : ℕ} {σ : ℕ → ℝ}

/-- `termR`: drain row `neg f`, source row `neg (neg f)`. -/
theorem termR_ok (M : Mos n r) {f : NetCheck.Form} {x : ℝ} (hf : Form.Encl f σ x)
    (hw : Form.WF Lt f) :
    ROK (n := n) Lt σ (termR M f) (fun i => -((ind M.d i.val - ind M.s i.val) * x)) := by
  refine (ROK.append (ROK.opt (ind_idx_lt M.d) (Form.neg_encl hf) (Form.neg_wf hw))
    (ROK.opt (ind_idx_lt M.s) (Form.neg_encl (Form.neg_encl hf))
      (Form.neg_wf (Form.neg_wf hw)))).congr (funext fun i => ?_)
  simp only [Pi.add_apply, ind]
  ring

/-- `mosR` of a conducting MOS: minus its column for the fixed node `v`. -/
theorem mosR_ok (v : Node n r) (M : Mos n r) {P : NetCheck.Form × NetCheck.Form ×
    NetCheck.Form × NetCheck.Form} {gm gds gsb : ℝ} (hP : PartsEncl σ Lt P gm gds gsb) :
    ROK (n := n) Lt σ (mosR v M (some P)) (fun i => -((ind M.d i.val - ind M.s i.val) *
      (gm * nodeE v M.g + gds * nodeE v M.d + (gsb - (gm + gds)) * nodeE v M.s -
        gsb * nodeE v M.b))) := by
  obtain ⟨gmF, gdsF, gsbF, jsF⟩ := P
  obtain ⟨⟨a0, w0⟩, ⟨a1, w1⟩, ⟨a2, w2⟩, ⟨a3, w3⟩⟩ := hP
  simp only [mosR]
  refine (((ROK.ite (c := M.g = v) fun _ => termR_ok M a0 w0).append
    (ROK.ite (c := M.d = v) fun _ => termR_ok M a1 w1)).append
    (ROK.ite (c := M.s = v) fun _ => termR_ok M a3 w3)).append
    (ROK.ite (c := M.b = v) fun _ => termR_ok M (Form.neg_encl a2) (Form.neg_wf w2))
    |>.congr (funext fun i => ?_)
  simp only [Pi.add_apply, nodeE]
  split_ifs <;> ring

/-- The MOS part of the column of a fixed node (`mosRs`), by induction over the MOS list. -/
theorem mosRs_ok {N₀ : Netlist n r nx} {p₀ : Params nx} {x : Fin n → ℝ}
    {I : Inputs NetCheck.Form} {L0 : ℕ} (v : Node n r) :
    ∀ (ms : List (Mos n r)) (ts : List Region) (j : ℕ),
      PartsAll σ Lt N₀ p₀ x I L0 j ms ts →
      ROK (n := n) Lt σ (mosRs N₀ I L0 Lt v j ms (ms.map (devDV (tubeAr L0 Lt) N₀ I)) ts)
        (fun i => -((ms.zip ts).map (fun Mt =>
          mosCol N₀ p₀ (volt N₀ p₀ x) Mt.1 Mt.2 (nodeE v) i.val)).sum)
  | [], ts, j, _ => ROK.nil.congr (funext fun i => by cases ts <;> simp)
  | M :: ms, [], j, _ => ROK.nil.congr (funext fun i => by simp)
  | M :: ms, t :: ts, j, hP => by
    obtain ⟨hM, hrest⟩ := hP
    simp only [List.map_cons, mosRs]
    have ih := mosRs_ok v ms ts (j + 1) hrest
    by_cases ht : t = .cutoff
    · subst ht
      rw [mosParts_cutoff]
      refine (ROK.append (ROK.nil (n := n)) ih).congr (funext fun i => ?_)
      simp [mosCol_cutoff]
    · rw [mosParts_eq _ _ _ _ _ _ _ ht]
      refine (ROK.append (mosR_ok v M (hM ht)) ih).congr (funext fun i => ?_)
      simp only [Pi.add_apply, List.zip_cons_cons, List.map_cons, List.sum_cons, mosCol]
      ring

/-- The resistor part of the column of a rail `v` (`elemR`). -/
theorem elemR_ok (v : Node n r) (hv : v.idx = none) (e : Elem n r nx) :
    ROK (n := n) Lt σ (elemR Lt v e) (fun i => -resCol v i.val e) := by
  cases e with
  | mos => exact ROK.nil.congr (funext fun _ => by simp [resCol])
  | isrc => exact ROK.nil.congr (funext fun _ => by simp [resCol])
  | cap => exact ROK.nil.congr (funext fun _ => by simp [resCol])
  | res name a b g =>
    have hg := Form.neg_encl (Form.neg_encl (Form.constQ_encl g Lt σ))
    have wg := Form.neg_wf (Form.neg_wf (Form.constQ_wf g Lt))
    simp only [elemR]
    refine (ROK.append (ROK.ite (c := a = v) fun _ => ROK.opt (ind_idx_lt b) hg wg)
      (ROK.ite (c := b = v) fun _ => ROK.opt (ind_idx_lt a) hg wg)).congr
      (funext fun i => ?_)
    simp only [Pi.add_apply, resCol, nodeE, neg_neg]
    by_cases ha : a = v <;> by_cases hb : b = v <;> simp [ha, hb, ind, hv]

/-- `nodeR` of a rail `v`: minus the column of `v`. -/
theorem nodeR_ok {N₀ : Netlist n r nx} {p₀ : Params nx} {x : Fin n → ℝ}
    {I : Inputs NetCheck.Form} {L0 : ℕ} {regs : List Region}
    (hP : PartsAll σ Lt N₀ p₀ x I L0 0 N₀.mosList regs) (v : Node n r) (hv : v.idx = none) :
    ROK (n := n) Lt σ (nodeR N₀ I L0 Lt (N₀.mosList.map (devDV (tubeAr L0 Lt) N₀ I)) regs v)
      (fun i => -(((N₀.mosList.zip regs).map (fun Mt =>
          mosCol N₀ p₀ (volt N₀ p₀ x) Mt.1 Mt.2 (nodeE v) i.val)).sum +
        (N₀.elems.map (resCol v i.val)).sum)) := by
  refine (ROK.append (mosRs_ok v _ _ 0 hP)
    (ROK.flatMap _ _ N₀.elems fun e _ => elemR_ok (Lt := Lt) (σ := σ) v hv e)).congr
    (funext fun i => ?_)
  simp only [Pi.add_apply, list_sum_map_neg, neg_add]

/-- `isrcR`: minus the current-source part of the column of parameter `k`. -/
theorem isrcR_ok (k : Fin nx) (e : Elem n r nx) :
    ROK (n := n) Lt σ (isrcR Lt k.val e) (fun i => -(match e with
      | .isrc _ a b val => (ind a i.val - ind b i.val) * srcW k val
      | _ => 0)) := by
  cases e with
  | mos => exact ROK.nil.congr (funext fun _ => by simp)
  | res => exact ROK.nil.congr (funext fun _ => by simp)
  | cap => exact ROK.nil.congr (funext fun _ => by simp)
  | isrc name a b val =>
    have hm : ofFx (-NetCheck.D) = -1 := by simp [ofFx]
    have hp : ofFx NetCheck.D = 1 := by simp [ofFx]
    have h1 := Form.const_encl (-NetCheck.D) Lt σ
    have h2 := Form.const_encl NetCheck.D Lt σ
    rw [hm] at h1
    rw [hp] at h2
    have hext : val.isExt k.val = true ↔ val = .ext k := by
      cases val with
      | const c => simp [SrcVal.isExt]
      | ext k' => simp [SrcVal.isExt, Fin.ext_iff]
    simp only [isrcR]
    by_cases hc : val.isExt k.val = true
    · simp only [hc, ↓reduceIte]
      refine (ROK.append (ROK.opt (ind_idx_lt a) h1 (Form.const_wf _ _))
        (ROK.opt (ind_idx_lt b) h2 (Form.const_wf _ _))).congr (funext fun i => ?_)
      simp [srcW, hext.mp hc, ind]
      ring
    · have hc' : val ≠ .ext k := fun h => hc (hext.mpr h)
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ROK.nil.congr (funext fun _ => by simp [srcW, hc'])

end Node

/-! ## The column of an external parameter -/

theorem isExt_iff (s : SrcVal nx) (k : Fin nx) : s.isExt k.val = true ↔ s = .ext k := by
  cases s with
  | const c => simp [SrcVal.isExt]
  | ext k' => simp [SrcVal.isExt, Fin.ext_iff]

/-- Exchanging a sum over the rails with a list sum. -/
theorem sum_fin_list_comm {α : Type} {m : ℕ} (c : Fin m → ℝ) (f : α → Fin m → ℝ) :
    ∀ l : List α, ∑ j : Fin m, c j * (l.map (fun a => f a j)).sum =
      (l.map (fun a => ∑ j : Fin m, c j * f a j)).sum
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
    rw [sum_fin_list_comm c f l]

/-- The rail weights sum to `extW`. -/
theorem extW_eq (N : Netlist n r nx) (k : Fin nx) (a : Node n r) :
    ∑ j : Fin r, (if N.railVal j = .ext k then (1 : ℝ) else 0) * nodeE (.rail j) a =
      extW N k a := by
  cases a with
  | gnd => simp [nodeE, extW]
  | free i => simp [nodeE, extW]
  | rail j0 =>
    simp only [nodeE, extW, Node.rail.injEq, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp

theorem mosCol_rails (N : Netlist n r nx) (p : Params nx) (V : Node n r → ℝ) (k : Fin nx)
    (M : Mos n r) (tag : Region) (i : ℕ) :
    ∑ j : Fin r, (if N.railVal j = .ext k then (1 : ℝ) else 0) *
        mosCol N p V M tag (nodeE (.rail j)) i = mosCol N p V M tag (extW N k) i := by
  simp only [mosCol, ← extW_eq N k, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem resCol_rails (N : Netlist n r nx) (k : Fin nx) (i : ℕ) (e : Elem n r nx) :
    ∑ j : Fin r, (if N.railVal j = .ext k then (1 : ℝ) else 0) * resCol (.rail j) i e =
      match e with
      | .res _ a b g => (ind a i - ind b i) * ((g : ℝ) * (extW N k a - extW N k b))
      | _ => 0 := by
  cases e with
  | mos => simp [resCol]
  | isrc => simp [resCol]
  | cap => simp [resCol]
  | res name a b g =>
    simp only [resCol, ← extW_eq N k]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- **The right-hand side of external parameter `k`** (`extR`, spec §9.3): at a valuation
whose lifted partials enclose the region partials of every conducting MOS at `x` (`PartsAll`,
from `jacOf_encl_gen`), the entries enclose `−extDer N₀ p₀ regs x k` row by row, for `k` not a
ranged `λ0` (`lamExt`). -/
theorem extR_ok {Lt : ℕ} {σ : ℕ → ℝ} {N₀ : Netlist n r nx} {p₀ : Params nx} {x : Fin n → ℝ}
    {I : Inputs NetCheck.Form} {L0 : ℕ} {regs : List Region}
    (hP : PartsAll σ Lt N₀ p₀ x I L0 0 N₀.mosList regs) (k : Fin nx)
    (hk : lamExt N₀ k.val = false) :
    ROK (n := n) Lt σ (extR N₀ I L0 Lt (N₀.mosList.map (devDV (tubeAr L0 Lt) N₀ I)) regs k.val)
      (fun i => -extDer N₀ p₀ regs x k i) := by
  have h1 := ROK.flatMap (Lt := Lt) (σ := σ) (n := n)
    (fun j => if (N₀.railVal j).isExt k.val = true then
      nodeR N₀ I L0 Lt (N₀.mosList.map (devDV (tubeAr L0 Lt) N₀ I)) regs (.rail j) else [])
    (fun j i => if (N₀.railVal j).isExt k.val = true then
      -(((N₀.mosList.zip regs).map (fun Mt =>
          mosCol N₀ p₀ (volt N₀ p₀ x) Mt.1 Mt.2 (nodeE (.rail j)) i.val)).sum +
        (N₀.elems.map (resCol (.rail j) i.val)).sum) else 0)
    (List.finRange r) (fun j _ => ROK.ite fun _ => nodeR_ok hP (.rail j) rfl)
  have h2 := ROK.flatMap (Lt := Lt) (σ := σ) (n := n) (isrcR Lt k.val) _ N₀.elems
    fun e _ => isrcR_ok k e
  refine (ROK.append h1 h2).congr (funext fun i => ?_)
  rw [extDer_eq _ _ _ _ _ hk]
  simp only [Pi.add_apply]
  rw [← Fin.sum_univ_def]
  have e1 : ∀ j : Fin r, (if (N₀.railVal j).isExt k.val = true then
      -(((N₀.mosList.zip regs).map (fun Mt =>
          mosCol N₀ p₀ (volt N₀ p₀ x) Mt.1 Mt.2 (nodeE (.rail j)) i.val)).sum +
        (N₀.elems.map (resCol (.rail j) i.val)).sum) else 0) =
      -((if N₀.railVal j = .ext k then (1 : ℝ) else 0) *
        ((N₀.mosList.zip regs).map (fun Mt =>
          mosCol N₀ p₀ (volt N₀ p₀ x) Mt.1 Mt.2 (nodeE (.rail j)) i.val)).sum +
       (if N₀.railVal j = .ext k then (1 : ℝ) else 0) *
        (N₀.elems.map (resCol (.rail j) i.val)).sum) := fun j => by
    by_cases h : N₀.railVal j = .ext k
    · have h' : (N₀.railVal j).isExt k.val = true := (isExt_iff _ k).mpr h
      simp only [h', ↓reduceIte]; simp only [h, ↓reduceIte]; ring
    · have h' : ¬ (N₀.railVal j).isExt k.val = true := fun h'' => h ((isExt_iff _ k).mp h'')
      simp only [h', Bool.false_eq_true, ↓reduceIte]; simp only [h, ↓reduceIte]; ring
  simp only [e1, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [sum_fin_list_comm (fun j => if N₀.railVal j = .ext k then (1 : ℝ) else 0)
      (fun (Mt : Mos n r × Region) (j : Fin r) =>
        mosCol N₀ p₀ (volt N₀ p₀ x) Mt.1 Mt.2 (nodeE (.rail j)) i.val),
    sum_fin_list_comm (fun j => if N₀.railVal j = .ext k then (1 : ℝ) else 0)
      (fun (e : Elem n r nx) (j : Fin r) => resCol (.rail j) i.val e)]
  simp only [mosCol_rails, resCol_rails]
  have e2 : (N₀.elems.map (linCol N₀ k i.val)).sum =
      (N₀.elems.map (fun e => match e with
        | .res _ a b g => (ind a i.val - ind b i.val) * ((g : ℝ) * (extW N₀ k a - extW N₀ k b))
        | _ => 0)).sum +
      (N₀.elems.map (fun e => match e with
        | .isrc _ a b val => (ind a i.val - ind b i.val) * srcW k val
        | _ => 0)).sum := by
    rw [← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    cases e <;> simp [linCol]
  rw [e2]
  simp only [list_sum_map_neg]
  ring

/-! ## `Rg3` (spec §9.4) -/

section Rg

variable {σ : ℕ → ℝ}

theorem smul_encl {A : NetCheck.Form} {x : ℝ} (z : ℤ) (hA : Form.Encl A σ x) :
    Form.Encl (NetCheck.Form.smul z A) σ (z * x) := by
  rw [Form.encl_iff] at *
  simp only [NetCheck.Form.smul, lin_mulList, iabs_eq]
  push_cast
  calc _ = |(z : ℝ) * (10 ^ 12 * x - ((A.c : ℝ) + lin A.a σ))| := by ring_nf
    _ = |(z : ℝ)| * |10 ^ 12 * x - ((A.c : ℝ) + lin A.a σ)| := abs_mul _ _
    _ ≤ |(z : ℝ)| * A.r := mul_le_mul_of_nonneg_left hA (abs_nonneg _)

theorem smul_wf {Lt : ℕ} {A : NetCheck.Form} (z : ℤ) (hA : Form.WF Lt A) :
    Form.WF Lt (NetCheck.Form.smul z A) := by
  unfold Form.WF at *; simp [NetCheck.Form.smul, mulList, hA]

/-- The row sum `rowSumF Ci` over entries enclosing their values: at scale `D²` it encloses
`Σ_e C_{i,row e}·v_e` (integers `C_{i,l}` at scale `D`). -/
theorem rowSumF_encl (Ci : List ℤ) (Lt : ℕ) :
    ∀ ent : List (ℕ × NetCheck.Form × ℝ),
      (∀ e ∈ ent, Form.Encl e.2.1 σ e.2.2 ∧ Form.WF Lt e.2.1) →
      (rowSumF Ci (NetCheck.Form.const 0 Lt) (ent.map fun e => (e.1, e.2.1))).a.length = Lt ∧
        |10 ^ 24 * (ent.map fun e => ofFx (Ci.getD e.1 0) * e.2.2).sum
          - (((rowSumF Ci (NetCheck.Form.const 0 Lt) (ent.map fun e => (e.1, e.2.1))).c : ℝ) +
            lin (rowSumF Ci (NetCheck.Form.const 0 Lt) (ent.map fun e => (e.1, e.2.1))).a σ)| ≤
          ((rowSumF Ci (NetCheck.Form.const 0 Lt) (ent.map fun e => (e.1, e.2.1))).r : ℝ)
  | [], _ => by simp [rowSumF, NetCheck.Form.const]
  | e :: es, h => by
    obtain ⟨ihl, ih⟩ := rowSumF_encl Ci Lt es (fun e he => h e (List.mem_cons_of_mem _ he))
    obtain ⟨he, hwf⟩ := h e List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, rowSumF]
    set rest := rowSumF Ci (NetCheck.Form.const 0 Lt) (es.map fun e => (e.1, e.2.1))
    have hl : rest.a.length = (mulList (Ci.getD e.1 0) e.2.1.a).length := by
      simp [mulList, ihl, hwf.symm]
    refine ⟨by simp [ihl, mulList, hwf.symm], ?_⟩
    rw [lin_add _ _ _ hl, lin_mulList]
    have he' := Form.encl_iff.mp he
    set γ : ℤ := Ci.getD e.1 0
    have hγ : |(γ : ℝ) * (10 ^ 12 * e.2.2 - ((e.2.1.c : ℝ) + lin e.2.1.a σ))| ≤
        |(γ : ℝ)| * e.2.1.r := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left he' (abs_nonneg _)
    have heq : 10 ^ 24 * (ofFx γ * e.2.2 +
          (es.map fun e => ofFx (Ci.getD e.1 0) * e.2.2).sum) -
        (((rest.c + γ * e.2.1.c : ℤ) : ℝ) + (lin rest.a σ + γ * lin e.2.1.a σ)) =
        (10 ^ 24 * (es.map fun e => ofFx (Ci.getD e.1 0) * e.2.2).sum
          - ((rest.c : ℝ) + lin rest.a σ)) +
        (γ : ℝ) * (10 ^ 12 * e.2.2 - ((e.2.1.c : ℝ) + lin e.2.1.a σ)) := by
      simp only [ofFx]; push_cast; ring
    rw [heq, iabs_eq]
    push_cast
    exact (abs_add_le _ _).trans (by linarith)

/-- `rgEntry` of the row sum bounds `|Σ_e C_{i,row e}·v_e|` at scale `D²·D`. -/
theorem rgEntry_sound (Ci : List ℤ) (Lt : ℕ) (hσ : Val σ) (ent : List (ℕ × NetCheck.Form × ℝ))
    (h : ∀ e ∈ ent, Form.Encl e.2.1 σ e.2.2 ∧ Form.WF Lt e.2.1) :
    |(ent.map fun e => ofFx (Ci.getD e.1 0) * e.2.2).sum| ≤
      (rgEntry (rowSumF Ci (NetCheck.Form.const 0 Lt) (ent.map fun e => (e.1, e.2.1))) : ℝ) /
        10 ^ 24 := by
  obtain ⟨-, hc⟩ := rowSumF_encl Ci Lt ent h
  set acc := rowSumF Ci (NetCheck.Form.const 0 Lt) (ent.map fun e => (e.1, e.2.1))
  set S := (ent.map fun e => ofFx (Ci.getD e.1 0) * e.2.2).sum
  have hl := abs_lin_le hσ acc.a
  have key : |10 ^ 24 * S| ≤ (rgEntry acc : ℝ) := by
    simp only [rgEntry, iabs_eq]
    push_cast
    have e1 : 10 ^ 24 * S = (acc.c : ℝ) + lin acc.a σ +
        (10 ^ 24 * S - ((acc.c : ℝ) + lin acc.a σ)) := by ring
    rw [e1]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl hl)) hc)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 24)] at key
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-- Double version of `sum_fin_entries`: a function of `(row, column)` summed over entries. -/
theorem sum_fin_entries2 {α : Type} (row col : α → ℕ) (val : α → ℝ) (c : ℕ → ℕ → ℝ) :
    ∀ ent : List α, (∀ e ∈ ent, row e < n ∧ col e < n) →
      ∑ l : Fin n, ∑ k : Fin n, c l.val k.val *
          (ent.map fun e => if row e = l.val ∧ col e = k.val then val e else 0).sum =
        (ent.map fun e => c (row e) (col e) * val e).sum
  | [], _ => by simp
  | e :: es, h => by
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
    rw [sum_fin_entries2 row col val c es (fun e he => h e (List.mem_cons_of_mem _ he))]
    congr 1
    obtain ⟨hr, hc⟩ := h e List.mem_cons_self
    rw [Finset.sum_eq_single ⟨row e, hr⟩]
    · rw [Finset.sum_eq_single ⟨col e, hc⟩]
      · simp
      · intro k _ hk
        have : col e ≠ k.val := fun h' => hk (Fin.ext h'.symm)
        simp [this]
      · simp
    · intro l _ hl
      have : row e ≠ l.val := fun h' => hl (Fin.ext h'.symm)
      simp [this]
    · simp

/-- **`Rg3` bounds the residual of the gain system** (spec §9.4): if the `M` entries enclose
`Mv` and the right-hand-side entries enclose `−b` at one valuation, then
`|C·(Mv·x̃ + b)|_i ≤ Rg3_i / D³` for the real gain certificate of the data. -/
theorem gainRg_sound {Lt : ℕ} (hσ : Val σ) (gd : GainData) {M : List (ℕ × ℕ × NetCheck.Form)}
    {R : List (ℕ × NetCheck.Form)} {Mv : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    (hM : JOK Lt σ M Mv) (hR : ROK Lt σ R (fun i => -b i)) (i : Fin n) :
    |((GainCert.ofData (n := n) gd).C *ᵥ (Mv *ᵥ (GainCert.ofData (n := n) gd).xt + b)) i| ≤
      rOf (gainRg n Lt gd M R) i := by
  obtain ⟨eM, mM, pM, sM⟩ := hM
  obtain ⟨eR, mR, pR, sR⟩ := hR
  set ent : List (ℕ × NetCheck.Form × ℝ) :=
    eM.map (fun e => (e.1, NetCheck.Form.smul (gd.x.getD e.2.1 0) e.2.2.1,
      (gd.x.getD e.2.1 0 : ℝ) * e.2.2.2)) ++
    eR.map (fun e => (e.1, NetCheck.Form.smul (-NetCheck.D) e.2.1,
      ((-NetCheck.D : ℤ) : ℝ) * e.2.2)) with hent
  have hmap : ent.map (fun e => (e.1, e.2.1)) = eTerms gd.x M R := by
    simp [hent, eTerms, ← mM, ← mR, List.map_map, Function.comp_def]
  have hok : ∀ e ∈ ent, Form.Encl e.2.1 σ e.2.2 ∧ Form.WF Lt e.2.1 := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h
      obtain ⟨-, -, h1, h2⟩ := pM e' he'
      exact ⟨smul_encl _ h1, smul_wf _ h2⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h
      obtain ⟨-, h1, h2⟩ := pR e' he'
      exact ⟨smul_encl _ h1, smul_wf _ h2⟩
  have hb := rgEntry_sound (gd.C.getD i.val []) Lt hσ ent hok
  rw [hmap] at hb
  have hRg : rOf (gainRg n Lt gd M R) i =
      (rgEntry (rowSumF (gd.C.getD i.val []) (NetCheck.Form.const 0 Lt)
        (eTerms gd.x M R)) : ℝ) / 10 ^ 36 := by
    simp only [rOf, gainRg, getD_range_map _ _ i.isLt]
  rw [hRg]
  -- the entry sum is `D·(C·(Mv·x̃ + b))_i`
  set c : ℕ → ℝ := fun l => ofFx ((gd.C.getD i.val []).getD l 0)
  have hS : (ent.map fun e => ofFx ((gd.C.getD i.val []).getD e.1 0) * e.2.2).sum =
      10 ^ 12 * ((GainCert.ofData (n := n) gd).C *ᵥ
        (Mv *ᵥ (GainCert.ofData (n := n) gd).xt + b)) i := by
    have h1 : (eM.map fun e => c e.1 * ((gd.x.getD e.2.1 0 : ℝ) * e.2.2.2)).sum =
        ∑ l : Fin n, ∑ k : Fin n, (c l.val * (gd.x.getD k.val 0 : ℝ)) * Mv l k := by
      have := sum_fin_entries2 (n := n) (fun e : ℕ × ℕ × NetCheck.Form × ℝ => e.1)
        (fun e => e.2.1) (fun e => e.2.2.2) (fun l k => c l * (gd.x.getD k 0 : ℝ)) eM
        (fun e he => ⟨(pM e he).1, (pM e he).2.1⟩)
      calc (eM.map fun e => c e.1 * ((gd.x.getD e.2.1 0 : ℝ) * e.2.2.2)).sum
          = (eM.map fun e => c e.1 * (gd.x.getD e.2.1 0 : ℝ) * e.2.2.2).sum := by
            congr 1; exact List.map_congr_left fun e _ => by ring
        _ = _ := by
            rw [← this]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
            rw [sM l k]
    have h2 : (eR.map fun e => c e.1 * (((-NetCheck.D : ℤ) : ℝ) * e.2.2)).sum =
        ∑ l : Fin n, c l.val * (10 ^ 12 * b l) := by
      have := sum_fin_entries (n := n) (fun e : ℕ × NetCheck.Form × ℝ => e.1) (fun e => e.2.2)
        c eR (fun e he => (pR e he).1)
      have e3 : (eR.map fun e => c e.1 * (((-NetCheck.D : ℤ) : ℝ) * e.2.2)).sum =
          -10 ^ 12 * (eR.map fun e => c e.1 * e.2.2).sum := by
        rw [← list_sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun e _ => ?_
        simp only [Int.cast_neg, D_cast]
        ring
      rw [e3, ← this]
      simp only [sR, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    simp only [hent, List.map_append, List.sum_append, List.map_map, Function.comp_def]
    change (eM.map fun e => c e.1 * ((gd.x.getD e.2.1 0 : ℝ) * e.2.2.2)).sum +
      (eR.map fun e => c e.1 * (((-NetCheck.D : ℤ) : ℝ) * e.2.2)).sum = _
    rw [h1, h2]
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, GainCert.ofData, Finset.mul_sum,
      mul_add, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [c, ofFx]; ring
    · refine Finset.sum_congr rfl fun l _ => ?_
      simp only [c]; ring
  rw [hS, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 12)] at hb
  rw [le_div_iff₀ (by norm_num)]
  rw [le_div_iff₀ (by norm_num)] at hb
  linarith

end Rg

end NetSound
