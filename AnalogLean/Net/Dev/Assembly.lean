import AnalogLean.Net.Dev.Inputs
import AnalogLean.Net.Sound.Assembly

/-!
# The residual pass over a device contract

`Sound/Assembly.lean`'s residual pass with every MOS current from the record `Cd` and the
contract's region current `Kt.br`: `resPass_encl_genM` (the `F` entries of the generic pass
enclose `residualTagM` at any inputs). The linear elements' entries are the original ones
(`elemFs_ok_gen`).
-/

namespace NetSound

open NetCheck Net NetCheck.Dev

variable {n r nx : ℕ} {Md : DevModel} {Cd : DevCheck}

section Split

variable (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx) (V : Node n r → ℝ)

/-- Drain current of a MOS in its region under the contract (sign-normalised for PMOS). -/
noncomputable def mosCurM (M : Mos n r) (tag : Region) : ℝ :=
  sgn M.pol * Kt.br (devP Md N p M.pol M.wl M.l) p.T (mosBias M V) tag

/-- What a MOS takes out of node `i` under the contract. -/
noncomputable def mosOutM (M : Mos n r) (tag : Region) (i : Fin n) : ℝ :=
  (ind M.d i.val - ind M.s i.val) * mosCurM Kt N p V M tag

theorem elemOutTagM_split (i : Fin n) (tag : Region) (e : Elem n r nx) :
    elemOutTagM Kt N p V i tag e =
      (match mosOf e with | some M => mosOutM Kt N p V M tag i | none => 0) +
        linOut N p V i e := by
  cases e with
  | mos name model pol d g s b wl l =>
    simp only [elemOutTagM, mosOf, mosOutM, linOut, mosCurM, add_zero, mosBias, ite_free]
    ring
  | res => simp [mosOf, linOut, elemOutTag, elemOutTagM]
  | isrc => simp [mosOf, linOut, elemOutTag, elemOutTagM]
  | cap => simp [mosOf, linOut, elemOutTag, elemOutTagM]

theorem mosOutM_cutoff (M : Mos n r) (i : Fin n) : mosOutM Kt N p V M .cutoff i = 0 := by
  simp [mosOutM, mosCurM, Kt.br_cutoff]

theorem residualTagM_split (regs : List Region) (v : Fin n → ℝ) (i : Fin n) :
    residualTagM Kt N p regs v i =
      ((N.mosList.zip regs).map (fun Mt => mosOutM Kt N p (volt N p v) Mt.1 Mt.2 i)).sum +
        (N.elems.map (linOut N p (volt N p v) i)).sum := by
  simp only [residualTagM]
  rw [List.map_congr_left (fun et _ => elemOutTagM_split Kt N p (volt N p v) i et.2 et.1),
    List.sum_map_add]
  congr 1
  · exact sum_zip_expandTags _ (fun M t => mosOutM Kt N p (volt N p v) M t i) (fun _ _ => rfl)
      (fun M => mosOutM_cutoff Kt N p _ M i) N.elems regs
  · have h := List.map_fst_zip (l₁ := N.elems) (l₂ := expandTags N.elems regs)
      (by rw [length_expandTags])
    conv_rhs => rw [← h]
    rw [List.map_map]; rfl

end Split

theorem mosF_eqD {α : Type} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α) (K j : ℕ)
    (M : Mos n r) (dv : α × α) {tag : Region} (htag : tag ≠ .cutoff) :
    Dev.mosF Cd ar N I K j M dv tag =
      pairF ar M.d M.s (sIof ar M.pol
        (ar.lift (Cd.cur ar (devIn Cd ar N I M) tag dv) (some (K + j)))) := by
  cases tag with
  | cutoff => exact absurd rfl htag
  | triode => obtain ⟨_, pol, _, _, _, _, _, _⟩ := M; cases pol <;> rfl
  | sat => obtain ⟨_, pol, _, _, _, _, _, _⟩ := M; cases pol <;> rfl

section Generic

variable (Kt : Contract Md Cd)
  {N₀ : Netlist n r nx} {p₀ : Params nx} {v : Fin n → ℝ} {I : Inputs NetCheck.QForm}
  {σ : ℕ → ℝ} {K Lt : ℕ}

/-- One MOS's `F` entries under the contract. -/
theorem mosF_ok_genM (hσ : Val σ) (hI : InputsOK (resAr K Lt) (ResG σ K) I N₀ p₀ v)
    (hLt : K ≤ Lt) {M : Mos n r} (hM : mosOk M = true) (tag : Region) (j : ℕ) :
    ∃ t : ℝ, |t| ≤ 1 ∧ ∀ σ' : ℕ → ℝ, (∀ s < K, σ' s = σ s) → σ' (K + j) = t →
      FOK K Lt σ' (Dev.mosF Cd (resAr K Lt) N₀ I K j M
          (Cd.dv (resAr K Lt) (devIn Cd (resAr K Lt) N₀ I M)) tag)
        (mosOutM Kt N₀ p₀ (volt N₀ p₀ v) M tag) := by
  by_cases htag : tag = .cutoff
  · subst htag
    refine ⟨0, by simp, fun σ' _ _ => ?_⟩
    exact FOK.nil.congr (funext fun i => (mosOutM_cutoff Kt N₀ p₀ _ M i).symm)
  have hcur := ((Kt.forms_ok (resAr_ok hσ K Lt)
    (devInOK_of_inputsOK Kt (resAr_ok hσ K Lt) hI hM)).2.2 tag htag).1
  obtain ⟨t, ht, hf⟩ := QForm.lift_some_encl (K := K) Lt (K + j)
    (by rw [hcur.2.1]; omega) hcur.1
  refine ⟨t, ht, fun σ' hag hj => ?_⟩
  have h1 := hf σ' (fun i hi => hag i (hcur.2.1 ▸ hi)) (fun i hi => hag i hi) hj
  have hw := QForm.lift_wf (Lt := Lt) (some (K + j)) hcur.2 hLt
  rw [mosF_eqD _ _ _ _ _ _ _ htag]
  have hs : ∀ pol : Pol, ∀ {A : NetCheck.QForm} {x : ℝ}, QForm.Encl K A σ' x →
      QForm.WF K Lt A → QForm.Encl K (sIof (resAr K Lt) pol A) σ'
        (sgn pol * x) ∧ QForm.WF K Lt (sIof (resAr K Lt) pol A) := by
    intro pol A x hA hwA
    cases pol
    · exact ⟨by simpa [sgn, sIof] using hA, hwA⟩
    · exact ⟨by simpa [sgn, sIof, resAr] using QForm.neg_encl hA, QForm.neg_wf hwA⟩
  obtain ⟨hs1, hs2⟩ := hs M.pol h1 hw
  exact (pairF_ok hs1 hs2).congr rfl

/-- The MOS part of `F` under the contract: one aux symbol per device. -/
theorem mosFs_ok_genM (hσ : Val σ) (hI : InputsOK (resAr K Lt) (ResG σ K) I N₀ p₀ v)
    (hLt : K ≤ Lt) :
    ∀ (ms : List (Mos n r)), (∀ M ∈ ms, mosOk M = true) → ∀ (ts : List Region) (j : ℕ),
      ∃ τ : ℕ → ℝ, (∀ s, |τ s| ≤ 1) ∧ ∀ σ' : ℕ → ℝ, (∀ s < K, σ' s = σ s) →
        (∀ s, K + j ≤ s → σ' s = τ s) →
        FOK K Lt σ' (Dev.mosFs Cd (resAr K Lt) N₀ I K j ms
            (ms.map fun M => Cd.dv (resAr K Lt) (devIn Cd (resAr K Lt) N₀ I M)) ts)
          (fun i => ((ms.zip ts).map
            (fun Mt => mosOutM Kt N₀ p₀ (volt N₀ p₀ v) Mt.1 Mt.2 i)).sum)
  | [], _, ts, j => ⟨fun _ => 0, by simp, fun σ' _ _ =>
      FOK.nil.congr (funext fun i => by simp)⟩
  | M :: ms, hms, [], j => ⟨fun _ => 0, by simp, fun σ' _ _ =>
      FOK.nil.congr (funext fun i => by simp)⟩
  | M :: ms, hms, t :: ts, j => by
    obtain ⟨t0, ht0, h0⟩ := mosF_ok_genM Kt hσ hI hLt (hms M (by simp)) t j
    obtain ⟨τ, hτ, hrest⟩ := mosFs_ok_genM hσ hI hLt ms (fun M' h => hms M' (by simp [h])) ts
      (j + 1)
    refine ⟨fun s => if s = K + j then t0 else τ s, fun s => by
      dsimp only; split_ifs <;> simp_all,
      fun σ' hag hτ' => ?_⟩
    have e0 : σ' (K + j) = t0 := by rw [hτ' _ le_rfl]; simp
    have e1 : ∀ s, K + (j + 1) ≤ s → σ' s = τ s := fun s hs => by
      rw [hτ' s (by omega)]; simp [show s ≠ K + j by omega]
    refine (FOK.append (h0 σ' hag e0) (hrest σ' hag e1)).congr (funext fun i => ?_)
    simp [List.map_cons]

/-- **Residual pass under the contract**, on any netlist and inputs. -/
theorem resPass_encl_genM (hσ : Val σ) (hI : InputsOK (resAr K Lt) (ResG σ K) I N₀ p₀ v)
    (hLt : K ≤ Lt) (hmos : ∀ M ∈ N₀.mosList, mosOk M = true) (regs : List Region) :
    ∃ σ' : ℕ → ℝ, Val σ' ∧ (∀ s < K, σ' s = σ s) ∧
      FOK K Lt σ' (Dev.mosFs Cd (resAr K Lt) N₀ I K 0 N₀.mosList
          (Dev.devForms Cd (resAr K Lt) N₀ I) regs ++
          N₀.elems.flatMap (elemF (resAr K Lt) N₀ I))
        (residualTagM Kt N₀ p₀ regs v) := by
  obtain ⟨τ, hτ, hm⟩ := mosFs_ok_genM Kt hσ hI hLt N₀.mosList hmos regs 0
  set σ' : ℕ → ℝ := fun s => if s < K then σ s else τ s
  have hval : Val σ' := fun s => by
    simp only [σ']; split_ifs
    · exact hσ s
    · exact hτ s
  have hag : ∀ s < K, σ' s = σ s := fun s hs => by simp [σ', hs]
  refine ⟨σ', hval, hag, ?_⟩
  have h1 := hm σ' hag (fun s hs => by simp [σ', show ¬ s < K by omega])
  have h2 := elemFs_ok_gen hval (hI.resCongr hag) hLt N₀.elems
  exact (FOK.append h1 h2).congr (funext fun i => (residualTagM_split Kt N₀ p₀ _ _ i).symm)

end Generic

end NetSound
