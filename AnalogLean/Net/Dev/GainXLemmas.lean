import AnalogLean.Net.Dev.GainSemX
import AnalogLean.Net.Dev.BreakX

/-!
# Pins of the gain semantics with offsets (`GainSemX`)

* `loopGainX_iff`: the loop gain is minus the transfer gain from the test voltage to the gate.
* `TransferGainX.unique`, `LoopGainX.unique`: each is a function of the operating point.
* `meetsGainX_iff_plain`: on a netlist without offsets, ranged resistors or diodes each
  definition is its `M` counterpart.
* `residualX_diodes_nil`, `meetsGainX_diodes_nil`: without diodes the diode model is not read.
* `isDCSolutionX_iff_residualBrkX`: the break does not move the operating point.
* `transferGainX_iff_frozen`: when the source parameter `k` occurs in no offset expression
  (`Netlist.offUses N k = false`, the lemma a generated module proves by `decide`), the transfer
  gain is the gain with every offset frozen at its value at `p` (`TransferGainXFz`).
-/

namespace NetSound

open NetCheck Net

variable {n r nx : ℕ} {Md : DevModel} {Dd : DiodeModel}

/-! ## Loop gain as a transfer gain; uniqueness -/

/-- The loop gain is minus the transfer gain from the test voltage (the last external parameter
of the broken netlist) to the gate node, at `vt = v g`. -/
theorem loopGainX_iff (Md : DevModel) (Dd : DiodeModel) (N : Netlist n r nx) (p : Params nx)
    (v : Fin n → ℝ) (dev : String) (T : ℝ) : LoopGainX Md Dd N p v dev T ↔ ∃ g,
      N.brkGate dev = some g ∧
      TransferGainX Md Dd (N.breakAt dev) (p.snocExt (v g)) v (Fin.last nx) g (-T) := by
  have hfun : ∀ g : Fin n, (fun u => residualX Md Dd (N.breakAt dev)
      ((p.snocExt (v g)).setExt (Fin.last nx) u) v) =
        fun vt => residualBrkX Md Dd N p dev vt v := by
    intro g; funext u; simp [residualBrkX, Params.snocExt_setExt_last]
  constructor
  · rintro ⟨g, hg, J, b, x, hJ, hb, hbij, hx, hT⟩
    refine ⟨g, hg, J, b, x, hJ, ?_, hbij, hx, by rw [hT, neg_neg]⟩
    rw [hfun g, Params.snocExt_last]; exact hb
  · rintro ⟨g, hg, J, b, x, hJ, hb, hbij, hx, hT⟩
    refine ⟨g, hg, J, b, x, hJ, ?_, hbij, hx, by rw [← hT, neg_neg]⟩
    rw [hfun g, Params.snocExt_last] at hb; exact hb

theorem TransferGainX.unique {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ} {k : Fin nx}
    {o : Fin n} {a a' : ℝ} (h : TransferGainX Md Dd N p v k o a)
    (h' : TransferGainX Md Dd N p v k o a') : a = a' := by
  obtain ⟨J, b, x, hJ, hb, hbij, hx, rfl⟩ := h
  obtain ⟨J', b', x', hJ', hb', -, hx', rfl⟩ := h'
  have e1 : J = J' := hJ.unique hJ'
  have e2 : b = b' := hb.unique hb'
  subst e1 e2
  rw [hbij.1 (hx.trans hx'.symm)]

theorem LoopGainX.unique {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ} {dev : String}
    {T T' : ℝ} (h : LoopGainX Md Dd N p v dev T) (h' : LoopGainX Md Dd N p v dev T') :
    T = T' := by
  obtain ⟨g, hg, J, b, x, hJ, hb, hbij, hx, rfl⟩ := h
  obtain ⟨g', hg', J', b', x', hJ', hb', -, hx', rfl⟩ := h'
  rw [hg] at hg'
  cases hg'
  have e1 : J = J' := hJ.unique hJ'
  have e2 : b = b' := hb.unique hb'
  subst e1 e2
  rw [hbij.1 (hx.trans hx'.symm)]

/-! ## Plain netlists and netlists without diodes -/

theorem breakAt_plainVals (N : Netlist n r nx) (dev : String) :
    (N.breakAt dev).plainVals = N.plainVals := by
  simp [Netlist.plainVals, Netlist.breakAt]

theorem transferGainX_iff_plain {N : Netlist n r nx} (hP : N.plainVals = true) (p : Params nx)
    (v : Fin n → ℝ) (k : Fin nx) (o : Fin n) (a : ℝ) :
    TransferGainX Md Dd N p v k o a ↔ TransferGainM Md N p v k o a := by
  have hr : ∀ q, residualX Md Dd N q = residualM Md N q := fun q =>
    funext (residualX_plain Md Dd hP q)
  simp only [TransferGainX, TransferGainM, hr]

theorem loopGainX_iff_plain {N : Netlist n r nx} (hP : N.plainVals = true) (p : Params nx)
    (v : Fin n → ℝ) (dev : String) (T : ℝ) :
    LoopGainX Md Dd N p v dev T ↔ LoopGainM Md N p v dev T := by
  have hP' : (N.breakAt dev).plainVals = true := by rw [breakAt_plainVals]; exact hP
  have hr : ∀ vt, residualBrkX Md Dd N p dev vt = residualBrkM Md N p dev vt := fun vt =>
    funext (residualX_plain Md Dd hP' _)
  simp only [LoopGainX, LoopGainM, hr]

/-- On a netlist without offsets, ranged resistors or diodes, `MeetsGainX` is `MeetsGainM`. -/
theorem meetsGainX_iff_plain {N : Netlist n r nx} (hP : N.plainVals = true) (G : GainSpec n)
    (p : Params nx) (v : Fin n → ℝ) : MeetsGainX Md Dd N G p v ↔ MeetsGainM Md N G p v := by
  rcases G with ⟨kind, inv, m⟩
  cases kind <;> simp only [MeetsGainX, MeetsGainM, transferGainX_iff_plain hP,
    loopGainX_iff_plain hP]

/-- Without diodes the residual does not read the diode model. -/
theorem residualX_diodes_nil {N : Netlist n r nx} (h : N.diodes = []) (Dd' : DiodeModel) :
    residualX Md Dd N = residualX Md Dd' N := by
  funext p v i
  simp [residualX, brList, h]

theorem meetsGainX_diodes_nil {N : Netlist n r nx} (h : N.diodes = []) (Dd' : DiodeModel)
    (G : GainSpec n) (p : Params nx) (v : Fin n → ℝ) :
    MeetsGainX Md Dd N G p v ↔ MeetsGainX Md Dd' N G p v := by
  have hb : ∀ dev : String, (N.breakAt dev).diodes = [] := fun dev => by
    rw [breakAt_diodes, h, List.map_nil]
  rcases G with ⟨kind, inv, m⟩
  cases kind with
  | transfer src o => simp only [MeetsGainX, TransferGainX, residualX_diodes_nil h Dd']
  | loop dev =>
    have hr : ∀ vt, residualBrkX Md Dd N p dev vt = residualBrkX Md Dd' N p dev vt := by
      intro vt; unfold residualBrkX; rw [residualX_diodes_nil (hb dev) Dd']
    simp only [MeetsGainX, LoopGainX, hr]

/-- The break does not move the operating point. -/
theorem isDCSolutionX_iff_residualBrkX {N : Netlist n r nx} {dev : String} {g : Fin n}
    (hb : N.brkGate dev = some g) (p : Params nx) (v : Fin n → ℝ) :
    IsDCSolutionX Md Dd N p v ↔ residualBrkX Md Dd N p dev (v g) v = 0 := by
  rw [residualBrkX, residualX_breakAt Dd hb]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

/-! ## The source derivative with the offsets frozen -/

theorem eval_setExt_of_usesExt {k : Fin nx} (p : Params nx) (u : ℝ) :
    ∀ e : PExpr nx, e.usesExt k.val = false → e.eval (p.setExt k u) = e.eval p
  | .const _, _ => rfl
  | .ext j, h => by
    have hj : j ≠ k := fun hjk => by simp [PExpr.usesExt, hjk] at h
    simp [PExpr.eval, Params.setExt, Function.update_of_ne hj]
  | .add a b, h => by
    simp only [PExpr.usesExt, Bool.or_eq_false_iff] at h
    simp [PExpr.eval, eval_setExt_of_usesExt p u a h.1, eval_setExt_of_usesExt p u b h.2]
  | .sub a b, h => by
    simp only [PExpr.usesExt, Bool.or_eq_false_iff] at h
    simp [PExpr.eval, eval_setExt_of_usesExt p u a h.1, eval_setExt_of_usesExt p u b h.2]
  | .mul a b, h => by
    simp only [PExpr.usesExt, Bool.or_eq_false_iff] at h
    simp [PExpr.eval, eval_setExt_of_usesExt p u a h.1, eval_setExt_of_usesExt p u b h.2]

theorem getD_eval_setExt {k : Fin nx} (p : Params nx) (u : ℝ) (l : List (PExpr nx))
    (h : l.any (PExpr.usesExt k.val) = false) (j : ℕ) :
    (l.getD j (.const 0)).eval (p.setExt k u) = (l.getD j (.const 0)).eval p := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : l[j]? with
  | none => rfl
  | some e =>
    have he : e ∈ l := List.mem_of_getElem? hj
    have hu : e.usesExt k.val = false := by
      rw [List.any_eq_false] at h
      simpa using h e he
    exact eval_setExt_of_usesExt p u e hu

/-- The element points with the offsets read at `p₀` and everything else at `p`. -/
noncomputable def pAtFz (N : Netlist n r nx) (p₀ p : Params nx) (j : ℕ) :
    Elem n r nx → Params nx
  | .mos _ _ pol _ _ _ _ _ _ => (p.vtAdd pol (vtOffVal N p₀ j)).muScale pol (betaOffVal N p₀ j)
  | _ => p

/-- `residualX` with every offset frozen at its value at `p₀`. -/
noncomputable def residualXFz (Md : DevModel) (Dd : DiodeModel) (N : Netlist n r nx)
    (p₀ p : Params nx) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (N.elems.mapIdx (fun j e => elemOutM Md N (pAtFz N p₀ p j e) (volt N p v) i e)).sum +
    ((brList Dd N).map (brOut p (volt N p v) i)).sum

theorem residualXFz_self (Md : DevModel) (Dd : DiodeModel) (N : Netlist n r nx)
    (p : Params nx) : residualXFz Md Dd N p p = residualX Md Dd N p := by
  have h : ∀ j e, pAtFz N p p j e = pAt N p j e := by intro j e; cases e <;> rfl
  funext v i
  simp only [residualXFz, residualX, h]

/-- The transfer gain with every offset frozen at its value at `p`: `TransferGainX` with the
source derivative taken of `residualXFz … p (p.setExt k u)`. -/
def TransferGainXFz (Md : DevModel) (Dd : DiodeModel) (N : Netlist n r nx) (p : Params nx)
    (v : Fin n → ℝ) (k : Fin nx) (o : Fin n) (a : ℝ) : Prop :=
  ∃ (J : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (b x : Fin n → ℝ),
    HasFDerivAt (residualX Md Dd N p) J v ∧
    HasDerivAt (fun u => residualXFz Md Dd N p (p.setExt k u) v) b (p.ext k) ∧
    Function.Bijective J ∧ J x = -b ∧ a = x o

/-- When `k` occurs in no offset expression, moving `p.ext k` moves no offset. -/
theorem residualX_setExt_frozen {N : Netlist n r nx} {k : Fin nx} (h : N.offUses k.val = false)
    (p : Params nx) (u : ℝ) (v : Fin n → ℝ) :
    residualX Md Dd N (p.setExt k u) v = residualXFz Md Dd N p (p.setExt k u) v := by
  simp only [Netlist.offUses, Bool.or_eq_false_iff] at h
  have hp : ∀ j e, pAt N (p.setExt k u) j e = pAtFz N p (p.setExt k u) j e := by
    intro j e
    cases e <;> simp only [pAt, pAtFz, vtOffVal, betaOffVal, getD_eval_setExt p u _ h.1,
      getD_eval_setExt p u _ h.2]
  funext i
  simp only [residualX, residualXFz, hp]

/-- **The offsets are frozen in a transfer gain from a parameter they do not read.** -/
theorem transferGainX_iff_frozen {N : Netlist n r nx} {k : Fin nx} (h : N.offUses k.val = false)
    (p : Params nx) (v : Fin n → ℝ) (o : Fin n) (a : ℝ) :
    TransferGainX Md Dd N p v k o a ↔ TransferGainXFz Md Dd N p v k o a := by
  have hf : (fun u => residualX Md Dd N (p.setExt k u) v) =
      fun u => residualXFz Md Dd N p (p.setExt k u) v :=
    funext fun u => residualX_setExt_frozen h p u v
  simp only [TransferGainX, TransferGainXFz, hf]

end NetSound
