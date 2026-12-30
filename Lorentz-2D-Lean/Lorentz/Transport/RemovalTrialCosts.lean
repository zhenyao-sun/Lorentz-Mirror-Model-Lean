module

public import Lorentz.Transport.RemovalOffsets

@[expose] public section

namespace Lorentz.Transport

open Exposure Surgery Network Network.ExposedWire Network.PhysicalEnergy
open scoped Classical

variable {inside active : Finset Vertex}

private theorem removalMean_const (x : ℝ) : uniformMean (fun _ ↦ x) = x := by
  simp [uniformMean]

private theorem removalMean_add (f g : Fin 3 → ℝ) :
    uniformMean (fun p ↦ f p + g p) = uniformMean f + uniformMean g := by
  unfold uniformMean
  rw [Finset.sum_add_distrib]
  ring

private theorem removalMean_sub (f g : Fin 3 → ℝ) :
    uniformMean (fun p ↦ f p - g p) = uniformMean f - uniformMean g := by
  unfold uniformMean
  rw [Finset.sum_sub_distrib]
  ring

private theorem removalMean_mul (b : ℝ) (f : Fin 3 → ℝ) :
    uniformMean (fun p ↦ b * f p) = b * uniformMean f := by
  unfold uniformMean
  rw [← Finset.mul_sum]
  ring

private theorem removalMean_sum {I : Type*} (s : Finset I) (f : I → Fin 3 → ℝ) :
    uniformMean (fun p ↦ ∑ i ∈ s, f i p) = ∑ i ∈ s, uniformMean (f i) := by
  unfold uniformMean
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

private theorem removalMean_mono (f g : Fin 3 → ℝ) (h : ∀ p, f p ≤ g p) :
    uniformMean f ≤ uniformMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun p _ ↦ h p)) (by norm_num)

theorem physicalEnergy_eq_ordinary_terminal_grid_weak (geo : Geometry) (axis : Bool) (ω : Config)
    (u : LabelVertex inside active → ℝ) :
    energy (graph geo axis ω) u = (∑ e : Wires inside active ω, stepSq ω u e) +
      (∑ v : ExposedVertex inside active, penaltyCost geo axis u v) +
      energy (grid geo axis) u + energy (connection geo) u := by
  have hterm : (∑ e : Wires inside active ω, (penaltyCost geo axis u (tailVertex ω e) +
      penaltyCost geo axis u (headVertex ω e))) = ∑ v : ExposedVertex inside active, penaltyCost geo axis u v := by
    have hE : (∑ e : Wires inside active ω, (penaltyCost geo axis u (tailVertex ω e) +
        penaltyCost geo axis u (headVertex ω e))) =
          ∑ a : WireEnd inside active, penaltyCost geo axis u (endVertex a) := by
      rw [← (endEquiv ω).sum_comp (fun a ↦ penaltyCost geo axis u (endVertex a)), Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      exact Finset.sum_congr rfl (fun _ _ ↦ add_comm _ _)
    have hsum : (∑ v : ExposedVertex inside active, penaltyCost geo axis u v) =
        (∑ y : Active inside active, penaltyCost geo axis u (.inl y)) +
        (∑ a : {w : WireEnd inside active // w.dart.tail ∉ inside}, penaltyCost geo axis u (.inr a)) := by
      convert Fintype.sum_sum_type (fun v : ExposedVertex inside active ↦ penaltyCost geo axis u v) using 1
      congr 1
      ext
      simp only [Finset.mem_univ]
    rw [hE, hsum]
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun a : WireEnd inside active ↦ a.dart.tail ∉ inside)
      (fun a ↦ penaltyCost geo axis u (endVertex a))
    have hzero : (∑ a : {a : WireEnd inside active // ¬a.dart.tail ∉ inside},
        penaltyCost geo axis u (endVertex a.val)) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      have ha := not_not.mp a.property
      simp [endVertex,ha,penaltyCost]
    rw [hzero,add_zero] at hsplit
    rw [← hsplit]
    simp only [penaltyCost, Finset.sum_const_zero, zero_add]
    apply Finset.sum_congr rfl
    intro a _
    rw [endVertex, dite_eq_right a.property]
  rw [energy_eq_wireCost]
  have hcost (e : Wires inside active ω) : wireCost geo axis ω u e =
      stepSq ω u e + (penaltyCost geo axis u (tailVertex ω e) + penaltyCost geo axis u (headVertex ω e)) := by
    unfold wireCost stepSq
    ring
  simp_rw [hcost]
  rw [Finset.sum_add_distrib, hterm]

private theorem removalTrial_grid_eq (geo : Geometry) (axis : Bool) (x : Active inside active)
    (u : LabelVertex inside active → ℝ) (δ : RemainingVertex x → ℝ) :
    energy (grid geo axis) (removalTrialLabel x u δ) = energy (grid geo axis) u := by
  unfold energy
  apply Finset.sum_congr rfl
  intro e _
  unfold grid
  rw [mapWire_step, mapWire_step]
  rfl

private theorem removalTerminal_mean_eq (geo : Geometry) (axis : Bool) (x : Active inside active)
    (u : LabelVertex inside active → ℝ) (δ : Fin 3 → RemainingVertex x → ℝ)
    (hδ : ∀ a, uniformMean (fun p ↦ δ p a) = 0) :
    uniformMean (fun p ↦ (∑ w : ExposedVertex inside (active.erase x.val),
      penaltyCost geo axis (removalTrialLabel x u (δ p)) w) -
      (∑ w : ExposedVertex inside active, penaltyCost geo axis u w)) =
      2 * uniformMean (fun p ↦ ∑ w ∈ survivingTerminals x, δ p w ^ 2) := by
  let R := RemainingVertex x
  let old (w : R) := penaltyCost geo axis u w.val
  let new (p : Fin 3) (w : R) :=
    penaltyCost geo axis (removalTrialLabel x u (δ p)) ((removalVertexEquiv x).symm w)
  have hOld : (∑ w : ExposedVertex inside active, penaltyCost geo axis u w) = ∑ w : R, old w := by
    have hs := Fintype.sum_subtype_add_sum_subtype (fun w : ExposedVertex inside active ↦ w ≠ .inl x)
      (penaltyCost geo axis u)
    have hz : (∑ w : {w : ExposedVertex inside active // ¬ w ≠ .inl x}, penaltyCost geo axis u w.val) = 0 := by
      apply Finset.sum_eq_zero
      intro w _
      rw [not_ne_iff.mp w.property]
      rfl
    rw [hz,add_zero] at hs
    exact hs.symm
  have hNew (p : Fin 3) : (∑ w : ExposedVertex inside (active.erase x.val),
      penaltyCost geo axis (removalTrialLabel x u (δ p)) w) = ∑ w : R, new p w :=
    ((removalVertexEquiv x).symm.sum_comp (penaltyCost geo axis (removalTrialLabel x u (δ p)))).symm
  have hMean (w : R) : uniformMean (fun p ↦ new p w - old w) =
      uniformMean (fun p ↦ if w.val.isRight then 2 * δ p w ^ 2 else 0) := by
    rcases w with ⟨v,hn⟩
    cases v with
    | inl y => simp [new,old,penaltyCost,removalVertexEquiv]
    | inr a =>
      let b := u (.inl (.inr a)) - terminalPosition geo axis a.val
      have heq (p : Fin 3) : new p ⟨.inr a,hn⟩ - old ⟨.inr a,hn⟩ =
          2 * ((b + δ p ⟨.inr a,hn⟩) ^ 2 - b ^ 2) := by
        change 2 * ((u (.inl (.inr a)) + δ p ⟨.inr a,hn⟩) - terminalPosition geo axis a.val) ^ 2 -
          2 * (u (.inl (.inr a)) - terminalPosition geo axis a.val) ^ 2 = _
        dsimp [b]
        ring
      simp only [heq, Sum.isRight_inr, ite_true, removalMean_mul]
      exact congrArg (fun r : ℝ ↦ 2 * r) (mean_square_shift b _ (hδ _))
  simp only [hNew,hOld,← Finset.sum_sub_distrib,removalMean_sum,hMean]
  unfold survivingTerminals
  simp only [Finset.sum_filter, removalMean_mul, removalMean_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : w.val.isRight = true
  · simp only [if_pos hw, removalMean_mul]
  · simp only [if_neg hw, removalMean_const, mul_zero]

private noncomputable def removalActiveEmbedding (x : Active inside active) :
    Active inside (active.erase x.val) ↪ Active inside active where
  toFun y := ⟨y.val,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp y.property).1,
    (Finset.mem_erase.mp (Finset.mem_inter.mp y.property).2).2⟩⟩
  inj' := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Active inside active → Vertex) h)

private theorem removalWeak_mean_le (geo : Geometry) (x : Active inside active)
    (u : LabelVertex inside active → ℝ) (δ : Fin 3 → RemainingVertex x → ℝ)
    (hδ : ∀ a, uniformMean (fun p ↦ δ p a) = 0) :
    uniformMean (fun p ↦ energy (connection geo) (removalTrialLabel x u (δ p)) -
      energy (connection geo) u) ≤ geo.weak * uniformMean (fun p ↦ ∑ w, δ p w ^ 2) := by
  let A := Active inside (active.erase x.val)
  let old (a : Active inside active) := geo.weak *
    (u (.inl (.inl a)) - u (.inr (PhysicalGrid.cellOf geo.origin geo.mesh a.val)))^2
  let lift (a : A) := removalVertexEquiv x (.inl a)
  let gap (a : A) := u (.inl (.inl (removalActiveEmbedding x a))) -
    u (.inr (PhysicalGrid.cellOf geo.origin geo.mesh a.val))
  have hold : (∑ a : A, old (removalActiveEmbedding x a)) ≤ energy (connection geo) u := by
    rw [← Finset.sum_map]
    change (∑ a ∈ Finset.univ.map (removalActiveEmbedding x), old a) ≤ ∑ a, old a
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ ↦
      mul_nonneg geo.weak_nonneg (sq_nonneg _))
  have hswap (p : Fin 3) : energy (connection geo) (removalTrialLabel x u (δ p)) -
      (∑ a : A, old (removalActiveEmbedding x a)) =
      ∑ a : A, geo.weak * ((gap a + δ p (lift a)) ^ 2 - gap a ^ 2) := by
    unfold energy
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ ↦ ?_)
    change geo.weak * ((u (.inl (.inl (removalActiveEmbedding x a))) + δ p (lift a)) -
      u (.inr (PhysicalGrid.cellOf geo.origin geo.mesh a.val))) ^ 2 - old (removalActiveEmbedding x a) = _
    have he : (removalActiveEmbedding x a).val = a.val := rfl
    unfold gap old
    rw [he]
    ring
  have hm₁ := removalMean_mono _ _ (fun p ↦ sub_le_sub_left hold (energy (connection geo) (removalTrialLabel x u (δ p))))
  refine hm₁.trans ?_
  simp only [hswap,removalMean_sum,removalMean_mul,mean_square_shift (gap _) _ (hδ _)]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ geo.weak_nonneg
  rw [← removalMean_sum, ← removalMean_sum]
  apply removalMean_mono
  intro p
  let e : A ↪ RemainingVertex x :=
    (Function.Embedding.inl.trans (removalVertexEquiv x).toEmbedding)
  have he : ∑ a : A, δ p (lift a) ^ 2 = ∑ w ∈ Finset.univ.map e, δ p w ^ 2 :=
    (Finset.sum_map Finset.univ e (fun w : RemainingVertex x ↦ δ p w ^ 2)).symm
  rw [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)

/-- The count appearing in the one-site physical drift is the expected
number of named short forest circuits realized by a uniform completion. -/
noncomputable def removalForestRealizedCount (ω : Config) (x : Active inside active)
    (hloop : ∀ i, (exterior ω).arrive (spoke ω x i) ≠ .inl x)
    (hroot : Function.Injective (fun i ↦ (exterior ω).arrive (spoke ω x i))) (r : ℕ) : ℝ :=
  let F := physicalForest ω x hloop hroot
  let P := physicalForestNames ω x hloop hroot
  (∑ colors : ExposedVertex inside active → Fin 3, ∑ e : F.cross r,
    eventWeight ((P.crossCycle e).Realizes (fillActive inside active ω colors)) 1) /
      (Fintype.card (ExposedVertex inside active → Fin 3) : ℝ)

private theorem removalWireSq_orient (ω : Config) (x : Active inside active)
    (depth : RemainingVertex x → ℕ) (u : RemainingVertex x → ℝ) (e : RemainingWire ω x) :
    ((removedExterior ω x).orientAway depth).wireSq u e = (removedExterior ω x).wireSq u e := by
  by_cases h : depth ((removedExterior ω x).tail e) ≤ depth ((removedExterior ω x).head e)
  · simp [Exterior.orientAway, Exterior.wireSq, h]
  · simp only [Exterior.orientAway, Exterior.wireSq, if_neg h]
    ring

/-- The physical energy difference is bounded by evaluating the new
graph at surviving trial labels. Coarse energy cancels and isolated
terminal constants make a nonpositive contribution to the difference. -/
theorem removalTrial_subtracted_le (geo : Geometry) (axis : Bool) (ω : Config)
    (x : Active inside active) (p : Fin 3) (u : LabelVertex inside active → ℝ)
    (δ : RemainingVertex x → ℝ) :
    let η := switch ω x.val (pairingColor p)
    let v := removalTrialLabel x u δ
    subtracted (inside := inside) (active := active.erase x.val) geo axis η (minimizer geo axis η) -
      subtracted geo axis ω u ≤
      ((∑ e : Wires inside (active.erase x.val) η, stepSq η v e) -
        ∑ e : Wires inside active ω, stepSq ω u e) +
      ((∑ w : ExposedVertex inside (active.erase x.val), penaltyCost geo axis v w) -
        ∑ w : ExposedVertex inside active, penaltyCost geo axis u w) +
      (energy (connection geo) v - energy (connection geo) u) := by
  intro η v
  refine (sub_le_sub_right (minimizer_le geo axis η v) _).trans ?_
  have hoff := removal_isolated_sum_mono geo axis ω x p
  unfold subtracted
  rw [physicalEnergy_eq_ordinary_terminal_grid_weak, physicalEnergy_eq_ordinary_terminal_grid_weak,
    removalTrial_grid_eq]
  linarith only [hoff]

set_option maxHeartbeats 600000 in
/-- The actual minimized scalar energy after a removal satisfies the
physical forest estimate. The surviving attachments and terminal
leaves contribute the variances of the same centered trial, while the
coarse grid keeps its old labels. -/
theorem physicalRemoval_mean_distinct (geo : Geometry) (axis : Bool) (ω : Config)
    (x : Active inside active) (hloop : ∀ i, (exterior ω).arrive (spoke ω x i) ≠ .inl x)
    (hroot : Function.Injective (fun i ↦ (exterior ω).arrive (spoke ω x i))) (r : ℕ) :
    let u := minimizer (inside := inside) (active := active) geo axis ω
    let ports (i : Fin 4) := u (.inl ((exterior ω).arrive (spoke ω x i)))
    let c := removalForestRealizedCount ω x hloop hroot r
    let η (p : Fin 3) := switch ω x.val (pairingColor p)
    uniformMean (fun p ↦ subtracted (inside := inside) (active := active.erase x.val)
        geo axis (η p) (minimizer geo axis (η p)) - subtracted geo axis ω u) ≤
      (4 * c + (1 / 8 : ℝ) * (1 / 3 : ℝ) ^ r + 3 / 16 * geo.weak) * centeredStar (centered ports)
        - 4 * (meanFour ports - u (.inl (.inl x))) ^ 2 := by
  intro u ports c η
  let F := physicalForest ω x hloop hroot
  let d := (removedExterior ω x).nearestDepth (switchRoots ω x hloop hroot)
  let δ (p : Fin 3) := F.perturb r (switchShift (centered ports) p)
  let old (w : RemainingVertex x) := u (.inl w.val)
  let new (p : Fin 3) (w : RemainingVertex x) := old w + δ p w
  let trial (p : Fin 3) := removalTrialLabel x u (δ p)
  let O (p : Fin 3) :=
    pairedEnergy (fun i ↦ new p (F.root i)) p +
      (∑ e, (((removedExterior ω x).orientAway d).wireSq (new p) e -
        ((removedExterior ω x).orientAway d).wireSq old e)) -
      ∑ i, (ports i - u (.inl (.inl x))) ^ 2
  let T (p : Fin 3) := (∑ w : ExposedVertex inside (active.erase x.val),
    penaltyCost geo axis (trial p) w) - (∑ w : ExposedVertex inside active, penaltyCost geo axis u w)
  let W (p : Fin 3) := energy (connection geo) (trial p) - energy (connection geo) u
  let Q (p : Fin 3) := ∑ w ∈ survivingTerminals x, δ p w ^ 2
  have hδ (v : RemainingVertex x) : uniformMean (fun p ↦ δ p v) = 0 :=
    F.switch_perturb_mean_zero r _ (centered_sum ports) v
  have hTerm : uniformMean T = 2 * uniformMean Q := removalTerminal_mean_eq geo axis x u δ hδ
  have hWeak := (removalWeak_mean_le geo x u δ hδ).trans
    (mul_le_mul_of_nonneg_left (F.centered_switch_forest_bracket r _ (centered_sum ports)) geo.weak_nonneg)
  have hNet : uniformMean (fun p ↦ O p + 2 * Q p) ≤
      (4 * c + (1 / 8 : ℝ) * (1 / 3 : ℝ) ^ r) * centeredStar (centered ports) -
        4 * (meanFour ports - u (.inl (.inl x))) ^ 2 := by
    have h := physical_forest_switch_drift ω x hloop hroot r (fun w ↦ u (.inl w))
    dsimp only at h
    convert h using 1
    · apply congrArg uniformMean
      funext p
      have ht : F.terminal = survivingTerminals x := rfl
      dsimp only [O,Q]
      rw [← ht]
      abel
    · rfl
  have hOrd (p : Fin 3) : (∑ e : Wires inside (active.erase x.val) (η p), stepSq (η p) (trial p) e) -
      ∑ e : Wires inside active ω, stepSq ω u e = O p := by
    have hp := removalTrial_ordinary_eq ω x hloop p u (δ p)
    have hOld := removalOriginal_ordinary_eq ω x hloop u
    dsimp only at hp
    rw [hp,hOld]
    unfold O
    rw [Finset.sum_sub_distrib]
    simp only [removalWireSq_orient]
    let enOld := ∑ e, (removedExterior ω x).wireSq old e
    let enNew := ∑ e, (removedExterior ω x).wireSq (new p) e
    let pairCost := pairedEnergy (fun i => new p (F.root i)) p
    let lost := ∑ i, (ports i - u (.inl (.inl x))) ^ 2
    change enNew + pairCost - (enOld + lost) = pairCost + (enNew - enOld) - lost
    ring
  have hPoint (p : Fin 3) :
      subtracted (inside := inside) (active := active.erase x.val) geo axis (η p)
        (minimizer geo axis (η p)) - subtracted geo axis ω u ≤ O p + T p + W p := by
    have h := removalTrial_subtracted_le geo axis ω x p u (δ p)
    exact h.trans_eq (congrArg (fun t : ℝ ↦ t + T p + W p) (hOrd p))
  refine (removalMean_mono _ _ hPoint).trans ?_
  rw [removalMean_add, removalMean_add, hTerm, ← removalMean_mul, ← removalMean_add]
  linarith only [hNet,hWeak]

private theorem removalTrial_shiftZero_terminal_weak (geo : Geometry) (axis : Bool)
    (x : Active inside active) (u : LabelVertex inside active → ℝ) :
    let trial := removalTrialLabel x u (fun _ ↦ 0)
    let T := (∑ w : ExposedVertex inside (active.erase x.val), penaltyCost geo axis trial w) -
      ∑ w : ExposedVertex inside active, penaltyCost geo axis u w
    let W := energy (connection geo) trial - energy (connection geo) u
    T = 0 ∧ W ≤ 0 := by
  intro trial T W
  have hMeanZero (w : RemainingVertex x) : uniformMean (fun _ ↦ (0 : ℝ)) = 0 := removalMean_const 0
  have hT : T = 0 := by
    have h := removalTerminal_mean_eq geo axis x u (fun _ _ ↦ 0) hMeanZero
    change uniformMean (fun _ ↦ T) = 2 * uniformMean (fun _ ↦ ∑ w ∈ survivingTerminals x, (0 : ℝ)^2) at h
    simpa only [removalMean_const,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,mul_zero] using h
  have hW : W ≤ 0 := by
    have h := removalWeak_mean_le geo x u (fun _ _ ↦ 0) hMeanZero
    change uniformMean (fun _ ↦ W) ≤ geo.weak * uniformMean (fun _ ↦ ∑ _ : RemainingVertex x, (0 : ℝ)^2) at h
    simpa only [removalMean_const,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,mul_zero] using h
  exact ⟨hT,hW⟩

/-- On the nonloop parallel-neighbor branch, keeping the surviving
labels unchanged gives the bound at the two-edge probability `1/9`. -/
theorem physicalRemoval_mean_nonloop_unchanged (geo : Geometry) (axis : Bool) (ω : Config)
    (x : Active inside active) (hloop : ∀ i, (exterior ω).arrive (spoke ω x i) ≠ .inl x) :
    let u := minimizer (inside := inside) (active := active) geo axis ω
    let ports (i : Fin 4) := u (.inl ((exterior ω).arrive (spoke ω x i)))
    let η (p : Fin 3) := switch ω x.val (pairingColor p)
    uniformMean (fun p ↦ subtracted (inside := inside) (active := active.erase x.val)
        geo axis (η p) (minimizer geo axis (η p)) - subtracted geo axis ω u) ≤
      4 * (1 / 9) * centeredStar (centered ports) - 4 * (meanFour ports - u (.inl (.inl x))) ^ 2 := by
  intro u ports η
  let trial := removalTrialLabel x u (fun _ ↦ 0)
  let T := (∑ w : ExposedVertex inside (active.erase x.val), penaltyCost geo axis trial w) -
    ∑ w : ExposedVertex inside active, penaltyCost geo axis u w
  let W := energy (connection geo) trial - energy (connection geo) u
  let O (p : Fin 3) := pairedEnergy (centered ports) p - ∑ i, (ports i - u (.inl (.inl x))) ^ 2
  obtain ⟨hT,hW⟩ := removalTrial_shiftZero_terminal_weak geo axis x u
  have hOrd (p : Fin 3) : (∑ e : Wires inside (active.erase x.val) (η p), stepSq (η p) trial e) -
      ∑ e : Wires inside active ω, stepSq ω u e = O p := by
    have hp := removalTrial_ordinary_eq ω x hloop p u (fun _ ↦ 0)
    dsimp only at hp
    rw [hp, removalOriginal_ordinary_eq ω x hloop u]
    simp only [add_zero]
    have hshift : pairedEnergy (centered ports) p = pairedEnergy ports p := by
      unfold pairedEnergy
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      unfold centered
      ring
    unfold O
    rw [hshift]
    let C := ∑ e, (removedExterior ω x).wireSq (fun w ↦ u (.inl w.val)) e
    let A := ∑ i, (ports i - u (.inl (.inl x))) ^ 2
    change C + pairedEnergy ports p - (C + A) = pairedEnergy ports p - A
    ring
  have hp (p : Fin 3) := removalTrial_subtracted_le geo axis ω x p u (fun _ ↦ 0)
  refine (removalMean_mono _ O (fun p ↦ ?_)).trans (centered_switch_parallel ports _ _ le_rfl)
  have h := (hp p).trans_eq (congrArg (fun t : ℝ ↦ t + T + W) (hOrd p))
  exact h.trans (by linarith only [hT,hW])

/-- The zero-offset trial gives a pointwise bound by the old star, for
each sampled pairing. It applies also when the removed site has loops. -/
theorem physicalRemoval_shiftZero_le (geo : Geometry) (axis : Bool) (ω : Config)
    (x : Active inside active) (p : Fin 3) :
    let u := minimizer (inside := inside) (active := active) geo axis ω
    let η := switch ω x.val (pairingColor p)
    subtracted (inside := inside) (active := active.erase x.val) geo axis η (minimizer geo axis η) -
      subtracted geo axis ω u ≤ activeStar ω u x := by
  intro u η
  have h := removalTrial_subtracted_le geo axis ω x p u (fun _ ↦ 0)
  have hOrd := removalTrial_ordinary_shiftZero_le ω x p u
  obtain ⟨hT,hW⟩ := removalTrial_shiftZero_terminal_weak geo axis x u
  dsimp only at h hOrd hT hW
  linarith only [h,hOrd,hT,hW]

end Lorentz.Transport
