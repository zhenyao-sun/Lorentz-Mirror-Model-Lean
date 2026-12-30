import LorentzMirror.Affine.FaceIdealMoments

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators unitInterval

namespace LorentzMirror.Affine.Raw

open Moments

noncomputable section
variable {d : ℕ}

/-- The exact partition of the four slots into the two sampled bonds,
each with its own lower and upper half. -/
noncomputable def midpointRootPartition (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ) :
    Bool ⊕ Bool ≃ Fin (initial lo₁ lo₂ normal K).pending.length :=
  Equiv.ofBijective (Sum.elim (midpointRootSlot lo₁ lo₂ normal K false)
    (midpointRootSlot lo₁ lo₂ normal K true)) (by
      constructor
      · intro x y h
        have hv := congrArg Fin.val h
        rcases x with a | a <;> rcases y with b | b <;> cases a <;> cases b <;>
          simp [midpointRootSlot,midpointSlot] at hv ⊢
      · intro x
        have hh : x.val < 4 := by simpa [initial] using x.isLt
        have hx : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 := by omega
        rcases hx with h | h | h | h
        · exact ⟨.inl false,Fin.ext h.symm⟩
        · exact ⟨.inl true,Fin.ext h.symm⟩
        · exact ⟨.inr false,Fin.ext h.symm⟩
        · exact ⟨.inr true,Fin.ext h.symm⟩)

private theorem bool_pair_measurePreserving {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun z : Bool → X => (z false,z true))
      (Measure.pi fun _ : Bool => μ) (μ.prod μ) := by
  refine ⟨(measurable_pi_apply false).prodMk (measurable_pi_apply true),?_⟩
  apply Measure.ext_of_singleton
  rintro ⟨x,y⟩
  let v : Bool → X := fun b => if b then y else x
  have hx : (fun z : Bool → X => (z false,z true)) ⁻¹' {(x,y)} = {v} := by
    ext z
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Prod.mk.injEq]
    exact ⟨fun h => funext (fun b => by cases b; exact h.1; exact h.2),
      fun h => by subst z; exact ⟨rfl,rfl⟩⟩
  rw [Measure.map_apply ((measurable_pi_apply false).prodMk (measurable_pi_apply true))
    (measurableSet_singleton _),hx,← Set.singleton_prod_singleton,Measure.prod_prod,Measure.pi_singleton]
  simp [Fintype.prod_bool,v,mul_comm]

/-- The live adaptive forest carries two independent pairs of ideal
half-trees. The ordering inside each pair follows the geometric face. -/
theorem midpointForest_pairs_measurePreserving (lo₁ lo₂ : Site d) (normal : Fin d) (K N : ℕ) (p : I) :
    let s := initial lo₁ lo₂ normal K
    let ν := idealFaceHalfLaw d p N
    MeasurePreserving (fun t : DecoratedStageForest s N =>
      ((t (midpointRootSlot lo₁ lo₂ normal K false false),t (midpointRootSlot lo₁ lo₂ normal K false true)),
       (t (midpointRootSlot lo₁ lo₂ normal K true false),t (midpointRootSlot lo₁ lo₂ normal K true true))))
      (Measure.pi fun _ : Fin s.pending.length => ν) ((ν.prod ν).prod (ν.prod ν)) := by
  intro s ν
  let e := midpointRootPartition lo₁ lo₂ normal K
  have hslots := measurePreserving_piCongrLeft (fun _ : Bool ⊕ Bool => ν) e.symm
  have hpair := measurePreserving_sumPiEquivProdPi (fun _ : Bool ⊕ Bool => ν)
  have h := ((bool_pair_measurePreserving ν).prod (bool_pair_measurePreserving ν)).comp
    (hpair.comp hslots)
  convert h using 1 <;> try rfl
  funext t
  simp [MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi_apply,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, e, midpointRootPartition,
    Prod.map]
  exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩

/-- The centered two-crossing product of the actual padded ideal
forest is zero. In particular this uses the direction read from each
pair's lower tree, without conditioning on physical success. -/
theorem midpointForest_centered_product_zero (lo₁ lo₂ : Site d) (normal axis : Fin d)
    (K N k : ℕ) (hk : k ≤ N+1) (p : I) (hp : 0 < (p : ℝ)) :
    let s := initial lo₁ lo₂ normal K
    let ν := idealFaceHalfLaw d p N
    let score (t : DecoratedStageForest s N) (b : Bool) :=
      idealFaceMidpointScore p axis normal N k hk
        (t (midpointRootSlot lo₁ lo₂ normal K b false)) (t (midpointRootSlot lo₁ lo₂ normal K b true)) -
        idealFaceMean p axis normal k
    (∫ t, score t false * score t true ∂(Measure.pi fun _ : Fin s.pending.length => ν)) = 0 := by
  intro s ν score
  let F (z : IdealFaceHalf d N × IdealFaceHalf d N) := idealFaceMidpointScore p axis normal N k hk z.1 z.2
  let G (z : (IdealFaceHalf d N × IdealFaceHalf d N) × (IdealFaceHalf d N × IdealFaceHalf d N)) :=
    (F z.1 - idealFaceMean p axis normal k)*(F z.2 - idealFaceMean p axis normal k)
  have h := midpointForest_pairs_measurePreserving lo₁ lo₂ normal K N p
  have he := idealFaceMidpointScore_mean hp axis normal N k hk
  calc
    _ = ∫ z, G z ∂((ν.prod ν).prod (ν.prod ν)) := by
      rw [← h.map_eq,integral_map h.measurable.aemeasurable (measurable_of_countable G).aestronglyMeasurable]
    _ = 0 := by
      have hh := independent_centered_score_product (ν.prod ν) (ν.prod ν) F F he.1 he.1
      have hm : (∫ z, F z ∂ν.prod ν) = idealFaceMean p axis normal k := he.2
      rw [hm] at hh
      exact hh

end
end LorentzMirror.Affine.Raw
