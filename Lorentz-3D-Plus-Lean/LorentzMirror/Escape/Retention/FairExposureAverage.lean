import LorentzMirror.Escape.Retention.FairPhysicalExposure

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

variable {d : ℕ} (region : Finset (Site d)) (cuts : Set (PhysicalBond d))

/-- The actual fair-profile law is a probability measure because
forgetting the signs gives the original marked-profile law. -/
instance (p : ℝ) : IsProbabilityMeasure (fairProfileLaw region cuts p) := by
  constructor
  have hmap := fairProfileLaw_map_fst region cuts p
  have hm : Measurable
      (Sigma.fst : FairProfile region cuts → MarkedProfile (↥region) d) := fun _ _ => trivial
  have hu := congrArg (fun (μ : Measure (MarkedProfile (↥region) d)) => μ Set.univ) hmap
  rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ] at hu
  exact hu.trans (measure_univ : markedProfileLaw (↥region) d p Set.univ = 1)

/-- A bound conditional on each positive-mass observed fibre gives
the corresponding annealed bound for the exact finite fair law.
Zero-mass fibres contribute zero. -/
theorem fairProfile_annealed_le_of_fibres (p : ℝ) {T : Type*} [Fintype T]
    (observe : FairProfile region cuts → T) (cost : FairProfile region cuts → ℝ) (bound : T → ℝ)
    (hbound : ∀ t,
      let F := (Finset.univ : Finset (FairProfile region cuts)).filter (fun a => observe a = t)
      (fairProfileLaw region cuts p) F ≠ 0 →
        (∑ a ∈ F, ((fairProfileLaw region cuts p)[{a} | (F : Set _)]).toReal * cost a) ≤ bound t) :
    (∑ a : FairProfile region cuts, ((fairProfileLaw region cuts p) {a}).toReal * cost a) ≤
      ∑ t, ((fairProfileLaw region cuts p)
        ((Finset.univ : Finset (FairProfile region cuts)).filter (fun a => observe a = t))).toReal * bound t := by
  let μ := fairProfileLaw region cuts p
  let F (t : T) := (Finset.univ : Finset (FairProfile region cuts)).filter (fun a => observe a = t)
  change (∑ a : FairProfile region cuts, (μ {a}).toReal * cost a) ≤ ∑ t, (μ (F t)).toReal * bound t
  have he :
      (∑ t, ∑ a ∈ F t, (μ {a}).toReal * cost a) =
        ∑ a : FairProfile region cuts, (μ {a}).toReal * cost a :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  rw [← he]
  apply Finset.sum_le_sum
  intro t _
  by_cases hz : μ (F t) = 0
  · have ha (a : FairProfile region cuts) (h : a ∈ F t) : μ {a} = 0 :=
      le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr h)).trans_eq hz) bot_le
    have hs : (∑ a ∈ F t, (μ {a}).toReal * cost a) = 0 :=
      Finset.sum_eq_zero (fun a h => by rw [ha a h, ENNReal.toReal_zero, zero_mul])
    rw [hs,hz,ENNReal.toReal_zero,zero_mul]
  · have ht : μ (F t) ≠ ⊤ := measure_ne_top _ _
    have hmass (a : FairProfile region cuts) (ha : a ∈ F t) :
        (μ {a}).toReal = (μ (F t)).toReal * (μ[{a} | (F t : Set _)]).toReal := by
      rw [← ENNReal.toReal_mul, ProbabilityTheory.cond_apply' (measurableSet_singleton a)]
      have hsub : ({a} : Set (FairProfile region cuts)) ⊆ F t := Set.singleton_subset_iff.mpr ha
      rw [Set.inter_eq_right.mpr hsub, ← mul_assoc, ENNReal.mul_inv_cancel hz ht, one_mul]
    calc
      _ = (μ (F t)).toReal * ∑ a ∈ F t, (μ[{a} | (F t : Set _)]).toReal * cost a := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        rw [hmass a ha, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbound t hz) ENNReal.toReal_nonneg

end LorentzMirror.Retention
