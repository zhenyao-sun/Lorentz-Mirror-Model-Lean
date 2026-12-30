import LorentzMirror.Escape.Retention.AdaptiveFullRecordLaw
import LorentzMirror.Escape.Retention.ClippedFiniteProbeBound

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory LorentzMirror.Escape.Coefficient
open scoped Classical ENNReal ProbabilityTheory

variable {d : ℕ}

/-- A bound on the integrated next-probe payoff on each positive
full record bounds its total payoff on all previous successes.
The payoff may already average over the available starts of that
record. Null records have zero contribution. -/
theorem adaptiveMarkRecord_lintegral_le
    (p : ℝ) (choose : List (MarkedSite d) → Site d) (n : ℕ)
    (A : Set (MarkedEnvironment d))
    (hA : ∀ {η ξ}, adaptiveMarkRecord choose η n = adaptiveMarkRecord choose ξ n → (η ∈ A ↔ ξ ∈ A))
    (payoff : MarkedEnvironment d → ℝ≥0∞) (cap : ℝ≥0∞)
    (hcap : ∀ ξ ∈ A, let C := {η | adaptiveMarkRecord choose η n = adaptiveMarkRecord choose ξ n}
      markedEnvironmentLaw d p C ≠ 0 →
        (∫⁻ η, payoff η ∂((markedEnvironmentLaw d p)[|C])) ≤ cap) :
    (∫⁻ η in A, payoff η ∂(markedEnvironmentLaw d p)) ≤ markedEnvironmentLaw d p A * cap := by
  let μ := markedEnvironmentLaw d p
  haveI : IsProbabilityMeasure μ := by
    unfold μ markedEnvironmentLaw
    infer_instance
  let Record := {h : List (MarkedSite d) // ∃ ξ ∈ A, adaptiveMarkRecord choose ξ n = h}
  let cell (h : Record) := {η | adaptiveMarkRecord choose η n = h.val}
  have hcell (h : Record) : MeasurableSet (cell h) := by
    obtain ⟨ξ,_,hξ⟩ := h.property
    simpa only [cell,hξ] using adaptiveMarkRecord_fiber_measurable choose ξ n
  have hdis : Pairwise fun h g : Record => Disjoint (cell h) (cell g) := by
    intro h g hne
    exact Set.disjoint_left.mpr fun η hη gη => hne (Subtype.ext (hη.symm.trans gη))
  have hunion : ⋃ h, cell h = A := by
    ext η
    constructor
    · intro he
      obtain ⟨h,hh⟩ := Set.mem_iUnion.mp he
      obtain ⟨ξ,hξ,heq⟩ := h.property
      exact (hA (hh.trans heq.symm)).mpr hξ
    · intro hη
      exact Set.mem_iUnion.mpr ⟨⟨adaptiveMarkRecord choose η n,η,hη,rfl⟩,rfl⟩
  change (∫⁻ η in A, payoff η ∂μ) ≤ μ A * cap
  rw [← hunion,lintegral_iUnion hcell hdis,measure_iUnion hdis hcell,← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun h => ?_
  by_cases hz : μ (cell h) = 0
  · rw [Measure.restrict_eq_zero.mpr hz,hz,zero_mul,lintegral_zero_measure]
  · obtain ⟨ξ,hξ,he⟩ := h.property
    have hlocal : (∫⁻ η, payoff η ∂μ[|cell h]) ≤ cap := by
      have hpos : μ {η | adaptiveMarkRecord choose η n = adaptiveMarkRecord choose ξ n} ≠ 0 := by
        simpa only [he] using hz
      simpa only [he] using hcap ξ hξ hpos
    rw [ProbabilityTheory.cond,lintegral_smul_measure,smul_eq_mul] at hlocal
    calc
      (∫⁻ η in cell h, payoff η ∂μ) =
          μ (cell h) * ((μ (cell h))⁻¹ * ∫⁻ η in cell h, payoff η ∂μ) := by
        rw [← mul_assoc,ENNReal.mul_inv_cancel hz (measure_ne_top μ _),one_mul]
      _ ≤ μ (cell h) * cap := by gcongr

/-- The normalized next-probe mass under the full mark record is
the available-plane average in the finite physical estimate. -/
theorem adaptiveMarkRecord_availablePlaneAverage
    (p : ℝ) (choose : List (MarkedSite d) → Site d) (ξ : MarkedEnvironment d) (n : ℕ)
    (hpos : markedEnvironmentLaw d p
      {η | adaptiveMarkRecord choose η n = adaptiveMarkRecord choose ξ n} ≠ 0)
    {I ι : Type*} {B : ℕ} (available : Finset I)
    (links : ExteriorLinks ι d) (physical : ι → Site d)
    (start : I → Fin B × Fin B → ι × Port d) (horizon : ℕ) :
    let known := adaptiveMarkSites choose (adaptiveMarkRecord choose ξ n)
    ClippedUnionExterior.availablePlaneAverage available (fun j u =>
      (((markedEnvironmentLaw d p)[|{η | adaptiveMarkRecord choose η n =
        adaptiveMarkRecord choose ξ n}])
        {η | frozenProbeSurvives links physical (fun x => (η x).2) horizon (start j u)}).toReal) =
    ClippedUnionExterior.availablePlaneAverage available (fun j u =>
      (((environmentLaw d p)[|probePriorEvent known (known.restrict (fun x => (ξ x).2)) []])
        {ω | frozenProbeSurvives links physical ω horizon (start j u)}).toReal) := by
  intro known
  congr 1
  funext j u
  exact congrArg ENNReal.toReal
    (adaptiveMarkRecord_frozen_survival_probability p choose ξ n hpos links physical (start j u) horizon)

end LorentzMirror.Retention
