import LorentzMirror.Escape.Retention.ClippedFiniteProbeBound

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ProbabilityTheory

variable {d : ℕ} {ι : Type*}

/-- A killed physical replay stays dead. Thus a bound at a
smaller, block-aligned clock also controls survival at the
original deterministic decision cutoff. -/
theorem frozenProbeSurvives_mono_horizon (L : ExteriorLinks ι d) (physical : ι → Site d)
    (ω : Environment d) {m n : ℕ} (hmn : m ≤ n) (x : ι × Port d) :
    frozenProbeSurvives L physical ω n x → frozenProbeSurvives L physical ω m x := by
  intro h hn
  have hnone (r : ℕ) : (frozenProbeStep L physical ω)^[r] none = none := by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply',ih]; rfl
  have he : n = n-m+m := by omega
  apply h
  rw [he,Function.iterate_add_apply,hn,hnone]

/-- The same monotonicity holds for real conditional probabilities
with the exterior and earlier record already accounted for. -/
theorem conditionalFrozenProbeSurvival_mono_horizon
    (L : ExteriorLinks ι d) (physical : ι → Site d) {p : ℝ}
    (known : Finset (Site d)) (record : known → Matching d)
    (hpos : environmentLaw d p (probePriorEvent known record []) ≠ 0)
    {m n : ℕ} (hmn : m ≤ n) (x : ι × Port d) :
    (((environmentLaw d p)[|probePriorEvent known record []])
      {ω | frozenProbeSurvives L physical ω n x}).toReal ≤
    (((environmentLaw d p)[|probePriorEvent known record []])
      {ω | frozenProbeSurvives L physical ω m x}).toReal := by
  haveI := cond_isProbabilityMeasure hpos
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun ω h => frozenProbeSurvives_mono_horizon L physical ω hmn x h)

end LorentzMirror.Retention
