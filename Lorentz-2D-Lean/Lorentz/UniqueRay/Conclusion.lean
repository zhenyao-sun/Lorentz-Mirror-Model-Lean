module

public import Lorentz.UniqueRay.Approximation
public import Lorentz.UniqueRay.SecondMoment
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

namespace Lorentz.UniqueRay

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The final probability argument. A positive-measure good event rules
out late successes. The single- and two-radius bounds are required under
finite observations that put at least half their mass on the good event.
The estimates themselves must come from the stopped bridge construction. -/
theorem contradiction_of_local_two_radius
    (μ : Measure ParticleState) [IsFiniteMeasure μ]
    {G : Set ParticleState} (hG : MeasurableSet G) (hGpos : 0 < μ.real G)
    (B : ℕ → Set ParticleState) (hB : ∀ r, MeasurableSet (B r))
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hfinite : ∀ s ∈ G, ∃ R : ℕ, ∀ r ≥ R, s ∉ B r)
    (hestimates : ∀ A : Set ParticleState, LocalEvent A → 0 < μ.real A →
      1 / 2 ≤ (cond μ A).real G →
      ∃ R₀ : ℕ,
        (∀ r ≥ R₀, c / (r : ℝ) ≤ (cond μ A).real (B r)) ∧
        (∀ r ≥ R₀, (cond μ A).real (B r) ≤ C / (r : ℝ)) ∧
        (∀ r t, R₀ ≤ r → r < t →
          (cond μ A).real (B r ∩ B t) ≤ C / ((t : ℝ) * (min r (t - r) : ℕ)))) :
    False := by
  let lower := c ^ 2 / (20 * C)
  let δ := min (1 / 4 : ℝ) (lower / 2)
  have hlower : 0 < lower := by dsimp [lower]; positivity
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hquarter : δ ≤ 1 / 4 := min_le_left _ _
  have hsmall : δ < lower := by
    exact (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨A, hA, hApos, hhigh⟩ := exists_localEvent_high_density μ hG hGpos hδ (by linarith)
  let ν := cond μ A
  have hAne : μ A ≠ 0 := fun h ↦ by simp [Measure.real_def, h] at hApos
  let : IsProbabilityMeasure ν := cond_isProbabilityMeasure hAne
  have hν : ν.real G = μ.real (A ∩ G) / μ.real A := by
    rw [Measure.real_def, cond_apply hA.measurable, ENNReal.toReal_mul, ENNReal.toReal_inv]
    simp [Measure.real_def, div_eq_mul_inv, mul_comm]
  have hνG : 1 - δ < ν.real G := by
    rw [hν]
    exact (lt_div_iff₀ hApos).mpr hhigh
  obtain ⟨R₀, hlo, hhi, hpair⟩ := hestimates A hA hApos (by linarith)
  let occurs := ⋂ R : ℕ, ⋃ r ≥ R, B r
  have hlower_meas : ENNReal.ofReal lower ≤ ν occurs :=
    measure_infinitely_often_ge_of_two_radius hB R₀ hc hC hlo hhi hpair
  have hnot : occurs ⊆ Gᶜ := by
    intro s hs hGmem
    obtain ⟨R, hR⟩ := hfinite s hGmem
    have he := Set.mem_iInter.mp hs R
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp he
    obtain ⟨hrR, hb⟩ := Set.mem_iUnion.mp hr
    exact hR r hrR hb
  have hlow' : lower ≤ ν.real occurs := by
    rw [Measure.real_def, ← ENNReal.toReal_ofReal hlower.le]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hlower_meas
  have hu : ν.real occurs ≤ 1 - ν.real G := by
    have h := measureReal_mono (μ := ν) hnot
    simpa [measureReal_compl hG, probReal_univ] using h
  linarith

end Lorentz.UniqueRay
