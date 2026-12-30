import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open MeasureTheory Set
open scoped BigOperators

namespace LorentzMirror.Moments

variable {I : Type*} [Fintype I]

noncomputable section

/-- Count eigenvalues strictly below a threshold, with multiplicities
given by the finite index type. -/
def lowCount (eigen : I → ℝ) (s : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => eigen i < s).card

/-- The weighted eigenvalue count allows a finite sum over random graphs. -/
def lowMass (weight eigen : I → ℝ) (s : ℝ) : ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i => eigen i < s), weight i

@[simp] theorem lowMass_one (eigen : I → ℝ) (s : ℝ) :
    lowMass (fun _ => 1) eigen s = (lowCount eigen s : ℝ) := by
  classical
  simp [lowMass, lowCount]

/-- A polynomial eigenvalue counting bound implies the corresponding
heat-trace estimate by integrating the counting function. This step is
deterministic, so it can also be applied to weighted finite samples. -/
theorem trace_le_of_lowMass (weight eigen : I → ℝ) (he : ∀ i, 0 ≤ eigen i)
    {α A t : ℝ} (hα : -1 < α) (ht : 0 < t)
    (hc : ∀ s > 0, lowMass weight eigen s ≤ A * s ^ α) :
    (∑ i, weight i * Real.exp (-(t * eigen i))) ≤
      A * Real.Gamma (α + 1) * (1 / t) ^ α := by
  classical
  let ρ := volume.restrict (Ioi (0 : ℝ))
  let f : ℝ → ℝ := fun s => t * Real.exp (-t * s)
  let fi (i : I) := (Ioi (eigen i)).indicator (fun s => weight i * f s)
  have ht' : -t < 0 := neg_lt_zero.mpr ht
  have hs (i : I) : Ioi (eigen i) ⊆ Ioi (0 : ℝ) :=
    fun _ h => lt_of_le_of_lt (he i) h
  have hexp (s : ℝ) : IntegrableOn (fun x : ℝ => Real.exp (-t * x)) (Ioi s) :=
    integrableOn_exp_mul_Ioi ht' s
  have hi (i : I) : Integrable (fi i) ρ :=
    (((hexp 0).const_mul t).const_mul (weight i)).indicator measurableSet_Ioi
  have hint (i : I) : (∫ s, fi i s ∂ρ) = weight i * Real.exp (-(t * eigen i)) := by
    rw [show fi i = (Ioi (eigen i)).indicator (fun s => weight i * f s) from rfl,
      integral_indicator measurableSet_Ioi]
    rw [show ρ.restrict (Ioi (eigen i)) = volume.restrict (Ioi (eigen i)) from
      Measure.restrict_restrict_of_subset (hs i)]
    dsimp [f]
    rw [integral_const_mul, integral_const_mul, integral_exp_mul_Ioi ht', neg_mul]
    have hne := ht.ne'
    field_simp
  have hgamma :
      (∫ s in Ioi (0 : ℝ), s ^ α * Real.exp (-(t * s))) =
        (1 / t) ^ (α + 1) * Real.Gamma (α + 1) := by
    simpa only [show α + 1 - 1 = α by ring] using
      Real.integral_rpow_mul_exp_neg_mul_Ioi (a := α + 1) (by linarith) ht
  have hγi : Integrable (fun s : ℝ => s ^ α * Real.exp (-(t * s))) ρ := by
    by_contra h
    have hh := integral_undef h
    change (∫ s in Ioi (0 : ℝ), s ^ α * Real.exp (-(t * s))) = 0 at hh
    rw [hgamma] at hh
    exact (ne_of_gt (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.Gamma_pos_of_pos (by linarith)))) hh
  calc
    _ = ∫ s, (∑ i, fi i s) ∂ρ := by rw [integral_finsetSum _ (fun i _ => hi i)]; simp only [hint]
    _ ≤ ∫ s, (A * t) * (s ^ α * Real.exp (-(t * s))) ∂ρ := by
      apply integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i)) (hγi.const_mul _)
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with s hs
      have heq : (∑ i, fi i s) = lowMass weight eigen s * f s := by
        unfold fi lowMass
        simp only [Set.indicator_apply, mem_Ioi]
        rw [← Finset.sum_filter (s := Finset.univ) (fun i => eigen i < s) (fun i => weight i * f s),
          Finset.sum_mul]
      rw [heq, show (A * t) * (s ^ α * Real.exp (-(t * s))) = A * s ^ α * f s by
        simp only [f, neg_mul]; ring]
      exact mul_le_mul_of_nonneg_right (hc s hs) (mul_nonneg ht.le (Real.exp_pos _).le)
    _ = _ := by
      rw [integral_const_mul]
      change (A * t) * (∫ s in Ioi (0 : ℝ), s ^ α * Real.exp (-(t * s))) = _
      rw [hgamma, Real.rpow_add (by positivity : 0 < 1 / t), Real.rpow_one]
      field_simp

theorem trace_le_of_lowCount (eigen : I → ℝ) (he : ∀ i, 0 ≤ eigen i)
    {α A t : ℝ} (hα : -1 < α) (ht : 0 < t)
    (hc : ∀ s > 0, (lowCount eigen s : ℝ) ≤ A * s ^ α) :
    (∑ i, Real.exp (-(t * eigen i))) ≤
      A * Real.Gamma (α + 1) * (1 / t) ^ α := by
  simpa using trace_le_of_lowMass (fun _ => 1) eigen he hα ht (by simpa using hc)

end

end LorentzMirror.Moments
