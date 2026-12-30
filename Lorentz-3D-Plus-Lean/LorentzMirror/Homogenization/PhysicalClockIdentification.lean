import LorentzMirror.Homogenization.PhysicalClockScalingLimit
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical Topology ENNReal unitInterval

namespace LorentzMirror.Homogenization

variable {d : ℕ}

theorem expMeasure_integral_eq_density (s : ℝ) (hs : 0 < s) (f : ℝ → ℝ) :
    (∫ t, f t ∂expMeasure s) = ∫ t in Ioi 0, s * (Real.exp (-(s*t)) * f t) := by
  change (∫ t, f t ∂volume.withDensity (exponentialPDF s)) = _
  have hm : Measurable (exponentialPDF s) :=
    (measurable_exponentialPDFReal s).ennreal_ofReal
  have ht : ∀ᵐ x ∂(volume : Measure ℝ), exponentialPDF s x < ∞ :=
    ae_of_all _ fun x => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hm ht]
  rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  change (exponentialPDF s t).toReal • f t = _
  by_cases h : 0 ≤ t
  · rw [exponentialPDF_of_nonneg h,ENNReal.toReal_ofReal (by positivity),
      indicator_of_mem (show t ∈ Ici (0:ℝ) from h),smul_eq_mul]
    ring
  · rw [exponentialPDF_of_neg (lt_of_not_ge h),ENNReal.toReal_zero,zero_smul,
      indicator_of_notMem (show t ∉ Ici (0:ℝ) from h)]

/-- The two independent limiting physical clocks give the squared
resolvent when applied to a Gaussian Fourier mode at their total time. -/
theorem physical_exponentialPair_gaussian (s a : ℝ) (hs : 0 < s) (ha : 0 ≤ a) :
    (∫ q : ℝ × ℝ, Real.exp (-a*(q.1+q.2)) ∂(expMeasure s).prod (expMeasure s)) =
      (s/(s+a))^2 := by
  letI := isProbabilityMeasure_expMeasure hs
  have h (q : ℝ × ℝ) : Real.exp (-a*(q.1+q.2)) =
      Real.exp (-a*q.1)*Real.exp (-a*q.2) := by rw [mul_add,Real.exp_add]
  simp_rw [h]
  rw [integral_prod_mul (fun t => Real.exp (-a*t)) (fun t => Real.exp (-a*t)),
    expMeasure_integral_eq_density s hs,integral_const_mul]
  have he : (∫ t : ℝ in Ioi 0, Real.exp (-(s*t)) * Real.exp (-a*t)) = 1 / (s+a) := by
    simpa [one_mul] using exponential_clock_transform hs ha 1
  rw [he]
  ring

/-- Identification using the actual positive first-cut clock.
The stopped expectation input is the Fourier amplitude that
homogenization must supply. -/
theorem profile_eq_gaussian_of_physical_firstClock (hd : 0 < d) (p : ℝ)
    (he : environmentLaw d p (escapeEvent hd) ≠ 0)
    (f : ℝ → ℝ) (hf : Continuous f) (R : ℝ) (hR : ∀ t, ‖f t‖ ≤ R)
    (a : ℝ) (ha : 0 ≤ a) (A : ℝ)
    (hclock : ∀ s > (0 : ℝ), Tendsto (fun N : ℕ =>
      ∫ z, f ((scaledPhysicalClockReadout hd N z).2.2)
        ∂ProbabilityTheory.cond (cutSampleLaw d p (physicalWindowRate s N))
          (escapingCutRoot (root hd))) atTop (𝓝 (A * s/(s+a)))) :
    ∀ t ≥ 0, f t = A * Real.exp (-a*t) := by
  letI := escapeLaw_isProbability p hd he
  apply profile_eq_exponential_of_clock hf hR ha A
  intro n
  let s := (n:ℝ)+1
  have hs : 0 < s := by dsimp [s]; positivity
  letI := isProbabilityMeasure_expMeasure hs
  have hlim := physicalClock_scaled_integral_tendsto hd p he s hs
    (fun q => f q.2.2) (hf.measurable.comp (measurable_snd.comp measurable_snd))
    (fun _ => hf.comp continuous_snd) R (fun q => hR q.2.2)
  have hlimR : Tendsto (fun N : ℕ =>
      ∫ z, f ((scaledPhysicalClockReadout hd N z).2.2)
        ∂ProbabilityTheory.cond (cutSampleLaw d p (physicalWindowRate s N))
          (escapingCutRoot (root hd)))
      atTop (𝓝 (∫ t, f t ∂expMeasure s)) := by
    have halg : (∫ z : Environment d × (ℝ × ℝ), f z.2.2 ∂escapeExponentialLaw hd p s) =
        ∫ t, f t ∂expMeasure s := by
      rw [escapeExponentialLaw, integral_fun_snd (fun q : ℝ × ℝ => f q.2),
        integral_fun_snd f]
      simp
    simpa only [halg] using hlim
  have h := tendsto_nhds_unique hlimR (hclock s hs)
  rw [expMeasure_integral_eq_density s hs,integral_const_mul] at h
  change (∫ t in Ioi 0, Real.exp (-s*t) * f t) = A / (s+a)
  have hh : (∫ t in Ioi 0, Real.exp (-(s*t)) * f t) =
      ∫ t in Ioi 0, Real.exp (-s*t) * f t := by simp [neg_mul]
  rw [hh] at h
  apply (mul_left_cancel₀ hs.ne')
  rw [h]
  ring

end LorentzMirror.Homogenization
