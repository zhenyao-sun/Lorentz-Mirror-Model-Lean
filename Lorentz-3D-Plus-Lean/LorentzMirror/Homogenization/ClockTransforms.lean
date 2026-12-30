import LorentzMirror.Homogenization.ClockUniqueness
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Set

namespace LorentzMirror.Homogenization

/-- The first exponential clock gives the resolvent of a Gaussian Fourier
mode. The factor `A` allows a bounded test of the past. -/
theorem exponential_clock_transform {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (A : ℝ) :
    (∫ t : ℝ in Ioi 0, Real.exp (-s * t) * (A * Real.exp (-a * t))) =
      A / (s + a) := by
  have hneg : -(s + a) < 0 := by linarith
  calc
    _ = ∫ t : ℝ in Ioi 0, A * Real.exp (-(s + a) * t) := by
      apply integral_congr_ae
      apply ae_of_all
      intro t
      change Real.exp (-s * t) * (A * Real.exp (-a * t)) =
        A * Real.exp (-(s + a) * t)
      have he : -s * t + -a * t = -(s + a) * t := by ring
      rw [mul_left_comm (Real.exp (-s * t)) A, ← Real.exp_add, he]
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi hneg]
      simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, ← mul_div_assoc, mul_one]

/-- A bounded continuous time profile with the stopped Gaussian transforms
has the Gaussian value at every physical time. The same statement with a
past-test amplitude identifies a conditional Fourier mode. -/
theorem profile_eq_exponential_of_clock {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ t, ‖f t‖ ≤ M)
    {a : ℝ} (ha : 0 ≤ a) (A : ℝ)
    (hclock : ∀ n : ℕ,
      (∫ t : ℝ in Ioi 0, Real.exp (-((n : ℝ) + 1) * t) * f t) =
        A / ((n : ℝ) + 1 + a)) :
    ∀ t ≥ 0, f t = A * Real.exp (-a * t) := by
  let g (t : ℝ) := A * Real.exp (-a * max t 0)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hbound (t : ℝ) : ‖f t - g t‖ ≤ M + ‖A‖ := by
    apply (norm_sub_le _ _).trans
    apply add_le_add (hM t)
    have hle : Real.exp (-a * max t 0) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (le_max_right _ _))
    change ‖A * Real.exp (-a * max t 0)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hle (norm_nonneg A)
  have hm (n : ℕ) : (∫ t : ℝ in Ioi 0,
      Real.exp (-((n : ℝ) + 1) * t) * (f t - g t)) = 0 := by
    let s := (n : ℝ) + 1
    have hs : 0 < s := by dsimp [s]; positivity
    let μ := volume.restrict (Ioi (0 : ℝ))
    have he : Integrable (fun t => Real.exp (-s * t)) μ :=
      integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0
    have hi₁ : Integrable (fun t => Real.exp (-s * t) * f t) μ := by
      simpa only [mul_comm] using he.bdd_mul hf.measurable.aestronglyMeasurable (ae_of_all μ hM)
    have hi₂ : Integrable (fun t => Real.exp (-s * t) * g t) μ := by
      have hh (t : ℝ) : ‖g t‖ ≤ ‖A‖ := by
        have ht : Real.exp (-a * max t 0) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (le_max_right _ _))
        change ‖A * Real.exp (-a * max t 0)‖ ≤ _
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (norm_nonneg A)
      simpa only [mul_comm] using he.bdd_mul hg.measurable.aestronglyMeasurable (ae_of_all μ hh)
    have hsecond : (∫ t, Real.exp (-s * t) * g t ∂μ) = A / (s + a) := by
      rw [← exponential_clock_transform hs ha A]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      change Real.exp (-s * t) * (A * Real.exp (-a * max t 0)) = _
      rw [max_eq_left (le_of_lt ht)]
    simp only [mul_sub]
    rw [integral_sub hi₁ hi₂, hclock n, hsecond]
    exact sub_self _
  intro t ht
  have he := clockLaplace_unique (hf.sub hg) hbound hm t ht
  exact (sub_eq_zero.mp he).trans (by simp [g, max_eq_left ht])

end LorentzMirror.Homogenization
