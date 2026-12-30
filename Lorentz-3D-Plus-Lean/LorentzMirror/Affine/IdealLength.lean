import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace LorentzMirror.Affine

/-- The kinetic edge length is p times one plus the number of failed
Bernoulli queries. -/
def kineticLength (p : I) (n : ℕ) : ℝ := (p : ℝ) * ((n : ℝ) + 1)

private theorem integral_geom_shift {p : I} (hp : p ≠ 0) (f : ℕ → ℝ)
    (hf : Integrable f (geometricMeasure p)) :
    (∫ n, f n ∂geometricMeasure p) =
      (p : ℝ) * f 0 + (1 - (p : ℝ)) * (∫ n, f (n+1) ∂geometricMeasure p) := by
  rw [integral_geometricMeasure' hp hf, integral_geometricMeasure hp]
  simp only [smul_eq_mul]
  have hs := (hasSum_integral_geometricMeasure hp hf).summable
  simp only [smul_eq_mul] at hs
  rw [hs.tsum_eq_zero_add]
  simp only [pow_zero,one_mul]
  rw [← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  rw [pow_succ]
  ring

private theorem integrable_geom_poly2 {p : I} (hp : 0 < (p : ℝ))
    (a b c : ℝ) :
    Integrable (fun n : ℕ => a * (n : ℝ)^2 + b * n + c) (geometricMeasure p) := by
  have h0 : p ≠ 0 := fun h => hp.ne' (congrArg Subtype.val h)
  let q : ℝ := 1 - (p : ℝ)
  have hq : 0 ≤ q := sub_nonneg.mpr p.property.2
  have hq1 : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq]; dsimp [q]; linarith
  rw [integrable_geometricMeasure_iff h0]
  have h₂ := (summable_pow_mul_geometric_of_norm_lt_one 2 hq1).mul_left (|a| * (p : ℝ))
  have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 hq1).mul_left (|b| * (p : ℝ))
  have h₀ := (summable_pow_mul_geometric_of_norm_lt_one 0 hq1).mul_left (|c| * (p : ℝ))
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (mul_nonneg (pow_nonneg hq n) hp.le) (norm_nonneg _))
    ?_ ((h₂.add h₁).add h₀)
  intro n
  have hnorm : ‖a * (n : ℝ)^2 + b * n + c‖ ≤ |a| * (n : ℝ)^2 + |b| * n + |c| := by
    have h := (norm_add_le (a * (n : ℝ)^2 + b * n) c).trans
      (add_le_add_left (norm_add_le (a * (n : ℝ)^2) (b * n)) ‖c‖)
    simpa [norm_mul, norm_pow,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))] using h
  have h := mul_le_mul_of_nonneg_left hnorm (mul_nonneg (pow_nonneg hq n) hp.le)
  change (q^n * (p : ℝ)) * _ ≤ _
  refine h.trans_eq ?_
  ring

theorem kineticLength_integrable {p : I} (hp : 0 < (p : ℝ)) :
    Integrable (kineticLength p) (geometricMeasure p) := by
  convert integrable_geom_poly2 hp 0 (p : ℝ) p using 1
  funext n
  unfold kineticLength
  ring

theorem kineticLength_sq_integrable {p : I} (hp : 0 < (p : ℝ)) :
    Integrable (fun n => (kineticLength p n)^2) (geometricMeasure p) := by
  convert integrable_geom_poly2 hp ((p : ℝ)^2) (2 * (p : ℝ)^2) ((p : ℝ)^2) using 1
  funext n
  unfold kineticLength
  ring

/-- The first kinetic-length moment is one for every positive p. -/
theorem kineticLength_mean {p : I} (hp : 0 < (p : ℝ)) :
    (∫ n, kineticLength p n ∂geometricMeasure p) = 1 := by
  have h0 : p ≠ 0 := fun h => hp.ne' (congrArg Subtype.val h)
  have hs := integral_geom_shift h0 (kineticLength p) (kineticLength_integrable hp)
  have h : (fun n => kineticLength p (n+1)) = fun n => kineticLength p n + (p : ℝ) := by
    funext n
    simp only [kineticLength,Nat.cast_add,Nat.cast_one]
    ring
  rw [h,integral_add (kineticLength_integrable hp) (integrable_const _),integral_const] at hs
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hs
  have hzero : kineticLength p 0 = (p : ℝ) := by simp [kineticLength]
  rw [hzero] at hs
  have he : (p : ℝ) * ((∫ n, kineticLength p n ∂geometricMeasure p) - 1) = 0 := by
    nlinarith only [hs]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hp.ne')

/-- The second kinetic-length moment is exactly 2-p. -/
theorem kineticLength_second {p : I} (hp : 0 < (p : ℝ)) :
    (∫ n, (kineticLength p n)^2 ∂geometricMeasure p) = 2 - (p : ℝ) := by
  have h0 : p ≠ 0 := fun h => hp.ne' (congrArg Subtype.val h)
  have hs := integral_geom_shift h0 (fun n => (kineticLength p n)^2) (kineticLength_sq_integrable hp)
  have h : (fun n => (kineticLength p (n+1))^2) =
      fun n => (kineticLength p n)^2 + 2 * (p : ℝ) * kineticLength p n + (p : ℝ)^2 := by
    funext n
    simp only [kineticLength,Nat.cast_add,Nat.cast_one]
    ring
  have hw := (kineticLength_integrable hp).const_mul (2 * (p : ℝ))
  have hinner := integral_add (kineticLength_sq_integrable hp) hw
  have houter : (∫ n, (kineticLength p n)^2 + 2 * (p : ℝ) * kineticLength p n + (p : ℝ)^2 ∂geometricMeasure p) =
      (∫ n, (kineticLength p n)^2 + 2 * (p : ℝ) * kineticLength p n ∂geometricMeasure p) +
        (∫ _ : ℕ, (p : ℝ)^2 ∂geometricMeasure p) :=
    integral_add ((kineticLength_sq_integrable hp).add hw) (integrable_const _)
  rw [h,houter,hinner,integral_const_mul,kineticLength_mean hp,integral_const] at hs
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,mul_one] at hs
  rw [show kineticLength p 0 = (p : ℝ) from by simp [kineticLength]] at hs
  -- Isolate the expectation by moving its reset contribution to the left.
  have he : (p : ℝ) * ((∫ n, (kineticLength p n)^2 ∂geometricMeasure p) - (2 - (p : ℝ))) = 0 := by
    nlinarith only [hs]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hp.ne')

end LorentzMirror.Affine
