import LorentzMirror.Moments.Sampling
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval

namespace LorentzMirror.Moments

noncomputable section

variable {R E : Type*} [Fintype R] [Fintype E]

def independentBernoulli (R : Type*) [Fintype R] (rate : I) : Measure (R → Bool) :=
  Measure.pi fun _ => bernoulliMeasure true false rate

instance (rate : I) : IsProbabilityMeasure (independentBernoulli R rate) := by
  unfold independentBernoulli
  infer_instance

def groundingWeight (rate : I) (flag : Bool) : ℝ :=
  if flag then 1 - (rate : ℝ)⁻¹ else 1

private theorem integral_one_flag (rate : I) (i : R) (f : Bool → ℝ) :
    (∫ c, f (c i) ∂independentBernoulli R rate) =
      (rate : ℝ) * f true + (1 - (rate : ℝ)) * f false := by
  classical
  have hm : Measurable (fun c : R → Bool => c i) := measurable_pi_apply i
  rw [← integral_map hm.aemeasurable (f := f)
    (measurable_of_countable f).aestronglyMeasurable, independentBernoulli, Measure.pi_map_eval]
  simp only [measure_univ, Finset.prod_const_one, one_smul, integral_bernoulliMeasure, smul_eq_mul]

theorem groundingWeight_mean_zero (rate : I) (hr : 0 < (rate : ℝ)) (i : R) :
    (∫ c, groundingWeight rate (c i) ∂independentBernoulli R rate) = 0 := by
  rw [integral_one_flag]
  simp [groundingWeight, mul_sub, mul_inv_cancel₀ hr.ne']

theorem groundingWeight_second_moment (rate : I) (hr : 0 < (rate : ℝ)) (i : R) :
    (∫ c, (groundingWeight rate (c i)) ^ 2 ∂independentBernoulli R rate) =
      (1 - (rate : ℝ)) / (rate : ℝ) := by
  have h := integral_one_flag rate i (fun b => groundingWeight rate b ^ 2)
  change (∫ c, groundingWeight rate (c i) ^ 2 ∂independentBernoulli R rate) = _
  rw [h]
  simp [groundingWeight]
  field_simp [hr.ne']
  ring

open Classical in
theorem groundingWeight_cross (rate : I) (hr : 0 < (rate : ℝ)) (i j : R) :
    (∫ c, groundingWeight rate (c i) * groundingWeight rate (c j) ∂independentBernoulli R rate) =
      if i = j then (1 - (rate : ℝ)) / (rate : ℝ) else 0 := by
  classical
  by_cases h : i = j
  · subst j
    simpa [pow_two] using groundingWeight_second_moment rate hr i
  · have hi : iIndepFun (fun i (c : R → Bool) => c i) (independentBernoulli R rate) :=
      iIndepFun_pi (fun _ => measurable_id.aemeasurable)
    have hm : Measurable (groundingWeight rate) := measurable_of_countable _
    have hind := (hi.indepFun h).comp hm hm
    have hzero := hind.integral_fun_mul_eq_mul_integral
      ((hm.comp (measurable_pi_apply i)).aestronglyMeasurable)
      ((hm.comp (measurable_pi_apply j)).aestronglyMeasurable)
    simp only [Function.comp_apply, groundingWeight_mean_zero rate hr, mul_zero] at hzero
    simpa [h] using hzero

private theorem integrable_on_flags (rate : I) (f : (R → Bool) → ℝ) :
    Integrable f (independentBernoulli R rate) :=
  (SimpleFunc.ofFinite f).integrable_of_isFiniteMeasure

/-- The centered grounding coefficients act on vectors fixed before the
cut flags are read. No independence of any post-cut representer is used.
The exact variance is `(1-rate)/rate` times the sum of squared vector norms. -/
theorem fixed_representers_grounding_variance (rate : I) (hr : 0 < (rate : ℝ))
    (v : R → E → ℝ) :
    (∫ c, ∑ e, (∑ i, groundingWeight rate (c i) * v i e) ^ 2
      ∂independentBernoulli R rate) =
    ((1 - (rate : ℝ)) / (rate : ℝ)) * ∑ i, ∑ e, (v i e) ^ 2 := by
  classical
  let w (c : R → Bool) (i : R) := groundingWeight rate (c i)
  let K : ℝ := (1 - (rate : ℝ)) / (rate : ℝ)
  have hcoord (e : E) :
      (∫ c, (∑ i, w c i * v i e) ^ 2 ∂independentBernoulli R rate) =
        K * ∑ i, (v i e) ^ 2 := by
    have hpleft (c : R → Bool) :
        (∑ i, w c i * v i e) ^ 2 = ∑ i, ∑ j, (w c i * v i e) * (w c j * v j e) := by
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    simp_rw [hpleft]
    rw [integral_finsetSum _ (fun _ _ => integrable_on_flags rate _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun _ _ => integrable_on_flags rate _)]
    have hpair (j : R) :
        (∫ c, (w c i * v i e) * (w c j * v j e) ∂independentBernoulli R rate) =
          (v i e * v j e) * (if i = j then K else 0) := by
      simp_rw [show ∀ c, (w c i * v i e) * (w c j * v j e) =
        (v i e * v j e) * (w c i * w c j) by intro c; ring]
      rw [integral_const_mul]
      exact congrArg (fun z => (v i e * v j e) * z) (groundingWeight_cross rate hr i j)
    simp_rw [hpair, mul_ite, mul_zero]
    rw [Finset.sum_eq_single i]
    · simp only [ite_true]
      ring
    · intro j _ h
      simp [Ne.symm h]
    · simp
  change (∫ c, ∑ e, (∑ i, w c i * v i e) ^ 2 ∂independentBernoulli R rate) = _
  rw [integral_finsetSum _ (fun _ _ => integrable_on_flags rate _)]
  simp only [hcoord, ← Finset.mul_sum]
  rw [Finset.sum_comm]

end

end LorentzMirror.Moments
