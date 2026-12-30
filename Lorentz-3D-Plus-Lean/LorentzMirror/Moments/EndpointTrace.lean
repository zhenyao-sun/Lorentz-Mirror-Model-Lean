import LorentzMirror.Statements
import LorentzMirror.Moments.TraceTransfer

open Filter MeasureTheory
open scoped NNReal Topology

namespace LorentzMirror.Moments

variable {d : ℕ}

theorem scaledSecondMoment_eq_integral_path (p : ℝ) (hp : 0 ≤ p) (hd : 0 < d)
    {n : ℕ} (hn : n ≠ 0) :
    scaledSecondMoment p hd n =
      (∫ ω, ‖interpolatedPath p hd n ω 1‖ ^ 2 ∂escapeLaw p hd) / d := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hmesh (ω : Environment d) :
      interpolatedPath p hd n ω 1 =
        Real.sqrt (p / (n : ℝ)) • realSite (position ω hd n) := by
    simpa only [div_self hn'] using interpolatedPath_mesh p hd hn ω n
  unfold scaledSecondMoment
  simp_rw [hmesh, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (div_nonneg hp (by positivity : 0 ≤ (n : ℝ)))]
  rw [integral_const_mul]
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp

/-- The path-law limit transfers to the theorem's normalized second moment
as soon as the fixed-density superquadratic endpoint estimate is available. -/
theorem scaledSecondMoment_tendsto_of_path_moment (p : ℝ) (hp : 0 ≤ p) (hd : 0 < d)
    [IsProbabilityMeasure (escapeLaw p hd)] {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] (Y : A → Path d)
    (hYmeas : Measurable Y)
    (hpath : TendstoInDistribution (interpolatedPath p hd) atTop Y
      (fun _ => escapeLaw p hd) ν)
    {r C : ℝ} (hr : 2 < r) (hC : 0 ≤ C)
    (hi : ∀ n, Integrable (fun ω => ‖interpolatedPath p hd n ω 1‖ ^ r) (escapeLaw p hd))
    (hiY : Integrable (fun a => ‖Y a 1‖ ^ r) ν)
    (hb : ∀ n, (∫ ω, ‖interpolatedPath p hd n ω 1‖ ^ r ∂escapeLaw p hd) ≤ C)
    (hbY : (∫ a, ‖Y a 1‖ ^ r ∂ν) ≤ C) :
    Tendsto (scaledSecondMoment p hd) atTop (𝓝 ((∫ a, ‖Y a 1‖ ^ 2 ∂ν) / d)) := by
  have heval : Continuous (fun w : Path d => w 1) := continuous_eval_const 1
  have hdist := hpath.continuous_comp heval
  have hX (n : ℕ) : AEStronglyMeasurable
      (fun ω => interpolatedPath p hd n ω 1) (escapeLaw p hd) :=
    (heval.measurable.comp (measurable_interpolatedPath p hd n)).aestronglyMeasurable
  have hlimit : AEStronglyMeasurable (fun a => Y a 1) ν :=
    (heval.measurable.comp hYmeas).aestronglyMeasurable
  have hmoment := secondMoment_tendsto_of_distribution hdist hr hC hX hlimit hi hiY hb hbY
  refine (hmoment.div_const (d : ℝ)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (scaledSecondMoment_eq_integral_path p hp hd (Nat.ne_of_gt hn)).symm

end LorentzMirror.Moments
