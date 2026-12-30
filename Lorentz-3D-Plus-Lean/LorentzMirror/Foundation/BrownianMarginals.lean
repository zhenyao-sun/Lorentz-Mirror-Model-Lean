import LorentzMirror.Foundation.BrownianContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace LorentzMirror

namespace BrownianDyadic

noncomputable def floorIndex (n : ℕ) (t : ℝ≥0) : ℕ :=
  Nat.floor ((2 : ℝ)^n * t)

noncomputable def approximateTime (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  time n (floorIndex n t)

theorem approximateTime_mono (n : ℕ) : Monotone (approximateTime n) := by
  intro s t h
  unfold approximateTime time floorIndex
  gcongr

theorem tendsto_approximateTime (t : ℝ≥0) :
    Tendsto (fun n => approximateTime n t) atTop (𝓝 t) := by
  apply NNReal.tendsto_coe.1
  let u (n : ℕ) : ℝ := (2 : ℝ)^n
  have hu (n : ℕ) : 0 < u n := by dsimp [u]; positivity
  have h₁ (n : ℕ) : (approximateTime n t : ℝ) ≤ t := by
    change ((Nat.floor (u n * (t : ℝ)) : ℕ) : ℝ) * (u n)⁻¹ ≤ t
    rw [← div_eq_mul_inv, div_le_iff₀ (hu n), mul_comm (↑t : ℝ)]
    exact Nat.floor_le (mul_nonneg (hu n).le t.property)
  have h₂ (n : ℕ) : (t : ℝ) < (approximateTime n t : ℝ) + ((2 : ℝ)⁻¹)^n := by
    change (t : ℝ) < ((Nat.floor (u n * (t : ℝ)) : ℕ) : ℝ) * (u n)⁻¹ + _
    rw [inv_pow, ← div_eq_mul_inv]
    change (t : ℝ) < _ + (u n)⁻¹
    rw [← one_div, ← add_div, lt_div_iff₀ (hu n), mul_comm (↑t : ℝ)]
    exact Nat.lt_floor_add_one _
  have hlim : Tendsto (fun n : ℕ => (t : ℝ) - ((2 : ℝ)⁻¹)^n) atTop (𝓝 (t : ℝ)) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2 : ℝ)⁻¹ by norm_num) (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
    (fun n => by linarith [h₂ n]) h₁

/-- Standard scalar Gaussian laws depend weakly continuously on their variance. -/
theorem gaussianReal_zero_weak_continuous {v : ℕ → ℝ≥0} {V : ℝ≥0}
    (hv : Tendsto v atTop (𝓝 V)) :
    TendstoInDistribution
      (fun (n : ℕ) (x : ℝ) => Real.sqrt (v n : ℝ) * x) atTop
      (fun x : ℝ => Real.sqrt (V : ℝ) * x)
      (fun _ => gaussianReal 0 1) (gaussianReal 0 1) := by
  apply tendstoInDistribution_of_ae_tendsto (fun _ => (by fun_prop)) (by fun_prop)
  exact ae_of_all _ fun x => ((Real.continuous_sqrt.tendsto V).comp
    (NNReal.tendsto_coe.2 hv)).mul_const x

theorem gaussianReal_zero_map_sqrt (v : ℝ≥0) :
    (gaussianReal 0 1).map (fun x : ℝ => Real.sqrt (v : ℝ) * x) = gaussianReal 0 v := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact Subtype.ext (Real.sq_sqrt v.property)

/-- Under the constructed continuous law, every real-time increment has the
Gaussian marginal, with variance equal to the length of its time interval. -/
theorem continuousLaw_map_increment (s t : ℝ≥0) :
    continuousLaw.map (fun w => w t - w s) = gaussianReal 0 (nndist t s) := by
  let X (n : ℕ) (w : C(ℝ≥0, ℝ)) := w (approximateTime n t) - w (approximateTime n s)
  let v (n : ℕ) := nndist (approximateTime n t) (approximateTime n s)
  let V := nndist t s
  have hm (n : ℕ) : Measurable (X n) :=
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hlim : TendstoInDistribution X atTop (fun w => w t - w s)
      (fun _ => continuousLaw) continuousLaw := by
    refine tendstoInDistribution_of_ae_tendsto (fun n => (hm n).aemeasurable) (by fun_prop)
      (ae_of_all _ fun w => ?_)
    exact ((w.continuous.tendsto _).comp (tendsto_approximateTime t)).sub
      ((w.continuous.tendsto _).comp (tendsto_approximateTime s))
  have hv : Tendsto v atTop (𝓝 V) :=
    (tendsto_approximateTime t).nndist (tendsto_approximateTime s)
  have hGauss := gaussianReal_zero_weak_continuous hv
  have hlim' : TendstoInDistribution X atTop (fun x : ℝ => Real.sqrt (V : ℝ) * x)
      (fun _ => continuousLaw) (gaussianReal 0 1) := by
    refine ⟨fun n => (hm n).aemeasurable, hGauss.aemeasurable_limit, ?_⟩
    have he (n : ℕ) : continuousLaw.map (X n) =
        (gaussianReal 0 1).map (fun x : ℝ => Real.sqrt (v n : ℝ) * x) := by
      rw [gaussianReal_zero_map_sqrt]
      exact continuousLaw_map_dyadic_increment n (floorIndex n t) n (floorIndex n s)
    simpa only [← he] using hGauss.tendsto
  exact (tendstoInDistribution_unique X hlim hlim').trans (gaussianReal_zero_map_sqrt V)

end BrownianDyadic

end LorentzMirror
