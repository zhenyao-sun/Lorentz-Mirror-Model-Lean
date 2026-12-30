import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter MeasureTheory
open scoped Topology

namespace LorentzMirror.Moments

variable {Ω Ω' J E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {l : Filter J} {X : J → Ω → E} {Y : Ω' → E}

noncomputable section

private def clippedSquare (R : ℝ) : BoundedContinuousFunction E ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min (‖x‖ ^ 2) (R ^ 2), continuous_norm.pow 2 |>.min continuous_const⟩
    (R ^ 2) (fun x y => by
      change dist (min (‖x‖ ^ 2) (R ^ 2)) (min (‖y‖ ^ 2) (R ^ 2)) ≤ _
      rw [Real.dist_eq, abs_le]
      have hx : 0 ≤ min (‖x‖ ^ 2) (R ^ 2) := le_min (sq_nonneg ‖x‖) (sq_nonneg R)
      have hy : 0 ≤ min (‖y‖ ^ 2) (R ^ 2) := le_min (sq_nonneg ‖y‖) (sq_nonneg R)
      constructor <;> linarith [min_le_right (‖x‖ ^ 2) (R ^ 2), min_le_right (‖y‖ ^ 2) (R ^ 2)])

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_sq_le_one_add_rpow {r : ℝ} (hr : 2 < r) (v : E) :
    ‖v‖ ^ 2 ≤ 1 + ‖v‖ ^ r := by
  by_cases hx : 1 ≤ ‖v‖
  · rw [← Real.rpow_two]
    exact (Real.rpow_le_rpow_of_exponent_le hx hr.le).trans (by linarith)
  · have hy : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    exact hy.trans (by linarith [Real.rpow_nonneg (norm_nonneg v) r])

omit [MeasurableSpace E] [BorelSpace E] in
private theorem clip_error_le {r R : ℝ} (hr : 2 < r) (hR : 0 < R) (v : E) :
    0 ≤ ‖v‖ ^ 2 - clippedSquare R v ∧
      ‖v‖ ^ 2 - clippedSquare R v ≤ ‖v‖ ^ r / R ^ (r - 2) := by
  change 0 ≤ ‖v‖ ^ 2 - min (‖v‖ ^ 2) (R ^ 2) ∧
    ‖v‖ ^ 2 - min (‖v‖ ^ 2) (R ^ 2) ≤ ‖v‖ ^ r / R ^ (r - 2)
  refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
  by_cases hx : ‖v‖ ≤ R
  · have hsq : ‖v‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg v]
    rw [min_eq_left hsq, sub_self]
    exact div_nonneg (Real.rpow_nonneg (norm_nonneg v) r) (Real.rpow_nonneg hR.le _)
  · have hlt : R < ‖v‖ := lt_of_not_ge hx
    have hz : 0 < ‖v‖ := hR.trans hlt
    have hp := Real.rpow_le_rpow hR.le hlt.le (show 0 ≤ r - 2 by linarith)
    have hm := mul_le_mul_of_nonneg_left hp (sq_nonneg ‖v‖)
    have he : ‖v‖ ^ 2 * ‖v‖ ^ (r - 2) = ‖v‖ ^ r := by
      rw [← Real.rpow_two ‖v‖, ← Real.rpow_add hz,
        show 2 + (r - 2) = r by ring]
    rw [he] at hm
    have hm0 : 0 ≤ min (‖v‖ ^ 2) (R ^ 2) := le_min (sq_nonneg ‖v‖) (sq_nonneg R)
    refine (sub_le_self _ hm0).trans ?_
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hR _)).2 hm

omit [MeasurableSpace E] [BorelSpace E] in
private theorem expectation_clip_error {P : Type*} [MeasurableSpace P]
    (ρ : Measure P) [IsProbabilityMeasure ρ] {Z : P → E} {r R : ℝ}
    (hr : 2 < r) (hR : 0 < R) (hm : AEStronglyMeasurable Z ρ)
    (hi : Integrable (fun x => ‖Z x‖ ^ r) ρ) :
    |(∫ x, ‖Z x‖ ^ 2 ∂ρ) - ∫ x, clippedSquare R (Z x) ∂ρ| ≤
      (∫ x, ‖Z x‖ ^ r ∂ρ) / R ^ (r - 2) := by
  have hs : Integrable (fun x => ‖Z x‖ ^ 2) ρ := by
    refine ((integrable_const (1 : ℝ)).add hi).mono' (hm.norm.pow 2) ?_
    refine ae_of_all ρ fun x => ?_
    change ‖(‖Z x‖ ^ 2 : ℝ)‖ ≤ 1 + ‖Z x‖ ^ r
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖Z x‖)]
    exact norm_sq_le_one_add_rpow hr (Z x)
  have hmclip : AEStronglyMeasurable (fun x => clippedSquare R (Z x)) ρ :=
    (clippedSquare R).continuous.comp_aestronglyMeasurable hm
  have hiclip : Integrable (fun x => clippedSquare R (Z x)) ρ := by
    refine hs.mono' hmclip (ae_of_all ρ fun x => ?_)
    change ‖min (‖Z x‖ ^ 2) (R ^ 2)‖ ≤ ‖Z x‖ ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
    exact min_le_left _ _
  rw [← integral_sub hs hiclip, abs_of_nonneg]
  · rw [← integral_div]
    exact integral_mono (hs.sub hiclip) (hi.div_const _) (fun x => (clip_error_le hr hR (Z x)).2)
  · exact integral_nonneg fun x => (clip_error_le hr hR (Z x)).1

/-- A superquadratic moment bound transfers the second moment through weak
convergence. The limit moment is supplied on its own probability space. -/
theorem secondMoment_tendsto_of_distribution
    (hc : TendstoInDistribution X l Y (fun _ => μ) ν)
    {r C : ℝ} (hr : 2 < r) (hC : 0 ≤ C)
    (hmX : ∀ j, AEStronglyMeasurable (X j) μ) (hmY : AEStronglyMeasurable Y ν)
    (hiX : ∀ j, Integrable (fun ω => ‖X j ω‖ ^ r) μ)
    (hiY : Integrable (fun ω => ‖Y ω‖ ^ r) ν)
    (hX : ∀ j, (∫ ω, ‖X j ω‖ ^ r ∂μ) ≤ C)
    (hY : (∫ ω, ‖Y ω‖ ^ r ∂ν) ≤ C) :
    Tendsto (fun j => ∫ ω, ‖X j ω‖ ^ 2 ∂μ) l (𝓝 (∫ ω, ‖Y ω‖ ^ 2 ∂ν)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : 0 < r - 2 := by linarith
  have hpow : Tendsto (fun R : ℝ => C / R ^ (r - 2)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hp)).const_mul C
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using h
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hpow (ε / 3) (by positivity))
  let R := max 1 R₀
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htail : C / R ^ (r - 2) < ε / 3 := by
    have habs := hR₀ R (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC (Real.rpow_nonneg hR.le _))] at habs
    exact habs
  let f := clippedSquare (E := E) R
  have htest := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hc.forall_aemeasurable hc.aemeasurable_limit).1 hc f
  filter_upwards [Metric.tendsto_nhds.1 htest (ε / 3) (by positivity)] with j hj
  have hedX := (expectation_clip_error μ hr hR (hmX j) (hiX j)).trans
    (div_le_div_of_nonneg_right (hX j) (Real.rpow_nonneg hR.le _))
  have hedY := (expectation_clip_error ν hr hR hmY hiY).trans
    (div_le_div_of_nonneg_right hY (Real.rpow_nonneg hR.le _))
  simp only [Real.dist_eq] at hj ⊢
  let a := ∫ ω, ‖X j ω‖ ^ 2 ∂μ
  let b := ∫ ω, f (X j ω) ∂μ
  let c := ∫ ω, f (Y ω) ∂ν
  let z := ∫ ω, ‖Y ω‖ ^ 2 ∂ν
  change |a - z| < ε
  calc
    |a - z| ≤ |a - b| + |b - c| + |z - c| := by
      rw [show a - z = (a - b) + (b - c) + -(z - c) by ring]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; gcongr; exact abs_add_le _ _)
    _ < ε := by
      change |a - b| ≤ _ at hedX
      change |z - c| ≤ _ at hedY
      change |b - c| < _ at hj
      linarith

end
end LorentzMirror.Moments
