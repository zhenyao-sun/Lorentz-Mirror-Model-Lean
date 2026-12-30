import LorentzMirror.Homogenization.TwoSourceEscapeConditioning
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Moments.Variance

open MeasureTheory Set
open scoped Classical ENNReal

namespace LorentzMirror.Homogenization

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]

private theorem abs_payoffPair_le_mul (z w : ℂ) :
    |payoffPair z w| ≤ ‖z‖ * ‖w‖ := by
  rw [payoffPair_eq_re]
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul]; simp)

private theorem payoffPair_sub_le_of_unit {z w z' w' : ℂ}
    (hz : ‖z‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) :
    payoffPair z w - payoffPair z' w' ≤ ‖z-z'‖ + ‖w-w'‖ := by
  have he : payoffPair z w - payoffPair z' w' =
      payoffPair z (w-w') + payoffPair (z-z') w' := by
    simp only [payoffPair,Complex.sub_re,Complex.sub_im]
    ring
  rw [he, add_comm ‖z-z'‖]
  refine add_le_add ?_ ?_
  · exact (le_abs_self _).trans ((abs_payoffPair_le_mul _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hz))
  · exact (le_abs_self _).trans ((abs_payoffPair_le_mul _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hw'))

/-- Transfer the two-source prediction inequality to a restricted
law, retaining coefficient one on the original covariance term.
Only the mass outside the restriction is charged. -/
theorem restrictedPredictionVariance_le
    (μ : Measure Ω) [IsFiniteMeasure μ] {H P : MeasurableSpace Ω}
    (hH : H ≤ m₀) (hP : P ≤ m₀) (A : Set Ω) (hA : MeasurableSet[m₀] A)
    (F G : Ω → ℂ) (hF : Measurable[m₀] F) (hG : Measurable[m₀] G)
    (hFb : ∀ s, ‖F s‖ ≤ 1) (hGb : ∀ s, ‖G s‖ ≤ 1)
    (hvariance : (∫ s, ‖μ[F | P] s-μ[F | H] s‖^2 ∂μ) ≤
      ∫ s, payoffPair (μ[F | H] s) (μ[G | H] s) - payoffPair (F s) (G s) ∂μ) :
    let ν := μ.restrict A
    (∫ s, ‖ν[F | P] s-ν[F | H] s‖^2 ∂ν) ≤
      (∫ s, payoffPair (ν[F | H] s) (ν[G | H] s) - payoffPair (F s) (G s) ∂ν) +
        22 * μ.real Aᶜ := by
  intro ν
  letI : MeasurableSpace Ω := m₀
  have hν : ν ≤ μ := Measure.restrict_le_self
  let ε := μ.real Aᶜ
  let U := μ[F | P]
  let V := μ[F | H]
  let W := μ[G | H]
  let U' := ν[F | P]
  let V' := ν[F | H]
  let W' := ν[G | H]
  have hUnit (ν₀ : @Measure Ω m₀) (m : MeasurableSpace Ω) {f : Ω → ℂ} (hf : ∀ s, ‖f s‖ ≤ 1) :
      ∀ᵐ s ∂ν₀, ‖ν₀[f | m] s‖ ≤ 1 :=
    ae_bdd_norm_condExp_of_ae_bdd_norm (ae_of_all _ hf)
  have hLp (ν₀ : @Measure Ω m₀) [IsFiniteMeasure ν₀] {f : Ω → ℂ}
      (hf : Measurable[m₀] f) (hb : ∀ s, ‖f s‖ ≤ 1) : MemLp f 2 ν₀ :=
    MemLp.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb)
  have hCondLp (ν₀ : @Measure Ω m₀) [IsFiniteMeasure ν₀] {m : MeasurableSpace Ω}
      {f : Ω → ℂ} (hf : Measurable[m₀] f) (hb : ∀ s, ‖f s‖ ≤ 1) :
      MemLp (ν₀[f | m]) 2 ν₀ := (hLp ν₀ hf hb).condExp one_le_two
  have hGap (m : MeasurableSpace Ω) (hm : m ≤ m₀) (f : Ω → ℂ)
      (hf : Measurable[m₀] f) (hb : ∀ s, ‖f s‖ ≤ 1) :
      (∫ s, ‖ν[f | m] s - μ[f | m] s‖ ∂ν) ≤ 2*ε :=
    @integral_condExp_restrict_sub_norm_le _ ℂ m₀ _ _ _ m hm μ _ A hA f hf.aestronglyMeasurable
      (ae_of_all _ hb)
  have hPredInt (ν₀ : @Measure Ω m₀) [IsFiniteMeasure ν₀] (m : MeasurableSpace Ω)
      {f : Ω → ℂ} (hf : Measurable[m₀] f) (hb : ∀ s, ‖f s‖ ≤ 1) :
      Integrable (ν₀[f | m]) ν₀ := (hCondLp ν₀ hf hb).integrable one_le_two
  have hUgap : Integrable (fun s => ‖U' s-U s‖) ν :=
    ((hPredInt ν P hF hFb).sub (hPredInt μ P hF hFb).restrict).norm
  have hVgap : Integrable (fun s => ‖V' s-V s‖) ν :=
    ((hPredInt ν H hF hFb).sub (hPredInt μ H hF hFb).restrict).norm
  have hWgap : Integrable (fun s => ‖W' s-W s‖) ν :=
    ((hPredInt ν H hG hGb).sub (hPredInt μ H hG hGb).restrict).norm
  let S (s : Ω) := ‖U s - V s‖^2
  let S' (s : Ω) := ‖U' s - V' s‖^2
  let Q (s : Ω) := payoffPair (V s) (W s) - payoffPair (F s) (G s)
  let Q' (s : Ω) := payoffPair (V' s) (W' s) - payoffPair (F s) (G s)
  have hS : Integrable S μ := by
    have hl : MemLp (fun s => U s-V s) 2 μ := (hCondLp μ (m := P) hF hFb).sub (hCondLp μ (m := H) hF hFb)
    exact (memLp_two_iff_integrable_sq_norm hl.aestronglyMeasurable).mp hl
  have hQ : Integrable Q μ := (integrable_payoffPair (hCondLp μ (m := H) hF hFb) (hCondLp μ (m := H) hG hGb)).sub
    (integrable_payoffPair (hLp μ hF hFb) (hLp μ hG hGb))
  have hQ' : Integrable Q' ν := (integrable_payoffPair (hCondLp ν (m := H) hF hFb) (hCondLp ν (m := H) hG hGb)).sub
    (integrable_payoffPair (hLp ν hF hFb) (hLp ν hG hGb))
  have hSpoint : ∀ᵐ s ∂ν, S' s ≤ S s+4*(‖U' s-U s‖+‖V' s-V s‖) := by
    filter_upwards [hUnit ν P hFb,hUnit ν H hFb,
      ae_restrict_of_ae (hUnit μ P hFb),ae_restrict_of_ae (hUnit μ H hFb)] with s hu' hv' hu hv
    have h₁ : ‖U s-V s‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    have h₂ : ‖U' s-V' s‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    have hd : ‖U' s-V' s‖ - ‖U s-V s‖ ≤ ‖U' s-U s‖+‖V' s-V s‖ := by
      have h₃ := norm_sub_norm_le (U' s-V' s) (U s-V s)
      rw [show (U' s-V' s)-(U s-V s) = (U' s-U s)-(V' s-V s) by abel] at h₃
      exact h₃.trans (norm_sub_le _ _)
    change ‖U' s-V' s‖^2 ≤ ‖U s-V s‖^2 + 4*(‖U' s-U s‖+‖V' s-V s‖)
    by_cases hle : ‖U' s-V' s‖ ≤ ‖U s-V s‖
    · exact (pow_le_pow_left₀ (norm_nonneg _) hle _).trans (le_add_of_nonneg_right (by positivity))
    · have hh := mul_le_mul (show ‖U' s-V' s‖ - ‖U s-V s‖ ≤ _ from hd)
        (show ‖U' s-V' s‖ + ‖U s-V s‖ ≤ 4 by linarith) (by positivity : 0 ≤ ‖U' s-V' s‖ + ‖U s-V s‖)
        (by positivity : 0 ≤ ‖U' s-U s‖ + ‖V' s-V s‖)
      nlinarith
  have hSest : (∫ s, S' s ∂ν) ≤ (∫ s, S s ∂μ) + 16*ε := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (hS.restrict.add ((hUgap.add hVgap).const_mul 4)) hSpoint).trans ?_
    change (∫ s, S s + 4 * (‖U' s-U s‖+‖V' s-V s‖) ∂ν) ≤ _
    have h₁ := integral_add hS.restrict ((hUgap.add hVgap).const_mul 4)
    have h₂ := integral_add hUgap hVgap
    simp only [Pi.add_apply] at h₁ h₂
    rw [h₁, integral_const_mul,h₂]
    have hSs := integral_mono_measure hν (ae_of_all _ fun s => sq_nonneg ‖U s - V s‖) hS
    have hUg := hGap P hP F hF hFb
    have hVg := hGap H hH F hF hFb
    change (∫ s, ‖U' s-U s‖ ∂ν) ≤ 2 * ε at hUg
    change (∫ s, ‖V' s-V s‖ ∂ν) ≤ 2 * ε at hVg
    linarith
  have hQrest : (∫ s, Q s ∂ν) ≤ (∫ s, Q' s ∂ν) + 4*ε := by
    have hp : ∀ᵐ s ∂ν, Q s ≤ Q' s + (‖V' s-V s‖+‖W' s-W s‖) := by
      filter_upwards [ae_restrict_of_ae (hUnit μ H hFb),hUnit ν H hGb] with s hv hw'
      have h := payoffPair_sub_le_of_unit (z := V s) (w := W s) (z' := V' s) (w' := W' s) hv hw'
      rw [norm_sub_rev (V s),norm_sub_rev (W s)] at h
      dsimp only [Q,Q']
      linarith
    refine (integral_mono_ae hQ.restrict (hQ'.add (hVgap.add hWgap)) hp).trans ?_
    change (∫ s, Q' s + (‖V' s-V s‖+‖W' s-W s‖) ∂ν) ≤ _
    have h₁ := integral_add hQ' (hVgap.add hWgap)
    have h₂ := integral_add hVgap hWgap
    simp only [Pi.add_apply] at h₁ h₂
    rw [h₁,h₂]
    have hVg := hGap H hH F hF hFb
    have hWg := hGap H hH G hG hGb
    change (∫ s, ‖V' s-V s‖ ∂ν) ≤ 2*ε at hVg
    change (∫ s, ‖W' s-W s‖ ∂ν) ≤ 2*ε at hWg
    linarith
  have hQout : (∫ s in Aᶜ, Q s ∂μ) ≤ 2*ε := by
    have hp : ∀ᵐ s ∂μ.restrict Aᶜ, Q s ≤ 2 := by
      filter_upwards [ae_restrict_of_ae (hUnit μ H hFb),ae_restrict_of_ae (hUnit μ H hGb)] with s hv hw
      have h₁ := (abs_payoffPair_le_mul (V s) (W s)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hv).trans hw)
      have h₂ := (abs_payoffPair_le_mul (F s) (G s)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (hFb s)).trans (hGb s))
      dsimp only [Q]
      linarith [le_abs_self (payoffPair (V s) (W s)),neg_abs_le (payoffPair (F s) (G s))]
    exact (integral_mono_ae hQ.restrict (integrable_const _) hp).trans_eq
      (by simp [ε,integral_const,smul_eq_mul,mul_comm,measureReal_def])
  have hQsum : (∫ s, Q s ∂μ) = (∫ s, Q s ∂ν) + ∫ s in Aᶜ, Q s ∂μ := by
    nth_rw 1 [← Measure.restrict_add_restrict_compl (μ := μ) hA]
    exact integral_add_measure hQ.restrict hQ.restrict
  change (∫ s, S' s ∂ν) ≤ (∫ s, Q' s ∂ν) + 22*ε
  change (∫ s, S s ∂μ) ≤ (∫ s, Q s ∂μ) at hvariance
  linarith

/-- Center the future predictor at the common limiting amplitude.
This bounds its L¹ error by the already checked conditional variance
and the graph predictor's L¹ error. -/
theorem centeredFuturePrediction_L1_le
    (μ : @Measure Ω m₀) [IsProbabilityMeasure μ] (P H : MeasurableSpace Ω)
    (F : Ω → ℂ) (hF : Measurable[m₀] F) (hF₁ : ∀ z, ‖F z‖ ≤ 1) (c : ℂ) :
    (∫ z, ‖μ[F | P] z-c‖ ∂μ) ≤
    Real.sqrt (∫ z, ‖μ[F | P] z-μ[F | H] z‖^2 ∂μ) +
      ∫ z, ‖μ[F | H] z-c‖ ∂μ := by
  letI : MeasurableSpace Ω := m₀
  let g (z : Ω) := ‖μ[F | P] z-μ[F | H] z‖
  have hLp : MemLp F 2 μ := MemLp.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ hF₁)
  have hg : MemLp g 2 μ := ((hLp.condExp (m := P) one_le_two).sub
    (hLp.condExp (m := H) one_le_two)).norm
  have hi : Integrable g μ := hg.integrable one_le_two
  have hj : Integrable (fun z => ‖μ[F | H] z-c‖) μ :=
    (integrable_condExp.sub (integrable_const c)).norm
  have hsq : (∫ z, g z ∂μ)^2 ≤ ∫ z, (g z)^2 ∂μ := by
    have h := ProbabilityTheory.variance_nonneg g μ
    rw [ProbabilityTheory.variance_eq_sub hg] at h
    exact sub_nonneg.mp h
  have hsqrt : (∫ z, g z ∂μ) ≤ Real.sqrt (∫ z, (g z)^2 ∂μ) :=
    (Real.le_sqrt (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => sq_nonneg _)).2 hsq
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hi.add hj) ?_).trans ?_
  · exact ae_of_all _ fun z => by
      change ‖μ[F | P] z-c‖ ≤ g z + ‖μ[F | H] z-c‖
      simpa only [g,sub_add_sub_cancel] using norm_add_le (μ[F | P] z-μ[F | H] z) (μ[F | H] z-c)
  · change (∫ z, g z + ‖μ[F | H] z-c‖ ∂μ) ≤ _
    rw [integral_add hi hj]
    exact add_le_add hsqrt le_rfl

end LorentzMirror.Homogenization
