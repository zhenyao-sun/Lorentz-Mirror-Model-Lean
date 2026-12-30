import LorentzMirror.Homogenization.JointStoppedCylinder
import LorentzMirror.Homogenization.ExitVariational

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace LorentzMirror.Homogenization

/-- Changing a bounded cylinder payoff only on an exceptional event
costs its mass times twice the payoff bound. This applies jointly to
the assigned trace and the two independently sampled walk traces. -/
theorem abs_integral_sub_le_of_eq_off_event
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    {E : Set Ω} (hE : MeasurableSet E) {C : ℝ}
    (hfb : ∀ᵐ ω ∂μ, |f ω| ≤ C) (hgb : ∀ᵐ ω ∂μ, |g ω| ≤ C)
    (heq : ∀ᵐ ω ∂μ, ω ∉ E → f ω = g ω) :
    |(∫ ω, f ω ∂μ) - ∫ ω, g ω ∂μ| ≤ (2 * C) * (μ E).toReal := by
  rw [← integral_sub hf hg, ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hi : Integrable (E.indicator (fun _ : Ω => 2 * C)) μ :=
    (integrable_const _).indicator hE
  have hh : (∫ ω, ‖f ω - g ω‖ ∂μ) ≤ ∫ ω, E.indicator (fun _ : Ω => 2 * C) ω ∂μ := by
    apply integral_mono_ae (hf.sub hg).norm hi
    filter_upwards [hfb,hgb,heq] with ω h₁ h₂ h₃
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith)
    · rw [Set.indicator_of_notMem hω, Pi.sub_apply, h₃ hω, sub_self, norm_zero]
  refine hh.trans_eq ?_
  rw [integral_indicator hE, integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]

/-- Passing a truncated scalar observable to its limit and then removing
the truncation. The losses are allowed to be merely eventual in volume. -/
theorem scalar_tendsto_of_truncation {ι : Type*} {l : Filter ι}
    (F : ι → ℝ) (Fₙ : ℕ → ι → ℝ) (v : ℝ) (vₙ e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0))
    (hfinite : ∀ M, Tendsto (Fₙ M) l (𝓝 (vₙ M)))
    (happrox : ∀ M, ∀ᶠ n in l, |F n - Fₙ M n| ≤ e M)
    (hlimit : ∀ M, |vₙ M - v| ≤ e M) :
    Tendsto F l (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := (he.eventually_lt_const (by linarith : 0 < ε / 3)).exists
  filter_upwards [(Metric.tendsto_nhds.mp (hfinite M)) (ε / 3) (by positivity), happrox M]
    with n h₁ h₂
  rw [Real.dist_eq] at h₁ ⊢
  have h₃ := hlimit M
  calc
    |F n - v| = |(F n - Fₙ M n) + (Fₙ M n - vₙ M) + (vₙ M - v)| := by ring_nf
    _ ≤ |F n - Fₙ M n| + |Fₙ M n - vₙ M| + |vₙ M - v| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε := by linarith

/-- The finite path-tail loss from the cell-root count vanishes on
removing the number-of-jumps cutoff. -/
theorem jumpTailBound_tendsto_zero (C : ℝ) :
    Tendsto (fun M : ℕ => C / ((M : ℝ) + 1)) atTop (𝓝 0) := by
  have ht : Tendsto (fun M : ℕ => (M : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
    (tendsto_inv_atTop_zero.comp ht).const_mul C

/-- Conditional normalization at a positive limiting source
probability can be performed after the annealed cylinder limits. -/
theorem conditionalScalar_tendsto {ι : Type*} {l : Filter ι}
    (f mass : ι → ℝ) {v m : ℝ} (h : Tendsto f l (𝓝 v))
    (hm : Tendsto mass l (𝓝 m)) (hpos : 0 < m) :
    Tendsto (fun i => f i / mass i) l (𝓝 (v / m)) :=
  h.div hm hpos.ne'

end LorentzMirror.Homogenization
