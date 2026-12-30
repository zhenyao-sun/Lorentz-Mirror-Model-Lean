import LorentzMirror.Homogenization.SpatialAnchorSummationByParts
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory Set
open scoped Classical NNReal Topology

namespace LorentzMirror.Homogenization

/-- The actual backward difference of a Lipschitz spatial test
converges in mean on each finite window to its directional derivative.
The direction includes the elementary physical width. -/
theorem spatialBackwardDifference_L1 {d : ℕ} (τ : Measure (Space d)) [IsFiniteMeasure τ]
    (ψ D : Space d → ℂ) (hD : Measurable D) {C : ℝ≥0} (hψ : LipschitzWith C ψ)
    (v : Space d) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (hderiv : ∀ x, HasDerivAt (fun t : ℝ => ψ (x - t • v)) (D x) 0)
    (M : ℝ) (hM : ∀ x, ‖D x‖ ≤ M) :
    Tendsto (fun n => ∫ x, ‖(ψ (x - ε n • v) - ψ x) / (ε n : ℂ) - D x‖ ∂τ)
      atTop (𝓝 0) := by
  let Q (n : ℕ) (x : Space d) := (ψ (x - ε n • v) - ψ x) / (ε n : ℂ)
  have hne : Tendsto ε atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hlim,Eventually.of_forall fun n => by simpa using (hε n).ne'⟩
  have hQ (n : ℕ) : Measurable (Q n) :=
    ((hψ.continuous.measurable.comp (measurable_id.sub_const _)).sub hψ.continuous.measurable).div_const _
  have hbound (n : ℕ) (x : Space d) : ‖Q n x‖ ≤ (C : ℝ) * ‖v‖ := by
    have hh := hψ.dist_le_mul (x - ε n • v) x
    have hd : dist (x - ε n • v) x = ε n * ‖v‖ := by
      rw [dist_eq_norm,show x - ε n • v - x = -(ε n • v) by abel,norm_neg,norm_smul,
        Real.norm_of_nonneg (hε n).le]
    rw [hd] at hh
    change ‖(ψ (x - ε n • v) - ψ x) / (ε n : ℂ)‖ ≤ _
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (hε n).le,div_le_iff₀ (hε n)]
    rw [dist_eq_norm] at hh
    exact hh.trans_eq (by ring)
  have hconv (x : Space d) : Tendsto (fun n => Q n x) atTop (𝓝 (D x)) := by
    refine ((hderiv x).tendsto_slope_zero.comp hne).congr fun n => ?_
    simp [Q,Complex.real_smul,div_eq_inv_mul]
  change Tendsto (fun n => ∫ x, ‖Q n x - D x‖ ∂τ) atTop (𝓝 0)
  have hh : (∫ _x : Space d, (0 : ℝ) ∂τ) = 0 := by simp
  rw [← hh]
  apply tendsto_integral_of_dominated_convergence (fun _ => (C : ℝ) * ‖v‖ + M)
  · exact fun n => ((hQ n).sub hD).norm.aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add (hbound n x) (hM x))
  · exact Eventually.of_forall fun x => by simpa using ((hconv x).sub (tendsto_const_nhds (x := D x))).norm

end LorentzMirror.Homogenization
