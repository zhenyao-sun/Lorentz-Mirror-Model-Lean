import LorentzMirror.Homogenization.SpatialDepartureShiftPairing
import LorentzMirror.Homogenization.RefinedDeparturePairing

open Filter MeasureTheory Set
open scoped Classical ENNReal NNReal Topology unitInterval BigOperators

namespace LorentzMirror.Homogenization

/-- Shifting a bounded slot field by one vanishing spatial mesh offset
commutes with testing by an interior Lipschitz test. -/
theorem spatialShiftIntegral_bound {d : ℕ} (S : Set (Space d)) (hS : MeasurableSet S)
    (hfin : volume S ≠ ⊤) (ψ F : Space d → ℂ) {C : ℝ≥0} (hψ : LipschitzWith C ψ)
    (Mψ : ℝ) (hψb : ∀ x, ‖ψ x‖ ≤ Mψ) (hF : Measurable F) (K : ℝ) (hK : ∀ x, ‖F x‖ ≤ K) (t : Space d)
    (hψ0 : ∀ x ∉ S, ψ x = 0) (hψt : ∀ x ∉ S, ψ (x-t) = 0) :
    let τ := (volume : Measure (Space d)).restrict S
    ‖(∫ x, ψ x * F (x+t) ∂τ) - ∫ x, ψ x * F x ∂τ‖ ≤
      ((C : ℝ) * ‖t‖ * K) * τ.real univ := by
  intro τ
  let _ : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr hfin
  let A (x : Space d) := ψ x * F (x+t)
  let B (x : Space d) := ψ (x-t) * F x
  let D (x : Space d) := ψ x * F x
  have hv (f : Space d → ℂ) (hf : ∀ x ∉ S, f x = 0) :
      (∫ x, f x ∂τ) = ∫ x, f x := by
    rw [← integral_indicator hS]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by by_cases hx : x ∈ S <;> simp [hx,hf]
  have ht : (∫ x, A x ∂τ) = ∫ x, B x ∂τ := by
    rw [hv A (by intro x hx; simp [A,hψ0 x hx]),hv B (by intro x hx; simp [B,hψt x hx])]
    rw [← integral_add_right_eq_self B t (μ := volume)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp [A,B,add_sub_cancel_right])
  change ‖(∫ x, A x ∂τ) - ∫ x, D x ∂τ‖ ≤ _
  rw [ht]
  let H (x : Space d) := (ψ (x-t) - ψ x) * F x
  have hH (x : Space d) : ‖H x‖ ≤ (C : ℝ) * ‖t‖ * K := by
    have ht' : dist (x-t) x = ‖t‖ := by rw [dist_eq_norm,show x-t-x = -t by abel,norm_neg]
    have h' := hψ.dist_le_mul (x-t) x
    rw [dist_eq_norm,ht'] at h'
    change ‖(ψ (x-t) - ψ x) * F x‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul h' (hK x) (norm_nonneg _) (by positivity)
  have hi : Integrable H τ :=
    Integrable.of_bound ((hψ.continuous.measurable.comp (measurable_id.sub_const _)).sub
      hψ.continuous.measurable |>.mul hF).aestronglyMeasurable _ (Eventually.of_forall hH)
  have hD : Integrable D τ := by
    have hP : Integrable ψ τ := Integrable.of_bound hψ.continuous.measurable.aestronglyMeasurable
      Mψ (Eventually.of_forall hψb)
    exact hP.mul_bdd hF.aestronglyMeasurable (c := K) (Eventually.of_forall hK)
  have hB : Integrable B τ := (hi.add hD).congr
    (Eventually.of_forall fun x => by change (ψ (x-t) - ψ x)*F x + ψ x*F x = _; unfold B; ring)
  rw [← integral_sub hB hD]
  convert norm_integral_le_of_norm_le_const (μ := τ) (Eventually.of_forall hH) using 1
  apply congrArg norm
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by change ψ (x-t)*F x - ψ x*F x = _; unfold H; ring

end LorentzMirror.Homogenization
