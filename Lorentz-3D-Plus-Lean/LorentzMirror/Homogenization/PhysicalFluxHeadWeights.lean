import LorentzMirror.Homogenization.PhysicalFluxHeadAnchor
import LorentzMirror.Homogenization.SpatialBlockReplacement

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal Topology

namespace LorentzMirror.Homogenization

private theorem headChoice_norm_le {E Ω : Type*} (A : Finset E)
    (head : Ω → Option E) (V U : Ω → ℂ) (F : Ω → ℂ) (H : E → Ω → ℂ) (C : ℝ)
    (hF : ∀ z, ‖F z‖ ≤ C)
    (hV : ∀ z e, head z = some e → e ∈ A ∧ V z = H e z)
    (hnone : ∀ z, head z = none → F z = 0) (z : Ω) :
    ‖F z * (V z - U z)‖ ≤ C * ∑ e ∈ A, ‖H e z - U z‖ := by
  classical
  have hC := (norm_nonneg _).trans (hF z)
  cases he : head z with
  | none =>
    rw [hnone z he,zero_mul,norm_zero]
    exact mul_nonneg hC (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  | some e =>
    obtain ⟨hm,hv⟩ := hV z e he
    rw [norm_mul,hv]
    exact mul_le_mul (hF z) (Finset.single_le_sum (fun x _ => norm_nonneg (H x z - U z)) hm)
      (norm_nonneg _) hC

/-- Replacing a selected head by the tail-cell anchor reduces to
ordinary-law costs on the fixed candidate window. The coefficient can
depend on the entire field, including the choice of the head. -/
theorem physicalFlux_headChoice_pairing_bound {E Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Finset E) (head : Ω → Option E) (V U : Ω → ℂ) (F Z : Ω → ℂ) (H : E → Ω → ℂ)
    (C : ℝ) (hF : ∀ z, ‖F z‖ ≤ C) (hZ : ∀ z, ‖Z z‖ ≤ 1)
    (hV : ∀ z e, head z = some e → e ∈ A ∧ V z = H e z)
    (hnone : ∀ z, head z = none → F z = 0)
    (hi : ∀ e ∈ A, Integrable (fun z => ‖H e z-U z‖) μ)
    (hM : AEStronglyMeasurable (fun z => Z z * (F z * (V z-U z))) μ) :
    ‖∫ z, Z z * (F z * (V z-U z)) ∂μ‖ ≤
      C * ∑ e ∈ A, ∫ z, ‖H e z-U z‖ ∂μ := by
  have hbound z : ‖Z z * (F z * (V z-U z))‖ ≤ C * ∑ e ∈ A, ‖H e z-U z‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hZ z)).trans
      (headChoice_norm_le A head V U F H C hF hV hnone z)
  have hI := (integrable_finsetSum A hi).const_mul C
  have hi' := hI.mono' hM (Eventually.of_forall hbound)
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ z, C * ∑ e ∈ A, ‖H e z-U z‖ ∂μ := integral_mono hi'.norm hI hbound
    _ = _ := by rw [integral_const_mul,integral_finsetSum A hi]

/-- An L¹ coefficient approximation can be tested with the same
bounded harmonic value and the same global multiplier. -/
theorem physicalFlux_coefficient_pairing_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (C C' U Z : Ω → ℂ) (hC : Integrable (fun z => ‖C z-C' z‖) μ)
    (hU : ∀ z, ‖U z‖ ≤ 1) (hZ : ∀ z, ‖Z z‖ ≤ 1)
    (hM : AEStronglyMeasurable (fun z => Z z * U z * (C z-C' z)) μ) :
    ‖∫ z, Z z * U z * (C z-C' z) ∂μ‖ ≤ ∫ z, ‖C z-C' z‖ ∂μ := by
  have he z : ‖Z z * U z * (C z-C' z)‖ ≤ ‖C z-C' z‖ := by
    simp only [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact mul_le_one₀ (hZ z) (norm_nonneg _) (hU z)
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (hC.mono' hM (Eventually.of_forall he)).norm hC he)

/-- For the normalized spatial sum the same multiplier is kept
through the block-replacement error bound, with no moment condition
on the anchor beyond its unit bound. -/
theorem physicalFlux_block_pairing_error {Q Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Finset Q) (ψ : Q → ℂ) (Z : Ω → ℂ)
    (U F : Q → Ω → ℂ) (ε : ℝ) (d : ℕ)
    (hε : 0 ≤ ε) (hZ : ∀ z, ‖Z z‖ ≤ 1) (hU : ∀ q z, ‖U q z‖ ≤ 1)
    (hI : ∀ q ∈ S, Integrable (fun z => ‖F q z‖) μ)
    (hM : AEStronglyMeasurable (fun z => Z z * ∑ q ∈ S, ψ q * U q z * F q z) μ)
    (K D : ℝ) (hK : ∀ q ∈ S, ‖ψ q‖ ≤ K)
    (hD : ∀ q ∈ S, (∫ z, ‖F q z‖ ∂μ) ≤ D) (hK₀ : 0 ≤ K) (hD₀ : 0 ≤ D) :
    ε^d * ‖∫ z, Z z * ∑ q ∈ S, ψ q * U q z * F q z ∂μ‖ ≤
      (ε^d * S.card) * K * D := by
  have h := spatial_block_discrepancy_bound μ S ψ Z U F 0 hZ hU
    (fun q hq => by simpa only [sub_zero] using hI q hq)
    (by simpa only [sub_zero] using hM)
  simp only [sub_zero] at h
  calc
    _ ≤ ε^d * ∑ q ∈ S, ‖ψ q‖ * (∫ z, ‖F q z‖ ∂μ) :=
      mul_le_mul_of_nonneg_left h (pow_nonneg hε _)
    _ ≤ ε^d * ∑ _q ∈ S, K * D := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hε _)
      exact Finset.sum_le_sum fun q hq =>
        mul_le_mul (hK q hq) (hD q hq) (integral_nonneg fun _ => norm_nonneg _) hK₀
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

end LorentzMirror.Homogenization
