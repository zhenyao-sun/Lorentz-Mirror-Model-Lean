import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Field

open MeasureTheory
open scoped BigOperators Classical

namespace LorentzMirror.Homogenization

variable {Q Ω : Type*} [AddGroup Q]

/-- The two translated anchor sums use a common multiplier. Their
difference is bounded by the variation of the spatial test and the
translated anchor increment, on the original test support and its translate. -/
theorem spatial_shift_pairing_bound (S : Finset Q) (r : Q)
    (ψ U F : Q → ℂ) (Z : ℂ) (C : ℝ)
    (hψ : ∀ q ∉ S, ψ q = 0) (hZ : ‖Z‖ ≤ 1)
    (hU : ∀ q, ‖U q‖ ≤ 1) (hF : ∀ q, ‖F q‖ ≤ C) :
    let e : Q ≃ Q := Equiv.addRight r
    let W := S ∪ S.map e.toEmbedding
    ‖Z * ((∑ q ∈ S, ψ q * U q * F (q + r)) - ∑ q ∈ S, ψ q * U q * F q)‖ ≤
      ∑ q ∈ W, C * (‖ψ (q - r) - ψ q‖ + ‖ψ q‖ * ‖U (q - r) - U q‖) := by
  intro e W
  have hleft : (∑ q ∈ S, ψ q * U q * F (q + r)) =
      ∑ q ∈ W, ψ (q - r) * U (q - r) * F q := by
    rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := S) (s₂ := S.map e.toEmbedding))]
    · rw [Finset.sum_map]
      simp [e]
    · intro q _ hq
      have hq' : q - r ∉ S := by
        intro hm
        exact hq (Finset.mem_map.mpr ⟨q - r, hm, by simp [e]⟩)
      simp [hψ _ hq']
  have hright : (∑ q ∈ S, ψ q * U q * F q) = ∑ q ∈ W, ψ q * U q * F q :=
    Finset.sum_subset Finset.subset_union_left fun q _ hq => by simp [hψ _ hq]
  rw [hleft, hright, ← Finset.sum_sub_distrib, norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) hZ).trans
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [← sub_mul, norm_mul, mul_comm _ ‖F q‖]
  apply mul_le_mul (hF q) _ (norm_nonneg _) ((norm_nonneg _).trans (hF q))
  have hsplit :
      ψ (q - r) * U (q - r) - ψ q * U q =
        (ψ (q - r) - ψ q) * U (q - r) + ψ q * (U (q - r) - U q) := by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg (ψ (q - r) - ψ q)) (hU (q - r))) le_rfl

omit [AddGroup Q] in
/-- After the block shift has been made, the expected block discrepancy
controls the error even for multipliers depending on the whole sample. -/
theorem spatial_block_discrepancy_bound [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Finset Q) (ψ : Q → ℂ) (Z : Ω → ℂ) (U F : Q → Ω → ℂ) (c : ℂ)
    (hZ : ∀ ω, ‖Z ω‖ ≤ 1) (hU : ∀ q ω, ‖U q ω‖ ≤ 1)
    (hF : ∀ q ∈ S, Integrable (fun ω => ‖F q ω - c‖) μ)
    (hpair : AEStronglyMeasurable
      (fun ω => Z ω * ∑ q ∈ S, ψ q * U q ω * (F q ω - c)) μ) :
    ‖∫ ω, Z ω * ∑ q ∈ S, ψ q * U q ω * (F q ω - c) ∂μ‖ ≤
      ∑ q ∈ S, ‖ψ q‖ * (∫ ω, ‖F q ω - c‖ ∂μ) := by
  have hbound (ω : Ω) :
      ‖Z ω * ∑ q ∈ S, ψ q * U q ω * (F q ω - c)‖ ≤
        ∑ q ∈ S, ‖ψ q‖ * ‖F q ω - c‖ := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hZ ω)).trans ?_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (hU q ω)) (norm_nonneg _)
  have hfin : Integrable (fun ω => ∑ q ∈ S, ‖ψ q‖ * ‖F q ω - c‖) μ :=
    integrable_finsetSum S fun q hq => (hF q hq).const_mul _
  have hp := hfin.mono' hpair (Filter.Eventually.of_forall hbound)
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ ω, ∑ q ∈ S, ‖ψ q‖ * ‖F q ω - c‖ ∂μ :=
      integral_mono hp.norm hfin hbound
    _ = _ := by
      rw [integral_finsetSum S (fun q hq => (hF q hq).const_mul _)]
      simp only [integral_const_mul]

/-- Discrete summation by parts for a spatial test of finite support,
with the same multiplier on the original and translated anchor terms. -/
theorem spatial_anchor_summation_by_parts (S : Finset Q) (r : Q)
    (ψ U : Q → ℂ) (Z : ℂ) (hψ : ∀ q ∉ S, ψ q = 0) :
    let e : Q ≃ Q := Equiv.addRight r
    let W := S ∪ S.map e.toEmbedding
    Z * (∑ q ∈ S, ψ q * (U (q + r) - U q)) =
      -Z * (∑ q ∈ W, (ψ q - ψ (q - r)) * U q) := by
  intro e W
  have hleft : (∑ q ∈ S, ψ q * U (q + r)) =
      ∑ q ∈ W, ψ (q - r) * U q := by
    rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := S) (s₂ := S.map e.toEmbedding))]
    · rw [Finset.sum_map]
      simp [e]
    · intro q _ hq
      have hq' : q - r ∉ S := by
        intro hm
        exact hq (Finset.mem_map.mpr ⟨q - r,hm,by simp [e]⟩)
      simp [hψ _ hq']
  have hright : (∑ q ∈ S, ψ q * U q) = ∑ q ∈ W, ψ q * U q :=
    Finset.sum_subset Finset.subset_union_left fun q _ hq => by simp [hψ _ hq]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hleft,hright]
  ring

end LorentzMirror.Homogenization
