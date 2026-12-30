import LorentzMirror.Moments.BadTopFallback
import LorentzMirror.Moments.ProjectedHeatAssembly

namespace LorentzMirror.Moments.DirectedNetwork
open scoped BigOperators Classical

/-- Restore the full original mass after applying the projected comparison
on its good event. The other samples contribute the same time exponent,
using only their ground-reaching paths and finite size. -/
theorem weighted_groundedHeat_trace_with_exception
    {Ω : Type*} [Fintype Ω]
    {I T E : Ω → Type*} [∀ z, Fintype (I z)] [∀ z, DecidableEq (I z)]
    [∀ z, Fintype (T z)] [∀ z, Fintype (E z)]
    (G : ∀ z, DirectedNetwork (I z) (T z) (E z))
    (mass : Ω → ℝ) (hmass : ∀ z, 0 ≤ mass z)
    (good : Set Ω) (A N α t : ℝ) (hα : 0 ≤ α) (ht : 0 < t)
    (hgood : (∑ z ∈ Finset.univ.filter (· ∈ good), mass z * ((G z).groundedHeat t).trace) ≤
      A * Real.Gamma (α + 1) * (1/t)^α)
    (hground : ∀ z ∉ good, (G z).ReachesGround)
    (hsize : ∀ z ∉ good, (Fintype.card (I z) : ℝ) *
        ((Fintype.card (I z) : ℝ) * (Fintype.card (I z) + Fintype.card (T z) : ℝ)^2)^α ≤ N) :
    (∑ z, mass z * ((G z).groundedHeat t).trace) ≤
      (A + N * ∑ z ∈ Finset.univ.filter (· ∉ good), mass z) *
        Real.Gamma (α + 1) * (1/t)^α := by
  have hconst : 0 ≤ Real.Gamma (α + 1) * (1/t)^α :=
    mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.rpow_nonneg (by positivity) _)
  have hbad : (∑ z ∈ Finset.univ.filter (· ∉ good), mass z * ((G z).groundedHeat t).trace) ≤
      (∑ z ∈ Finset.univ.filter (· ∉ good), mass z) * (N * (Real.Gamma (α + 1) * (1/t)^α)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    apply mul_le_mul_of_nonneg_left _ (hmass z)
    exact ((G z).groundedHeat_trace_size_bound (hground z hz') hα ht).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hsize z hz') hconst)
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (· ∈ good))]
  exact (add_le_add hgood hbad).trans_eq (by ring)

end LorentzMirror.Moments.DirectedNetwork
