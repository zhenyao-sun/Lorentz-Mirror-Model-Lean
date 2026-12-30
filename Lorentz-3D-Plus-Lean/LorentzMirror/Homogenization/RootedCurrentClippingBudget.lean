import LorentzMirror.Homogenization.RootedCurrentL2Limit
import LorentzMirror.Homogenization.RootedPhysicalHeatBudget

open LorentzMirror.Homogenization
open scoped Classical BigOperators Matrix unitInterval

namespace LorentzMirror.Moments.PositiveMomentReport

open Retention DirectedNetwork

variable {d : ℕ} {sites : Finset (Site d)} {p : ℝ}
  {selectCore : ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
    BoxBits (sampleVolume sites c) → Finset (Site d)}

local notation "Z" => PositiveMomentReport sites p selectCore

/-- The normalized physical (17/8)-moment controls the actual
squared error from clipping the finite resolvent current. -/
theorem normalized_physical_clippingError_sq (rate : I) (i : Fin d)
    {M A : ℝ} (hM : 0 < M)
    (hA : (∑ z : Z, z.normalizedMass rate *
      ∑ e, |z.graph.gradient (zeroExtend (z.correction i)) e|^(17/8 : ℝ)) ≤ A) :
    (∑ z : Z, z.normalizedMass rate * ∑ e,
      (z.graph.gradient (zeroExtend (z.correction i)) e -
        clipIncidenceCurrent M (z.graph.gradient (zeroExtend (z.correction i)) e))^2) ≤
      M^(-(1/8) : ℝ) * A := by
  calc
    _ ≤ ∑ z : Z, z.normalizedMass rate * ∑ e,
      M^(-(1/8) : ℝ) * |z.graph.gradient (zeroExtend (z.correction i)) e|^(17/8 : ℝ) := by
        apply Finset.sum_le_sum
        intro z _
        apply mul_le_mul_of_nonneg_left _ (z.normalizedMass_nonneg rate)
        exact Finset.sum_le_sum fun e _ => clipIncidenceCurrent_error_sq hM _
    _ = _ * (∑ z : Z, z.normalizedMass rate * ∑ e,
      |z.graph.gradient (zeroExtend (z.correction i)) e|^(17/8 : ℝ)) := by
        conv_rhs => rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        rw [← Finset.mul_sum, mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hA (Real.rpow_nonneg hM.le _)

end LorentzMirror.Moments.PositiveMomentReport
