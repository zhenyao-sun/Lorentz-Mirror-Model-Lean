import LorentzMirror.Homogenization.PositiveObservedStationarity
import LorentzMirror.Homogenization.SpatialMixedGradientPairing

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- The spatial slot pairing is bounded in the discrete spatial L¹
norm of its test and the L² norm of its actual observed-law test.
The multiplier stays on the full original sample. -/
theorem observedSpatialSlotPairing_le (L M K slope : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ) (rate : I)
    (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2) (k : Space d)
    (Q : Finset (Site d)) (a : PhysicalDart d) (ψ : Site d → ℂ)
    (Z F : RootedSignedSample b d → ℂ) (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1)
    (hF : Measurable F) (hFi : MemLp F 2 (positiveObservedLaw b d p rate rank)) :
    (ε * B)^d * ‖∑ q ∈ Q, ψ q * ∫ z, Z z *
      F (shiftPositiveObserved (B := B) q (observePositiveSigns rank z)) *
      (rootedGroundedWalkGradient (B := B) L M K slope rank (midpointFourierPayoff k ε)
        (shiftDart (cellOffset B q) a) z / (ε : ℂ)) ∂rootedSignedLaw b d p rate‖ ≤
      ((ε * B)^d * ∑ q ∈ Q, ‖ψ q‖) *
        (Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1) *
          Real.sqrt (∫ z, ‖F z‖^2 ∂positiveObservedLaw b d p rate rank)) := by
  have hpos : 0 < (rate : ℝ) := by rw [hrate]; positivity
  let hq (q : Site d) :=
    (shiftPositiveObserved_preserves (B := B) p rate hpos hb q rank hr).comp
      (observePositiveSigns_preserves (b := b) p rate rank)
  have hNorm (q : Site d) :
      (∫ z, ‖F (shiftPositiveObserved (B := B) q (observePositiveSigns rank z))‖^2
        ∂rootedSignedLaw b d p rate) =
      ∫ z, ‖F z‖^2 ∂positiveObservedLaw b d p rate rank := by
    rw [← (hq q).map_eq]
    exact (integral_map (hq q).measurable.aemeasurable
      (hF.norm.pow_const 2).aestronglyMeasurable).symm
  rw [mul_assoc ((ε * B)^d) (∑ q ∈ Q, ‖ψ q‖),Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hqF := (hFi.comp_measurePreserving (hq q))
  have hs := rootedGroundedFourierScaledSlot_pairing_le (B := B) L M K slope rank hr hb p
    rate ε hε hrate k (shiftDart (cellOffset B q) a) Z (F ∘
      (shiftPositiveObserved (B := B) q ∘ observePositiveSigns rank)) hZ hZb hqF
  simpa only [Function.comp_apply,hNorm q] using hs

end LorentzMirror.Homogenization
