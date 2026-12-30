import LorentzMirror.Homogenization.PhysicalFluxObservedAffine
import LorentzMirror.Homogenization.PhysicalFluxOffsetTest
import LorentzMirror.Homogenization.PhysicalFluxSlotStability

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- Identify the shifted coefficient expectation in the spatial
chart with the actual local physical coefficient. This uses its
law-preserving observed translation and keeps the original
global multiplier. -/
theorem fluxObservedAffineSlot_reindex
    (L M K h p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (rate : I) (hpos : 0 < (rate : ℝ)) (ε : ℝ) (k : Space d) (a : State d) (i : Fin d)
    (Z : RootedSignedSample b d → ℂ) (H : State d → RootedSignedSample b d → ℝ)
    (hH : ∀ q a, ∀ᵐ z ∂positiveObservedLaw b d p rate rank,
      H a (shiftPositiveObserved (B := B) q z) = H (shiftState (cellOffset B q) a) z)
    (J : State d → RootedSignedSample b d → ℝ)
    (hJ : ∀ a, H a ∘ observePositiveSigns rank =ᵐ[rootedSignedLaw b d p rate] J a)
    (q : Site d) (ref : Port d) :
    let t := shiftState (cellOffset B q) a
    let w z := rootedGroundedWalkGradient (B := B) L M K h rank (midpointFourierPayoff k ε) (.inl t) z / (ε : ℂ)
    (∫ z, Z z * (observedAffineCoreCoefficient (B := B) L M K h a i (H a)
      (shiftPositiveObserved (B := B) q (observePositiveSigns rank z)) : ℂ) * w z ∂rootedSignedLaw b d p rate) =
      ∫ z, Z z * ((rootedCoreDepartureDisplacement (B := B) L M K h rank t i z + J t z : ℝ) : ℂ) *
        w z ∂rootedSignedLaw b d p rate := by
  intro t w
  have ho := observePositiveSigns_preserves (b := b) p rate rank
  have hd := ho.quasiMeasurePreserving.ae (ae_observedAffineCoreCoefficient_shift (B := B) L M K h p
    rate hpos rank hr hb q ref i H (hH q))
  apply integral_congr_ae
  filter_upwards [hd,hJ t] with z hz hj
  change Z z * (observedAffineCoreCoefficient (B := B) L M K h a i (H a)
      (shiftPositiveObserved (B := B) q (observePositiveSigns rank z)) : ℂ) * w z =
    Z z * ((rootedCoreDepartureDisplacement (B := B) L M K h rank t i z + J t z : ℝ) : ℂ) * w z
  rw [hz a]
  unfold observedAffineCoreCoefficient
  rw [positiveObservedCoreDepartureDisplacement_pullback]
  change Z z * ((rootedCoreDepartureDisplacement (B := B) L M K h rank t i z +
    (H t ∘ observePositiveSigns rank) z : ℝ) : ℂ) * w z = _
  rw [hj]

/-- At a valid outgoing core departure, the actual affine coefficient
is exactly the one in the tested network identity. -/
theorem RootedFluxPairing.coreDepartureAffineCoefficient_eq
    {L M K h : ℝ} {rank : State d → ℕ} {z : RootedSignedSample b d}
    (P : RootedFluxPairing (B := B) L M K h rank z) (e : RootedFluxArrow (B := B) L M K h rank z)
    (a : State d) (ha : e.val.val = .inl a) (i : Fin d) (J : State d → ℝ) :
    P.displacement i e + P.edgeCurrent J e =
      rootedCoreDepartureDisplacement (B := B) L M K h rank a i z + J a := by
  have he := e.property
  rw [ha] at he
  rw [rootedCoreDepartureDisplacement,if_pos he,← P.departureCoefficient_at_tail J i e]
  unfold rootedFluxDepartureCoefficient
  rw [ha]
  rfl

end LorentzMirror.Homogenization
