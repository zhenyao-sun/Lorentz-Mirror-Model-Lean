import LorentzMirror.Homogenization.PhysicalFluxAffineMesh
import LorentzMirror.Homogenization.PhysicalFluxTerminalSum

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The exact actual leading affine coefficient. At vacant labels
the grounded gradient itself vanishes, so the core coefficient can
use the measurable original current representative. -/
noncomputable def rootedLeadingAffineCoefficient (L M K h : ℝ) (rank : State d → ℕ)
    (J : State d → RootedSignedSample b d → ℝ) (i : Fin d)
    (a : PhysicalDart d) (z : RootedSignedSample b d) : ℝ :=
  a.elim (fun t => rootedCoreDepartureDisplacement (B := B) L M K h rank t i z +
    J t (observePositiveSigns rank z))
    (fun t => activeTerminalAffineCoefficient (B := B) L M K h rank J i t z)

theorem measurable_rootedLeadingAffineCoefficient (L M K h : ℝ) (rank : State d → ℕ)
    (J : State d → RootedSignedSample b d → ℝ) (hJ : ∀ t, Measurable (J t))
    (i : Fin d) (a : PhysicalDart d) :
    Measurable (rootedLeadingAffineCoefficient (B := B) L M K h rank J i a) := by
  cases a with
  | inl t =>
    exact (measurable_rootedCoreDepartureDisplacement (B := B) (b := b) L M K h rank t i).add
      ((hJ t).comp (measurable_observePositiveSigns rank))
  | inr t => exact measurable_activeTerminalAffineCoefficient L M K h rank J hJ i t

theorem rootedLeadingAffineCoefficient_mul_gradient (L M K h : ℝ) (rank : State d → ℕ)
    (J : State d → RootedSignedSample b d → ℝ) (i : Fin d)
    (a : PhysicalDart d) (z : RootedSignedSample b d) (f : State d → ℂ) (ref : Port d) :
    (rootedLeadingAffineCoefficient (B := B) L M K h rank J i a z : ℂ) *
      rootedGroundedWalkGradient (B := B) L M K h rank f a z =
    (rootedFluxDepartureCoefficient (B := B) L M K h (fun t => J t (observePositiveSigns rank z)) i z a : ℂ) *
      rootedGroundedWalkGradient (B := B) L M K h rank f a z := by
  cases a with
  | inl a =>
    by_cases ha : rootedInfiniteArrowName (B := B) L M K h rank z (.inl a)
    · simp only [rootedLeadingAffineCoefficient,Sum.elim_inl,rootedCoreDepartureDisplacement,if_pos ha,
        rootedFluxDepartureCoefficient]
      rfl
    · unfold rootedGroundedWalkGradient
      dsimp only
      change ¬ a.2 ∈ (rootedInfiniteChart (B := B) L M K h rank z).outgoing a.1 at ha
      rw [reportedWalkChart_eq_rootedInfiniteChart L M K h rank z ref,if_neg ha,mul_zero,mul_zero]
  | inr a =>
    by_cases ha : rootedOutgoingCutSource rank a z
    · simp only [rootedLeadingAffineCoefficient,Sum.elim_inr,activeTerminalAffineCoefficient,if_pos ha]
    · simp only [rootedGroundedWalkGradient,if_neg ha,mul_zero]

/-- On the original probability space, the actual compact leading
arrow sum has the measurable fixed-slot readout with all vacancies
and terminal departures accounted for. -/
theorem ae_testedArrows_rootedLeadingAffine_eq (L M K h p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (rate : I) (hp : 0 < (rate : ℝ))
    (J : State d → RootedSignedSample b d → ℝ) (i : Fin d)
    (f : State d → ℂ) (ref : Port d) (hf : ∀ a, ‖f a‖ ≤ 1)
    (W : Finset (Site d)) (ψ : NamedCurrentVertex d → ℂ)
    (hψ : ∀ v, v ∉ fluxVertexWindow W → ψ v = 0) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      ∀ P : RootedFluxPairing (B := B) L M K h rank z,
        (∑ e ∈ P.network.testedArrows (fluxVertexWindow W),
          (ψ (P.network.tail e) * ((P.displacement i e +
              P.edgeCurrent (fun t => J t (observePositiveSigns rank z)) e : ℝ) : ℂ)) *
            (P.groundedValue f ref (P.network.head e) - P.groundedValue f ref (P.network.tail e))) =
          ∑ a ∈ fluxDartWindow W, ψ (namedCurrentVertex a) *
            ((rootedLeadingAffineCoefficient (B := B) L M K h rank J i a z : ℂ) *
              rootedGroundedWalkGradient (B := B) L M K h rank f a z) := by
  filter_upwards [ae_rootedFlux_corePartner (B := B) L M K h rank hr hb p rate hp] with z hz
  intro P
  rw [P.testedArrows_fluxLeading_eq f ref hf hz W i (fun t => J t (observePositiveSigns rank z)) ψ hψ]
  apply Finset.sum_congr rfl
  intro a _
  rw [rootedLeadingAffineCoefficient_mul_gradient L M K h rank J i a z f ref,mul_assoc]

end LorentzMirror.Homogenization
