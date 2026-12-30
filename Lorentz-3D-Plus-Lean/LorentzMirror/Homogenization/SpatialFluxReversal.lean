import LorentzMirror.Homogenization.RootedZeroCurrentReversal
import LorentzMirror.Homogenization.ZeroWalkDrift

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero b] [NeZero B]

local instance fixedFluxEndpointSpace : MeasurableSpace (Option (PhysicalDart d)) := ⊤
local instance fixedFluxEndpointSingleton : MeasurableSingletonClass (Option (PhysicalDart d)) := ⟨fun _ => trivial⟩

/-- Physical displacement is a measurable function of the un-oriented
zero-cut geometry. Reversal changes the sign of the incidence current,
while this displacement uses the fixed named departure frame. -/
theorem measurable_fixedZeroGeometryDisplacement (L M K slope : ℝ)
    (a : State d) (j : Fin d) :
    Measurable (fun z : RootedZeroCutSample b d =>
      observedZeroDisplacement (B := B) L M K slope a j (z, fun _ => false)) := by
  let f (e : Option (PhysicalDart d)) :=
    (e.map (fun t => rootedDartPosition t j - realSite a.1 j)).getD 0
  exact (measurable_of_countable f).comp
    ((measurable_observedZeroEndpoint (B := B) (b := b) L M K slope a).comp
      (measurable_id.prodMk measurable_const))

/-- The zero-rate current–displacement coefficient in the fixed physical
incidence frame has zero expectation, even with a geometry-dependent test. -/
theorem rootedZeroCurrent_displacement_integral_eq_zero (L M K : ℕ) (slope : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (p : ℝ)
    (a : State d) (i j : Fin d) (g : RootedZeroCutSample b d → ℝ) (hg : Measurable g)
    (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ) (hclip : ∀ k, 0 ≤ clip k)
    (J : Lp ℝ 2 (rootedZeroSignedLaw b d p))
    (hJ : Tendsto (fun k => eLpNorm ((clipIncidenceCurrent (clip k) ∘
        rootedZeroPolynomialAt (B := B) (b := b) L M K slope rank a i (order k) (coeff k)) -
          (J : _ → ℝ)) 2 (rootedZeroSignedLaw b d p)) atTop (𝓝 0)) :
    (∫ z, J z * (g z.1 * observedZeroDisplacement (B := B) L M K slope a j z)
      ∂rootedZeroSignedLaw b d p) = 0 := by
  exact rootedZeroCurrent_mul_geometry_integral_eq_zero p J
    (rootedZeroCurrent_reverse_ae (B := B) L M K slope rank hr p a i order coeff clip hclip J hJ)
    (fun z => g z * observedZeroDisplacement (B := B) L M K slope a j (z, fun _ => false))
    (hg.mul (measurable_fixedZeroGeometryDisplacement (B := B) L M K slope a j))

end LorentzMirror.Homogenization
