import LorentzMirror.Homogenization.RootedFairShift
import LorentzMirror.Homogenization.SpatialPrefixHarmonic

open MeasureTheory
open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

/-- Each finite-time physical payoff recovers its original chart value
after translating the payoff and the named starting dart together. -/
theorem rebaseChart_cesaroMean (V : CutVolume d) (x : Site d)
    (ω : Environment d) (K : Finset (Site d))
    (s : (rebaseVolume V x).PathSigns (translate x ω))
    (q : PhysicalDart d) (f : State d → ℂ) (M : ℕ) :
    let U := rebaseVolume V x
    let A := physicalPortWalkChart U (translate x ω) (rebaseBox K x)
      (U.orientationFromSigns (translate x ω) (rebaseBox K x) s)
    let D := physicalPortWalkChart V ω K (V.orientationFromSigns ω K (pathSignsTransport
      (rebaseFullJumpEquiv V x ω) (rebaseFullJumpEquiv_reverse V x ω) s))
    chartCesaroMean A (f ∘ shiftState x) M q =
      chartCesaroMean D f M (shiftPhysicalDart x q) := by
  intro U A D
  unfold chartCesaroMean
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun coins => ?_
  have h : shiftPhysicalDart x (A.headAt q coins k) =
      D.headAt (shiftPhysicalDart x q) coins k := rebaseChart_headAt V x ω K s q coins k
  rw [chartExitPrefix,chartExitPrefix,← h]
  cases A.headAt q coins k <;> rfl

theorem chartCesaroMean_const_mul (A : PortWalkChart d) (f : State d → ℂ)
    (c : ℂ) (M : ℕ) (q : PhysicalDart d) :
    chartCesaroMean A (fun a => c * f a) M q = c * chartCesaroMean A f M q := by
  unfold chartCesaroMean
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  unfold chartPrefixMean
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun coins => ?_)
  change Sum.elim (fun _ => 0) (fun a => c * f a) (A.headAt q coins k) =
    c * Sum.elim (fun _ => 0) f (A.headAt q coins k)
  cases A.headAt q coins k <;> simp

end LorentzMirror.Homogenization
