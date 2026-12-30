import LorentzMirror.Homogenization.RareRoot.InfiniteGroundedCharge
import LorentzMirror.Homogenization.RareRoot.ChartAbsorptionReachability
import LorentzMirror.Homogenization.SpatialSlotEnergyTransport

open Filter MeasureTheory
open LorentzMirror.Moments
open scoped Classical unitInterval

namespace LorentzMirror.Homogenization

variable {d B b : ℕ} [NeZero B] [NeZero b]

private theorem chartWalkMean_one_of_absorbs (A : PortWalkChart d) (a : PhysicalDart d)
    (ha : chartAbsorbs A a) : chartWalkMean A a (fun _ => 1) = 1 := by
  unfold chartWalkMean
  calc
    _ = ∫ _ : ℕ → PortCoin d, (1 : ℂ) ∂walkCoinLaw d := by
      apply integral_congr_ae
      filter_upwards [ha] with coins hs
      obtain ⟨m,t,he⟩ := hs
      have hh := chartExitPrefix_eq_of_absorbed A a (fun _ => (1 : ℂ)) m coins (by rw [he]; rfl)
      rw [← hh,chartExitPrefix,he]
      rfl
    _ = _ := by
      let : IsProbabilityMeasure (walkCoinLaw d) := walkCoinLaw_probability d
      simp

/-- Both actual escaping cut sides have exact zero-mode amplitude one,
by graph-walk absorption from their named outgoing source heads. -/
theorem ae_escapingSignedPalm_zeroMode_amplitude (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (ε : ℝ) (a : State d) :
    ∀ᵐ z ∂escapingSignedPalm (b := b) p rate a rank, ∀ s : State d, s = a ∨ s = reverseState a →
      chartWalkMean (rootedInfiniteChart (B := B) L M K h rank z)
        (rootedWalkSourceHead (B := B) L M K h s z) (midpointFourierPayoff 0 ε) = 1 := by
  have h := ae_rootedWalk_conditionalAbsorption (B := B) L M K h rank hr hb p rate hpos
  have hc : escapingSignedPalm (b := b) p rate a rank ≪ rootedSignedLaw b d p rate :=
    ProbabilityTheory.cond_absolutelyContinuous
  have ha := hc.ae_le h
  filter_upwards [ha,escapingSignedPalm_ae_graphSources (B := B) rank hr hb p rate a] with z hz hs
  intro s he
  have hout : rootedOutgoingCutSource rank s z := by
    rcases he with rfl | rfl
    · exact hs.1
    · exact hs.2
  have hconst : midpointFourierPayoff (0 : Space d) ε = fun _ => 1 := by
    funext a
    simp [midpointFourierPayoff]
  rw [hconst]
  exact chartWalkMean_one_of_absorbs _ _ (hz s hout)

end LorentzMirror.Homogenization
