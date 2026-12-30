import LorentzMirror.Homogenization.PhysicalFluxObservedDisplacement
import LorentzMirror.Homogenization.SpatialFluxObservedMean

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- On the actual zero-cut law, the cylinder-expanded product has
the exact geometric current–displacement readout, with a genuine
reciprocal core endpoint on every outgoing slot. -/
theorem ae_zeroDepartureProduct_eq_tailCurrentDisplacement
    (L M K h p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (J : State d → RootedZeroSignedSample b d → ℝ) :
    ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ a i,
      zeroCoreDepartureDisplacement (B := B) L M K h a i z.1
        (zeroObservedOutgoing (B := B) L M K h a z) * J a z =
      zeroTailCurrentDisplacement (B := B) L M K h i J a z := by
  filter_upwards [ae_zeroObservedEnd_reciprocal (B := B) L M K h rank hr p hb hmiss] with z hz
  intro a i
  by_cases ha : zeroOutgoing (B := B) L M K h a z
  · obtain ⟨t,_,ht,_,_⟩ := hz a ha.1
    have he : observedZeroEndpoint (B := B) L M K h a (z.1,fun _ => false) = some (.inl t) := ht
    simp only [zeroObservedOutgoing,decide_eq_true ha,zeroCoreDepartureDisplacement,ite_true,he,
      Option.map_some,Option.getD_some,zeroTailCurrentDisplacement,if_pos ha,ht]
    change (realSite t.1 i - realSite a.1 i) * J a z = J a z * (realSite t.1 i - realSite a.1 i)
    exact mul_comm _ _
  · simp [zeroObservedOutgoing,zeroCoreDepartureDisplacement,zeroTailCurrentDisplacement,ha]

/-- The exact cell sum of the uncut product used in the local
approximation is centered for the same stationary observed
resolvent current. -/
theorem integral_zeroDepartureProduct_cell_eq_zero
    (L M K : ℕ) (h p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (i j : Fin d) (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ)
    (hclip : ∀ n, 0 ≤ clip n)
    (J : State d → Lp ℝ 2 (zeroObservedLaw b d p rank))
    (hJ : ∀ a, Tendsto (fun n => eLpNorm ((clipIncidenceCurrent (clip n) ∘
      observedZeroPolynomial (B := B) (b := b) L M K h a i (order n) (coeff n)) -
      (J a : _ → ℝ)) 2 (zeroObservedLaw b d p rank)) atTop (𝓝 0))
    (hcov : ∀ q a, ∀ᵐ z ∂zeroObservedLaw b d p rank,
      J a (shiftZeroObserved (B := B) q z) = J (shiftState (cellOffset B q) a) z)
    (hD : ∀ a : State d, (∫⁻ z, ENNReal.ofReal (|zeroGeometryDisplacement (B := B)
      L M K h a j z|^2) ∂(gridDigitLaw b d).prod (markedEnvironmentLaw d p)) < ∞) :
    (∫ z, ∑ s : WalkCellPort d B,
      zeroCoreDepartureDisplacement (B := B) L M K h (walkCellState 0 s) j z.1
        (zeroObservedOutgoing (B := B) L M K h (walkCellState 0 s) z) * J (walkCellState 0 s) z
      ∂zeroObservedLaw b d p rank) = 0 := by
  refine (integral_congr_ae ?_).trans (observedPolynomialLimit_currentDisplacement_mean_zero
    (B := B) L M K h p rank hr hb hmiss i j order coeff clip hclip J hJ hcov hD)
  filter_upwards [ae_zeroDepartureProduct_eq_tailCurrentDisplacement (B := B) L M K h p rank
    hr hb hmiss (fun a z => J a z)] with z hz
  exact Finset.sum_congr rfl (fun s _ => hz (walkCellState 0 s) j)

end LorentzMirror.Homogenization
