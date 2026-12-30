import LorentzMirror.Homogenization.HarmonicPotentialHistory
import LorentzMirror.Homogenization.ZeroObservedBalance

open Filter MeasureTheory
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero B] [NeZero b]

/-- A zero sum over the actual outgoing star gives the harmonic mean
under the degree-biased walk. A vacant port contributes zero to the star
and the walk's empty-star choice has zero increment. -/
theorem ae_zeroWalkPortMean_zero_of_outgoingStar
    (L M K h p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (F : RootedZeroSignedSample b d → Site d → ℝ)
    (w : RootedZeroSignedSample b d → State d → ℝ)
    (hw : ∀ᵐ z ∂zeroObservedLaw b d p rank,
      (∀ a, ¬ zeroOutgoing (B := B) L M K h a z → w z a = 0) ∧
      (∀ a t, zeroOrientedJoin (B := B) L M K h a t z → w z a = F z t.1 - F z a.1) ∧
      ∀ y : AmbientCell d B, (∑ q : Port d, w z (walkCellState 0 (y,q))) = 0) :
    ∀ᵐ v ∂zeroWalkPalmLaw (B := B) (b := b) L M K h p rank,
      zeroWalkPortMean L M K h true (zeroWalkPotentialChoice L M K h F) v = 0 := by
  unfold zeroWalkPalmLaw
  apply Measure.ae_smul_measure
  apply (withDensity_absolutelyContinuous _ _).ae_le
  have hf := Measure.quasiMeasurePreserving_fst (μ := zeroObservedLaw b d p rank)
    (ν := (Measure.count : Measure (AmbientCell d B)))
  filter_upwards [hf.ae hw,hf.ae (ae_zeroObservedEnd_reciprocal (B := B) L M K h rank hr p hb hmiss)]
    with v hv he
  let S := zeroWalkPorts L M K h true v
  let c := ((S.card : ℝ≥0∞)⁻¹).toReal
  unfold zeroWalkPortMean
  rw [integral_zeroWalkPortKernel,Fintype.sum_option]
  have hn : zeroWalkPotentialChoice L M K h F v none = 0 := rfl
  rw [hn,mul_zero,zero_add]
  have hq (q : Port d) :
      (zeroWalkPortWeight L M K h true v (some q)).toReal *
        zeroWalkPotentialChoice L M K h F v (some q) = c * w v.1 (walkCellState 0 (v.2,q)) := by
    let a := walkCellState 0 (v.2,q)
    have hs : q ∈ S ↔ zeroOutgoing (B := B) L M K h a v.1 := by
      simp [S,zeroWalkPorts,a]
    by_cases hmem : q ∈ S
    · have ho := hs.mp hmem
      obtain ⟨t,_,ht,_,_⟩ := he a ho.1
      have hJ : zeroOrientedJoin (B := B) L M K h a t v.1 := ⟨ho,ht⟩
      have hf : zeroWalkPotentialChoice L M K h F v (some q) = w v.1 a := by
        simp only [zeroWalkPotentialChoice,zeroWalkChosenEndpoint,show
          observedZeroEndpoint (B := B) L M K h (walkCellState 0 (v.2,q)) v.1 = some (.inl t) from ht]
        exact (hv.2.1 a t hJ).symm
      simp only [zeroWalkPortWeight,ite_eq_left (show q ∈ zeroWalkPorts L M K h true v from hmem),hf,c,a,S]
    · have hz := hv.1 a (fun ho => hmem (hs.mpr ho))
      simp only [zeroWalkPortWeight,ite_eq_right (show q ∉ zeroWalkPorts L M K h true v from hmem),ENNReal.toReal_zero,zero_mul,show
        w v.1 (walkCellState 0 (v.2,q)) = 0 from hz,mul_zero]
  simp_rw [hq,← Finset.mul_sum,hv.2.2 v.2,mul_zero]

end LorentzMirror.Homogenization
