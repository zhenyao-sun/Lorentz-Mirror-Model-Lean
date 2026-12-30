import LorentzMirror.Homogenization.PhysicalFluxObservedDisplacementNorm
import LorentzMirror.Homogenization.PhysicalFluxObservedCurrentData

open MeasureTheory Filter
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- The true physical product has a uniform original-law L¹
bound. Both factors use the same observed law and its exact pullback. -/
theorem integral_abs_coreCurrentDisplacement_le (L M K h p : ℝ) (rank : State d → ℕ)
    (rate : I) (j : Fin d) (a : State d) (A U : ℝ≥0∞) (hA : A ≠ ∞) (hU : U ≠ ∞)
    (H : State d → RootedSignedSample b d → ℝ) (hH : ∀ a, Measurable (H a))
    (hD : eLpNorm (positiveObservedCoreDepartureDisplacement (B := B) (b := b) L M K h a j) 2
      (positiveObservedLaw b d p rate rank) ≤ A)
    (hJ : eLpNorm (H a) 2 (positiveObservedLaw b d p rate rank) ≤ U) :
    (∫ z, |H a (observePositiveSigns rank z) *
      rootedCoreDepartureDisplacement (B := B) L M K h rank a j z| ∂rootedSignedLaw b d p rate) ≤ (A*U).toReal := by
  let μ := rootedSignedLaw b d p rate
  let ν := positiveObservedLaw b d p rate rank
  let D := positiveObservedCoreDepartureDisplacement (B := B) (b := b) L M K h a j
  let V z := D z * H a z
  have hmD : Measurable D := measurable_positiveObservedCoreDepartureDisplacement L M K h a j
  have hmV : Measurable V := hmD.mul (hH a)
  have hp := observePositiveSigns_preserves (b := b) p rate rank
  have he z : |H a (observePositiveSigns rank z) *
      rootedCoreDepartureDisplacement (B := B) L M K h rank a j z| = |V (observePositiveSigns rank z)| := by
    unfold V D
    rw [positiveObservedCoreDepartureDisplacement_pullback,mul_comm]
  simp_rw [he]
  have hg : (∫ z, |V (observePositiveSigns rank z)| ∂μ) = (∫ z, |V z| ∂ν) := by
    have hmabs : AEStronglyMeasurable (fun z => |V z|) (μ.map (observePositiveSigns rank)) := by
      rw [hp.map_eq]
      exact (continuous_abs.measurable.comp hmV).aestronglyMeasurable
    have hmap := integral_map hp.measurable.aemeasurable hmabs
    rw [hp.map_eq] at hmap
    exact hmap.symm
  rw [hg]
  simp_rw [← Real.norm_eq_abs]
  rw [integral_norm_eq_lintegral_enorm hmV.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm hmV.aestronglyMeasurable]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top hA hU)
  have h := currentDisplacement_cylinderL1_le ν D (H a) 0 0 hmD.aestronglyMeasurable
    (hH a).aestronglyMeasurable aestronglyMeasurable_const aestronglyMeasurable_const
  simp only [sub_zero,mul_zero,zero_mul,add_zero,eLpNorm_zero] at h
  exact h.trans (mul_le_mul' hD hJ)

end LorentzMirror.Homogenization
