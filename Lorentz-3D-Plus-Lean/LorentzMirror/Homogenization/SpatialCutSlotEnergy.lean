import LorentzMirror.Homogenization.SpatialHarmonicSlots
import LorentzMirror.Homogenization.PhysicalPalm

open MeasureTheory
open scoped Classical ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- A cut-source slot carries a grounded head value of modulus at most
one. It is supported on the actual Bernoulli cut at that bond. -/
theorem rootedGroundedWalkGradient_cut_normSq_le (L M K slope : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (a : State d) (z : RootedSignedSample b d) :
    Complex.normSq (rootedGroundedWalkGradient (B := B) L M K slope rank f (.inr a) z) ≤
      if sampleCut z.1 (physicalBond a) = true then 1 else 0 := by
  unfold rootedGroundedWalkGradient
  dsimp only
  split
  · rename_i hs
    rw [ite_eq_left hs.1,← Complex.sq_norm]
    apply (pow_le_pow_left₀ (norm_nonneg _) _ 2).trans (by norm_num : (1 : ℝ)^2 ≤ 1)
    generalize reportedSourceHead (rootedGraphReport (B := B) L M K slope rank z) a = q
    cases q with
    | inl q => exact norm_chartWalkMean_le _ (.inl q) f zero_le_one hf
    | inr q => simp [chartGroundedWalkMean]
  · rw [Complex.normSq_zero]
    split <;> norm_num

theorem rootedGroundedWalkGradient_cut_lintegral_le (L M K slope : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (a : State d) (p : ℝ) (rate : I) :
    (∫⁻ z, ENNReal.ofReal (Complex.normSq (rootedGroundedWalkGradient (B := B)
      L M K slope rank f (.inr a) z)) ∂rootedSignedLaw b d p rate) ≤ ENNReal.ofReal (rate : ℝ) := by
  let U := latticeCutLaw d rate
  let E := markedEnvironmentLaw d p
  let D := gridDigitLaw b d
  let T := commonSignLaw d
  let _ : IsProbabilityMeasure D := by unfold D gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure E := by unfold E markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure T := by unfold T commonSignLaw; infer_instance
  let e (z : RootedSignedSample b d) := sampleCut z.1
  have hproj : MeasurePreserving e (rootedSignedLaw b d p rate) U :=
    (measurePreserving_snd (μ := E) (ν := U)).comp
      ((measurePreserving_snd (μ := D) (ν := E.prod U)).comp
        (measurePreserving_fst (μ := D.prod (E.prod U)) (ν := T)))
  let S := {c : PhysicalBond d → Bool | c (physicalBond a) = true}
  have heval : Measurable (fun c : PhysicalBond d → Bool => c (physicalBond a)) :=
    measurable_pi_apply (physicalBond a)
  have hS : MeasurableSet S := heval (measurableSet_singleton true)
  calc
    _ ≤ ∫⁻ z, S.indicator (fun _ => (1 : ℝ≥0∞)) (e z) ∂rootedSignedLaw b d p rate := by
      apply lintegral_mono
      intro z
      have h := rootedGroundedWalkGradient_cut_normSq_le (B := B) L M K slope rank f hf a z
      have H := ENNReal.ofReal_le_ofReal h
      by_cases hz : e z ∈ S
      · have hz' : sampleCut z.1 (physicalBond a) = true := hz
        simpa [hz, hz'] using H
      · have hz' : sampleCut z.1 (physicalBond a) ≠ true := hz
        simpa [hz, hz'] using H
    _ = ∫⁻ c, S.indicator (fun _ => (1 : ℝ≥0∞)) c ∂U := by
      rw [← lintegral_map (measurable_const.indicator hS) hproj.measurable,hproj.map_eq]
    _ = _ := by
      rw [lintegral_indicator hS]
      simpa [U,S] using latticeCutLaw_root a rate

end LorentzMirror.Homogenization
