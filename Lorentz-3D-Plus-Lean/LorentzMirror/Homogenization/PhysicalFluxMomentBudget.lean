import LorentzMirror.Homogenization.SpatialCutSlotEnergy
import Mathlib.MeasureTheory.Integral.MeanInequalities

open MeasureTheory Filter Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b : ℕ} [NeZero b]

/-- Exact Bernoulli intensity of a terminal half in the original
signed model. Each half uses the same cut flag as its opposite. -/
theorem rootedSignedLaw_namedTerminal_mass (p : ℝ) (rate : I) (a : State d) :
    (rootedSignedLaw b d p rate) {z | sampleCut z.1 (physicalBond a) = true} =
      ENNReal.ofReal (rate : ℝ) := by
  let U := latticeCutLaw d rate
  let E := markedEnvironmentLaw d p
  let D := gridDigitLaw b d
  let T := commonSignLaw d
  haveI : IsProbabilityMeasure D := by unfold D gridDigitLaw; infer_instance
  haveI : IsProbabilityMeasure E := by unfold E markedEnvironmentLaw; infer_instance
  haveI : IsProbabilityMeasure T := by unfold T commonSignLaw; infer_instance
  let e (z : RootedSignedSample b d) := sampleCut z.1
  have hp : MeasurePreserving e (rootedSignedLaw b d p rate) U :=
    (measurePreserving_snd (μ := E) (ν := U)).comp
      ((measurePreserving_snd (μ := D) (ν := E.prod U)).comp
        (measurePreserving_fst (μ := D.prod (E.prod U)) (ν := T)))
  exact (hp.measure_preimage ((measurable_pi_apply (physicalBond a) :
    Measurable (fun c : PhysicalBond d → Bool => c (physicalBond a)))
      (measurableSet_singleton true)).nullMeasurableSet).trans (latticeCutLaw_root a rate)

private theorem four_threeHalves_conjugate : (4 : ℝ).HolderConjugate (4/3) :=
  Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩

/-- Fourth-moment estimate for a displacement restricted to a
measurable event, with the event's actual measure. -/
theorem flux_restricted_displacement_lintegral_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Set Ω) (hS : MeasurableSet S)
    (D : Ω → ℝ≥0∞) (hD : AEMeasurable D μ) :
    (∫⁻ z in S, D z ∂μ) ≤
      (∫⁻ z, D z ^ (4 : ℕ) ∂μ) ^ (1/4 : ℝ) * (μ S) ^ (3/4 : ℝ) := by
  let g := S.indicator (fun _ : Ω => (1 : ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hS
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ four_threeHalves_conjugate hD hg.aemeasurable
  have he : (fun x => (D * g) x) = S.indicator D := by
    funext x
    by_cases hx : x ∈ S <;> simp [g,hx]
  have hf : (fun x => g x ^ (4/3 : ℝ)) = g := by
    funext x
    by_cases hx : x ∈ S <;> simp [g,hx,ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 4/3)]
  rw [he,lintegral_indicator hS,hf] at hH
  have hgI : (∫⁻ z, g z ∂μ) = μ S := by
    rw [show g = S.indicator (fun _ => 1) from rfl,lintegral_indicator hS,lintegral_const,one_mul,
      Measure.restrict_apply MeasurableSet.univ,univ_inter]
  rw [hgI,show 1/(4/3) = (3/4 : ℝ) by norm_num] at hH
  simpa only [ENNReal.rpow_ofNat] using hH

/-- On a physical cut event one factor of displacement costs its
fourth moment to the quarter power and the true terminal intensity to
the three-quarters power. -/
theorem rootedSignedLaw_terminal_displacement_lintegral_le (p : ℝ)
    (rate : I) (a : State d) (D : RootedSignedSample b d → ℝ≥0∞)
    (hD : AEMeasurable D (rootedSignedLaw b d p rate)) :
    let μ := rootedSignedLaw b d p rate
    let S := {z : RootedSignedSample b d | sampleCut z.1 (physicalBond a) = true}
    (∫⁻ z in S, D z ∂μ) ≤
      (∫⁻ z, D z ^ (4 : ℕ) ∂μ) ^ (1/4 : ℝ) * ENNReal.ofReal (rate : ℝ) ^ (3/4 : ℝ) := by
  intro μ S
  have hS : MeasurableSet S :=
    ((measurable_pi_apply (physicalBond a)).comp (measurable_sampleCut.comp measurable_fst))
      (measurableSet_singleton true)
  simpa only [μ,S,rootedSignedLaw_namedTerminal_mass] using flux_restricted_displacement_lintegral_le μ S hS D hD

/-- The first-order endpoint grounding cost has the square-root
budget after removing its one spatial scale factor. -/
theorem rootedSignedLaw_scaled_terminal_displacement_le (p : ℝ)
    (rate : I) (a : State d) (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2)
    (D : RootedSignedSample b d → ℝ≥0∞)
    (hD : AEMeasurable D (rootedSignedLaw b d p rate)) :
    let μ := rootedSignedLaw b d p rate
    let S := {z : RootedSignedSample b d | sampleCut z.1 (physicalBond a) = true}
    (ENNReal.ofReal ε)⁻¹ * (∫⁻ z in S, D z ∂μ) ≤
      (∫⁻ z, D z ^ (4 : ℕ) ∂μ) ^ (1/4 : ℝ) * ENNReal.ofReal ε ^ (1/2 : ℝ) := by
  intro μ S
  calc
    _ ≤ (ENNReal.ofReal ε)⁻¹ * ((∫⁻ z, D z ^ (4 : ℕ) ∂μ) ^ (1/4 : ℝ) *
        ENNReal.ofReal (rate : ℝ) ^ (3/4 : ℝ)) :=
      by gcongr; exact rootedSignedLaw_terminal_displacement_lintegral_le p rate a D hD
    _ = _ := by
      rw [hrate,ENNReal.ofReal_pow hε.le,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
      norm_num only [Nat.cast_ofNat]
      rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num,
        ENNReal.rpow_add_of_nonneg 1 (1/2) (by norm_num) (by norm_num),ENNReal.rpow_one]
      let M := (∫⁻ z, D z ^ (4 : ℕ) ∂μ) ^ (1/4 : ℝ)
      let δ := ENNReal.ofReal ε
      change δ⁻¹ * (M * (δ * δ ^ (1/2 : ℝ))) = M * δ ^ (1/2 : ℝ)
      rw [show δ⁻¹ * (M * (δ * δ ^ (1/2 : ℝ))) =
        (δ⁻¹ * δ) * (M * δ ^ (1/2 : ℝ)) by ac_rfl,
        ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hε)) ENNReal.ofReal_ne_top,one_mul]

/-- Cauchy--Schwarz budget for the actual current times a squared
displacement, as needed by the head derivative quotient. -/
theorem flux_current_times_displacement_sq_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (J D : Ω → ℝ≥0∞) (hJ : AEMeasurable J μ) (hD : AEMeasurable D μ) :
    (∫⁻ z, J z * (D z)^2 ∂μ) ≤
      (∫⁻ z, (J z)^2 ∂μ) ^ (1/2 : ℝ) * (∫⁻ z, (D z)^4 ∂μ) ^ (1/2 : ℝ) := by
  have h2 : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ h2 hJ (hD.pow_const (2 : ℕ))
  simp only [Pi.mul_apply,ENNReal.rpow_ofNat] at h
  simpa only [← pow_mul, show (2 * 2 : ℕ) = 4 by decide] using h

end LorentzMirror.Homogenization
