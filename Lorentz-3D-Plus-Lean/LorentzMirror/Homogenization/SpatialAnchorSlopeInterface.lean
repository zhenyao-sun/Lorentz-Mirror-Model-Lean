import LorentzMirror.Homogenization.SpatialCommonActualSlope
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- The annealed derivative coefficient from (31) is the
complexification of the existing real stationary slope on the two
parts of the same physical potential. -/
theorem spatialCommonAnchorSlope_eq_zeroObservedAnchorSlope
    (L M K h p : ℝ) (rank : State d → ℕ) (i : Fin d)
    (τ : Measure (Space d)) [IsFiniteMeasure τ]
    (F : (Space d × RootedZeroSignedSample b d) → Site d → ℂ) :
    let μ₀ := zeroObservedLaw b d p rank
    let μ := τ.prod μ₀
    let Δ (v : Space d × RootedZeroSignedSample b d) :=
      F v (zeroObservedAnchorSite (B := B) L M K h (Port.displacement (i,true)) v.2) -
        F v (zeroObservedAnchorSite (B := B) L M K h 0 v.2)
    Integrable Δ μ →
    ∀ᵐ x ∂τ, (∫ z, Δ (x,z) / (B : ℂ) ∂μ₀) =
      (zeroObservedAnchorSlope (B := B) L M K h p rank (fun z t => (F (x,z) t).re) i : ℂ) +
        (zeroObservedAnchorSlope (B := B) L M K h p rank (fun z t => (F (x,z) t).im) i : ℂ) * Complex.I := by
  intro μ₀ μ Δ hΔ
  let _ : IsFiniteMeasure μ₀ := by
    unfold μ₀ zeroObservedLaw rootedZeroSignedLaw gridDigitLaw markedEnvironmentLaw commonSignLaw
    infer_instance
  have hunit : anchorCellUnit i = Port.displacement (i,true) := by
    ext j
    by_cases hj : j = i <;> simp [anchorCellUnit,Port.displacement,Pi.single_apply,hj,eq_comm]
  filter_upwards [hΔ.prod_right_ae] with x hx
  rw [integral_div]
  unfold zeroObservedAnchorSlope zeroObservedAnchorIncrement
  rw [hunit]
  change (∫ z, Δ (x,z) ∂μ₀) / (B : ℂ) =
    (((∫ z, (Δ (x,z)).re ∂μ₀) / (B : ℝ) : ℝ) : ℂ) +
      (((∫ z, (Δ (x,z)).im ∂μ₀) / (B : ℝ) : ℝ) : ℂ) * Complex.I
  have hr : (∫ z, (Δ (x,z)).re ∂μ₀) = (∫ z, Δ (x,z) ∂μ₀).re := integral_re hx
  have hi : (∫ z, (Δ (x,z)).im ∂μ₀) = (∫ z, Δ (x,z) ∂μ₀).im := integral_im hx
  rw [hr,hi,Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_natCast]
  rw [div_mul_eq_mul_div,← add_div,Complex.re_add_im]


/-- The tested product-law slope equals the spatial integral of the
original real-slope convention applied to both parts of the same
physical potential. -/
theorem spatialCommonAnchorSlope_tested_eq_zeroObservedAnchorSlope
    (L M K h p : ℝ) (rank : State d → ℕ) (i : Fin d)
    (τ : Measure (Space d)) [IsFiniteMeasure τ]
    (F : (Space d × RootedZeroSignedSample b d) → Site d → ℂ)
    (ψ : Space d → ℂ) (hψ : Measurable ψ) (M : ℝ) (hψb : ∀ x, ‖ψ x‖ ≤ M) :
    let μ₀ := zeroObservedLaw b d p rank
    let μ := τ.prod μ₀
    let Δ (v : Space d × RootedZeroSignedSample b d) :=
      F v (zeroObservedAnchorSite (B := B) L M K h (Port.displacement (i,true)) v.2) -
        F v (zeroObservedAnchorSite (B := B) L M K h 0 v.2)
    Integrable Δ μ →
    (∫ v, ψ v.1 * star (Δ v / (B : ℂ)) ∂μ) =
      ∫ x, ψ x * star (
        (zeroObservedAnchorSlope (B := B) L M K h p rank (fun z t => (F (x,z) t).re) i : ℂ) +
        (zeroObservedAnchorSlope (B := B) L M K h p rank (fun z t => (F (x,z) t).im) i : ℂ) * Complex.I) ∂τ := by
  intro μ₀ μ Δ hΔ
  let _ : IsFiniteMeasure μ₀ := by
    unfold μ₀ zeroObservedLaw rootedZeroSignedLaw gridDigitLaw markedEnvironmentLaw commonSignLaw
    infer_instance
  let G (v : Space d × RootedZeroSignedSample b d) := star (Δ v / (B : ℂ))
  have hG : Integrable G μ := by
    have hi := hΔ.div_const (B : ℂ)
    exact ⟨continuous_star.comp_aestronglyMeasurable hi.aestronglyMeasurable,by
      simpa only [G,hasFiniteIntegral_iff_norm,norm_star] using hi.hasFiniteIntegral⟩
  have hi : Integrable (fun v => ψ v.1 * G v) μ := by
    simpa only [Function.comp_apply,mul_comm] using hG.mul_bdd (hψ.comp measurable_fst).aestronglyMeasurable (c := M)
      (Eventually.of_forall fun v : Space d × RootedZeroSignedSample b d => hψb v.1)
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [spatialCommonAnchorSlope_eq_zeroObservedAnchorSlope (B := B) L M K h p rank i τ F hΔ] with x hx
  rw [← hx]
  change (∫ z, ψ x * star (Δ (x,z) / (B : ℂ)) ∂μ₀) = _
  rw [integral_const_mul]
  congr 1
  exact integral_conj

end LorentzMirror.Homogenization
