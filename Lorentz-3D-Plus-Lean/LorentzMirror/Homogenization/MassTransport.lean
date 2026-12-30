import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

open MeasureTheory
open scoped ENNReal

namespace LorentzMirror.Homogenization

/-- Changing a covariant nonnegative allocation from the tail cell to the
head cell preserves its annealed average. No integrability premise is
needed for the nonnegative balance. -/
theorem root_mass_transport {Ω Γ : Type*} [MeasurableSpace Ω] [AddCommGroup Γ] [Countable Γ]
    (μ : Measure Ω) (shift : Γ → Ω → Ω) (hshift : ∀ z, MeasurePreserving (shift z) μ μ)
    (f : Γ → Γ → Ω → ℝ≥0∞) (hf : ∀ x y, Measurable (f x y))
    (hcov : ∀ x y z ω, f x y (shift z ω) = f (x + z) (y + z) ω) :
    (∫⁻ ω, ∑' y : Γ, f 0 y ω ∂μ) = ∫⁻ ω, ∑' x : Γ, f x 0 ω ∂μ := by
  rw [lintegral_tsum (fun y => (hf 0 y).aemeasurable),
    lintegral_tsum (fun x => (hf x 0).aemeasurable)]
  calc
    _ = ∑' y : Γ, ∫⁻ ω, f (-y) 0 ω ∂μ := by
      congr 1
      funext y
      rw [← (hshift (-y)).lintegral_comp (hf 0 y)]
      simp only [hcov, zero_add, add_neg_cancel]
    _ = _ := (Equiv.neg Γ).tsum_eq (fun x => ∫⁻ ω, f x 0 ω ∂μ)

/-- Cell mass transport also holds when covariance of each fixed
cell pair holds almost surely. -/
theorem root_mass_transport_ae {Ω Γ : Type*} [MeasurableSpace Ω] [AddCommGroup Γ] [Countable Γ]
    (μ : Measure Ω) (shift : Γ → Ω → Ω) (hshift : ∀ z, MeasurePreserving (shift z) μ μ)
    (f : Γ → Γ → Ω → ℝ≥0∞) (hf : ∀ x y, Measurable (f x y))
    (hcov : ∀ x y z, ∀ᵐ ω ∂μ, f x y (shift z ω) = f (x + z) (y + z) ω) :
    (∫⁻ ω, ∑' y : Γ, f 0 y ω ∂μ) = ∫⁻ ω, ∑' x : Γ, f x 0 ω ∂μ := by
  rw [lintegral_tsum (fun y => (hf 0 y).aemeasurable),
    lintegral_tsum (fun x => (hf x 0).aemeasurable)]
  calc
    _ = ∑' y : Γ, ∫⁻ ω, f (-y) 0 ω ∂μ := by
      congr 1
      funext y
      rw [← (hshift (-y)).lintegral_comp (hf 0 y)]
      apply lintegral_congr_ae
      filter_upwards [hcov 0 y (-y)] with ω hω
      simpa only [zero_add, add_neg_cancel] using hω
    _ = _ := (Equiv.neg Γ).tsum_eq (fun x => ∫⁻ ω, f x 0 ω ∂μ)

end LorentzMirror.Homogenization
