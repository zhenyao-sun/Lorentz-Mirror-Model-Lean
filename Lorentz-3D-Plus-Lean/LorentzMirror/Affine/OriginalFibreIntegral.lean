import LorentzMirror.Affine.FullBoxProjectedTrace
import LorentzMirror.Affine.UnsignedReportAveraging

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Affine.Raw

open Moments Retention Homogenization
open _root_.LorentzMirror.Moments.CutVolume

noncomputable section

theorem integral_cond_read {Ω R : Type*} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] [Fintype R] (μ : Measure Ω) [IsFiniteMeasure μ]
    (read : Ω → R) (f : Ω → ℝ) :
    (∫ a, ∫ u, f u ∂cond μ (read ⁻¹' {read a}) ∂μ) = ∫ u, f u ∂μ := by
  letI : MeasurableSpace R := ⊤
  letI : DiscreteMeasurableSpace R := ⟨fun _ => trivial⟩
  let fibre (r : R) := read ⁻¹' {r}
  let F (a : Ω) := ∫ u, f u ∂cond μ (fibre (read a))
  have hpart : (∑ r : R, μ (fibre r) • cond μ (fibre r)) = μ :=
    sum_meas_smul_cond_fiber (measurable_of_countable read) μ
  have integral_sum (g : Ω → ℝ) :
      (∫ a, g a ∂μ) = ∑ r : R, (μ (fibre r)).toReal * ∫ a, g a ∂cond μ (fibre r) := by
    have hi (r : R) : Integrable g (μ (fibre r) • cond μ (fibre r)) :=
      (Integrable.of_finite : Integrable g (cond μ (fibre r))).smul_measure (measure_ne_top _ _)
    conv_lhs => rw [← hpart,integral_finsetSum_measure (fun r _ => hi r)]
    simp only [integral_smul_measure,smul_eq_mul]
  change (∫ a, F a ∂μ) = ∫ u, f u ∂μ
  rw [integral_sum F,integral_sum f]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : μ (fibre r) = 0
  · simp [hr]
  · letI := cond_isProbabilityMeasure hr
    have he : ∀ᵐ a ∂cond μ (fibre r), F a = ∫ u, f u ∂cond μ (fibre r) := by
      filter_upwards [ae_cond_mem (fibre r).toFinite.measurableSet] with a ha
      have ha' : read a = r := ha
      simp [F,ha']
    rw [integral_congr_ae he]
    simp

/-- Averaging the conditional signed law of the actual unsigned
report restores the original fair-profile expectation. -/
theorem integral_actual_unsignedFibre {d : ℕ} (V : Moments.CutVolume d)
    (select : BoxFlags V → BoxBits V → Finset (Site d)) (p : ℝ) (f : VolumeFairProfile V → ℝ) :
    let μ := fairProfileLaw V.sites V.cuts p
    (∫ a, ∫ u, f u ∂cond μ
      (unsignedFibre V (selectedTraceCore V select a) a : Set (VolumeFairProfile V)) ∂μ) =
      ∫ u, f u ∂μ := by
  intro μ
  rw [← integral_cond_read μ (observedUnsignedGrid V select) f]
  apply integral_congr_ae
  filter_upwards [V.validMarkedProfile_ae p] with a ha
  rw [observedUnsignedGrid_fibre V select a ha]
  rfl

end
end LorentzMirror.Affine.Raw
