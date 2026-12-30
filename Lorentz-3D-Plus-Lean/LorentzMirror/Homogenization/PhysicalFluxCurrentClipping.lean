import LorentzMirror.Homogenization.RootedCurrentL2Limit

open MeasureTheory Filter
open scoped ENNReal Topology

namespace LorentzMirror.Homogenization

/-- Clipping an actual current to the range of a bounded
approximation costs no more than its error against that
approximation. -/
theorem abs_sub_clipIncidenceCurrent_le_of_bounded (M x y : ℝ) (hM : 0 ≤ M) (hy : |y| ≤ M) :
    |x - clipIncidenceCurrent M x| ≤ |x-y| := by
  obtain ⟨hyl,hyu⟩ := abs_le.mp hy
  unfold clipIncidenceCurrent
  by_cases hx : x ≤ M
  · rw [min_eq_right hx]
    by_cases hl : -M ≤ x
    · rw [max_eq_right hl,sub_self,abs_zero]
      exact abs_nonneg _
    · rw [max_eq_left (le_of_not_ge hl),abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
      linarith
  · rw [min_eq_left (le_of_not_ge hx),max_eq_right (by linarith),
      abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
    linarith

/-- The source current's bounded-window L² error bounds its
pointwise truncation on the same original law, uniformly for
every verified approximation window. -/
theorem eLpNorm_currentClipError_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (J G : Ω → ℝ) (hJ : Measurable J) (hG : Measurable G)
    (M : ℝ) (hM : 0 ≤ M) (hG₀ : ∀ z, |G z| ≤ M) :
    eLpNorm (fun z => J z-clipIncidenceCurrent M (J z)) 2 μ ≤ eLpNorm (J-G) 2 μ := by
  refine eLpNorm_mono_ae (hJ.sub ((lipschitz_clipIncidenceCurrent M).continuous.measurable.comp hJ)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  simpa only [Pi.sub_apply,Real.norm_eq_abs] using abs_sub_clipIncidenceCurrent_le_of_bounded M (J z) (G z) hM (hG₀ z)

end LorentzMirror.Homogenization
