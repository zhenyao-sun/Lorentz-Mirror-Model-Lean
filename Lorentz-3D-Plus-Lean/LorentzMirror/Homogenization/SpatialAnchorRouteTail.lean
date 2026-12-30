import LorentzMirror.Homogenization.RareRoot.SelectedRouteLoad

open MeasureTheory
open scoped Classical ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d B b : ℕ} [NeZero B] [NeZero b]

/-- Under the ordinary uncut geometry, use of a distant physical port
by the actual selected neighboring-anchor route has the original
doubly exponential pair-anchor tail. -/
theorem selectedOriginalPortUse_ordinary_le (hb : 1 < b) (L K M : ℕ) (h p : ℝ)
    (s : State d) (link : Site d × Fin d) (j : ℕ) (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (w : ∀ (anchor : Site d) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r)
    (hfar : ¬ cellWithin (2*b^j) (gridCellIndex B s.1) link.1) :
    ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (selectedOriginalPortUse (B := B) L M K h s link) ≤ 8*r^(2^j) := by
  let μ := (gridDigitLaw b d).prod (markedEnvironmentLaw d p)
  let q := link.1
  let q' := q + Port.displacement (link.2,true)
  calc
    _ ≤ μ (originalAnchorHeightBad (B := B) L M K h q j ∪
        originalAnchorHeightBad (B := B) L M K h q' j) :=
      measure_mono (selectedOriginalPortUse_subset_anchorHeightBad L M K h s link j (by omega) hfar)
    _ ≤ μ (originalAnchorHeightBad (B := B) L M K h q j) +
        μ (originalAnchorHeightBad (B := B) L M K h q' j) := measure_union_le _ _
    _ ≤ 4*r^(2^j) + 4*r^(2^j) :=
      add_le_add (originalAnchorHeightBad_le hb L K M h p q j r hr w)
        (originalAnchorHeightBad_le hb L K M h p q' j r hr w)
    _ = _ := by rw [← add_mul]; norm_num

end LorentzMirror.Homogenization
