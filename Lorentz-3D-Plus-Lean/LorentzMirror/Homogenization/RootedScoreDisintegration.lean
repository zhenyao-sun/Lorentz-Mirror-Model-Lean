import LorentzMirror.Homogenization.RootedScoreSample

open MeasureTheory
open scoped unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b d : ℕ}

abbrev JointScoreSample (b d : ℕ) := ((Fin d × ℕ → Fin b) × MarkedCutSample d) × ScoreCoins d
abbrev ScoreRootCut (b d : ℕ) := (Fin d × ℕ → Fin b) × (PhysicalBond d → Bool)
abbrev ScoreMarksSignsTape (d : ℕ) :=
  ((Site d → Bool × Matching d) × (State d → Bool)) × ((ℕ → PortCoin d) × (ℕ → PortCoin d))

/-- Rearrange the exact rooted finite sample into the root and cut
variables, the marked fair profile variables, and the two walk tapes. -/
def joinScoreSample (z : ScoreRootCut b d × ScoreMarksSignsTape d) : JointScoreSample b d :=
  ((z.1.1,z.2.1.1,z.1.2),z.2.1.2,z.2.2)

/-- The regrouping used for the finite physical score keeps the exact
rooted independent product law. -/
theorem joinScoreSample_preserves [NeZero b] (p : ℝ) (rate : I) :
    MeasurePreserving (joinScoreSample : ScoreRootCut b d × ScoreMarksSignsTape d → JointScoreSample b d)
      (((gridDigitLaw b d).prod (latticeCutLaw d rate)).prod
        (((markedEnvironmentLaw d p).prod (commonSignLaw d)).prod
          ((walkCoinLaw d).prod (walkCoinLaw d))))
      (((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d)) := by
  let D := gridDigitLaw b d
  let C := latticeCutLaw d rate
  let E := markedEnvironmentLaw d p
  let S := commonSignLaw d
  let W := (walkCoinLaw d).prod (walkCoinLaw d)
  let _ : IsProbabilityMeasure D := by unfold D gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure E := by unfold E markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure S := by unfold S commonSignLaw; infer_instance
  let p₁ := (MeasurePreserving.id (D.prod C)).prod (measurePreserving_prodAssoc E S W)
  let p₂ := measurePreserving_prodAssoc D C (E.prod (S.prod W))
  let p₃ := measurePreserving_prodAssoc C E (S.prod W)
  let swap := (Measure.measurePreserving_swap (μ := C) (ν := E)).prod (MeasurePreserving.id (S.prod W))
  let p₅ := (MeasurePreserving.id D).prod (swap.comp p₃.symm)
  let p₆ := (measurePreserving_prodAssoc D (E.prod C) (S.prod W)).symm
  exact p₆.comp (p₅.comp (p₂.comp p₁))

/-- Joint integration separates the actual root and cuts from the
marked field, common signs and two independent walk tapes. -/
theorem integral_jointScoreSample [NeZero b] (p : ℝ) (rate : I)
    (f : JointScoreSample b d → ℝ)
    (hf : Integrable f (((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d))) :
    (∫ z, f z ∂((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d)) =
      ∫ rootCut, ∫ marksSigns, ∫ tapes, f (joinScoreSample (rootCut,marksSigns,tapes))
          ∂(walkCoinLaw d).prod (walkCoinLaw d)
        ∂(markedEnvironmentLaw d p).prod (commonSignLaw d)
      ∂(gridDigitLaw b d).prod (latticeCutLaw d rate) := by
  let μ := (gridDigitLaw b d).prod (latticeCutLaw d rate)
  let ν := (markedEnvironmentLaw d p).prod (commonSignLaw d)
  let τ := (walkCoinLaw d).prod (walkCoinLaw d)
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  have hp := joinScoreSample_preserves (b := b) (d := d) p rate
  let F (z : ScoreRootCut b d × ScoreMarksSignsTape d) := f (joinScoreSample z)
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hF : Integrable F (μ.prod (ν.prod τ)) := hp.integrable_comp_of_integrable hf
  have hmap : (∫ z, F z ∂μ.prod (ν.prod τ)) =
      ∫ z, f z ∂((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d) := by
    rw [← hp.map_eq]
    exact (integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hf.aestronglyMeasurable)).symm
  rw [← hmap]
  change (∫ z, F z ∂μ.prod (ν.prod τ)) = _
  rw [integral_prod F hF]
  refine integral_congr_ae ?_
  filter_upwards [hF.prod_right_ae] with x hx
  exact integral_prod (fun y => F (x,y)) hx

end LorentzMirror.Homogenization
