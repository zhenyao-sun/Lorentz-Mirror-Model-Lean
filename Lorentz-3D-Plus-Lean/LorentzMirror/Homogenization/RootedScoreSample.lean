import LorentzMirror.Homogenization.MarkedRootLaw
import LorentzMirror.Homogenization.CommonSignLaw
import LorentzMirror.Homogenization.CommonWalkTapeLaw

open MeasureTheory ProbabilityTheory
open scoped Classical unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

abbrev ScoreCoins (d : ℕ) := (State d → Bool) × ((ℕ → PortCoin d) × (ℕ → PortCoin d))

/-- The common orientation bits and the independent tapes used by
the two graph-walk factors of the localized scalar score. -/
noncomputable def scoreCoinLaw (d : ℕ) : Measure (ScoreCoins d) :=
  (commonSignLaw d).prod ((walkCoinLaw d).prod (walkCoinLaw d))

/-- The exact annealed change of variables for the complete finite score
sample, including both independent walk tapes. The field and cut flags
are recentered at the uniform ambient cell. -/
theorem digitRoot_scoreSample_preserves {b d : ℕ} [NeZero b]
    (B n : ℕ) (p : ℝ) (rate : I) :
    MeasurePreserving
      (fun z : ((Fin d × ℕ → Fin b) × MarkedCutSample d) × ScoreCoins d =>
        let root := digitAmbientRoot (fun j k => z.1.1 (j,k)) n
        ((root,translateMarkedCutSample (ambientCellCorner B root) z.1.2),z.2))
      (((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d))
      (((uniformOn (Set.univ : Set (AmbientCell d (b^n)))).prod
        (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d)) := by
  let _ : IsProbabilityMeasure (commonSignLaw d) := by
    unfold commonSignLaw
    infer_instance
  let _ : IsProbabilityMeasure (scoreCoinLaw d) := by
    unfold scoreCoinLaw
    infer_instance
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by
    unfold gridDigitLaw
    infer_instance
  let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (AmbientCell d (b^n)))) := by
    infer_instance
  exact (digitRoot_translateMarkedCutSample_preserves (d := d) (b := b) B n p rate).prod
    (MeasurePreserving.id (scoreCoinLaw d))

end LorentzMirror.Homogenization
