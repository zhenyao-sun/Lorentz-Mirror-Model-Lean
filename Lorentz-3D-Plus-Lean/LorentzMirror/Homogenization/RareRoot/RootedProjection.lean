import LorentzMirror.Homogenization.RareRoot.CutCap
import LorentzMirror.Homogenization.RootedScoreProjection

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d b : ℕ} [NeZero b]

/-- Keep the original matching, physical cut flags, and all common
terminal bits from the signed rooted graph experiment. -/
def rootedDoubleSourceProjection (z : RootedSignedSample b d) : DoubleSourceSample d :=
  ((sampleMatching z.1,sampleCut z.1),z.2)

theorem rootedDoubleSourceProjection_preserves (p : ℝ) (rate : I) :
    MeasurePreserving (rootedDoubleSourceProjection (b := b) (d := d))
      (rootedSignedLaw b d p rate) (doubleSourceSampleLaw d p rate) := by
  let ν := markedEnvironmentLaw d p
  let γ := gridDigitLaw b d
  letI : IsProbabilityMeasure ν := by unfold ν markedEnvironmentLaw; infer_instance
  letI : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have hm : MeasurePreserving (fun η : Site d → Bool × Matching d => fun x => (η x).2)
      ν (environmentLaw d p) := by
    exact ⟨measurable_pi_iff.mpr fun x => measurable_snd.comp (measurable_pi_apply x),
      markedEnvironmentLaw_map_matching d p⟩
  exact ((hm.prod (MeasurePreserving.id (latticeCutLaw d rate))).comp
    (measurePreserving_snd (μ := γ) (ν := markedCutSampleLaw d p rate))).prod
    (MeasurePreserving.id (commonSignLaw d))

/-- The actual signed retained-grid experiment has the same
two-source normalizing mass on its original geometry. -/
theorem rootedDoubleSourceEvent_mass_real (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (a : State d) (rank : State d → ℕ) :
    (rootedSignedLaw b d p rate).real
      (rootedDoubleSourceProjection ⁻¹' doubleSourceEvent a rank) =
    (rate : ℝ) / 4 * ((environmentLaw d p).real {ω | Nonreturning ω a} +
      ∫ ω, 1 - (1 - (rate : ℝ)) ^ (circuitLength a ω - 1)
        ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω a})) := by
  rw [Measure.real,
    (rootedDoubleSourceProjection_preserves (b := b) p rate).measure_preimage
      (measurableSet_doubleSourceEvent a rank).nullMeasurableSet]
  exact doubleSourceEvent_mass_real p rate hpos a rank

end LorentzMirror.Homogenization
