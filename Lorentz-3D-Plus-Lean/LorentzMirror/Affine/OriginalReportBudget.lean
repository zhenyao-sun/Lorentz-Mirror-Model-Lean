import LorentzMirror.Affine.UnsignedReportAveraging
import LorentzMirror.Affine.AnnealedBulkTrial
import LorentzMirror.Affine.PhysicalResidualMoment
import LorentzMirror.Affine.PhysicalScoreError

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.PositiveMomentReport
open Moments Retention Homogenization

noncomputable section

variable {d : ℕ} {sites : Finset (Site d)} {p : ℝ}
  {selectCore : ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
    BoxBits (sampleVolume sites c) → Finset (Site d)}

local instance : MeasurableSpace (Moments.PositiveMomentReport sites p selectCore) := ⊤
local instance : DiscreteMeasurableSpace (Moments.PositiveMomentReport sites p selectCore) := ⟨fun _ => trivial⟩

/-- The probability on positive signed reports with the actual cut and
profile masses. Zero-rate cut configurations can have zero weight. -/
def physicalReportLaw (rate : I) : Measure (Moments.PositiveMomentReport sites p selectCore) :=
  ∑ z, ENNReal.ofReal (z.mass rate) • Measure.dirac z

instance (rate : I) : IsProbabilityMeasure (physicalReportLaw (p := p) (selectCore := selectCore) rate) := by
  constructor
  rw [physicalReportLaw,Measure.finsetSum_apply]
  simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => z.mass_nonneg rate),
    Moments.PositiveMomentReport.sum_mass, ENNReal.ofReal_one]

theorem integral_physicalReportLaw (rate : I) (f : Moments.PositiveMomentReport sites p selectCore → ℝ) :
    (∫ z, f z ∂physicalReportLaw rate) = ∑ z, z.mass rate * f z := by
  rw [physicalReportLaw,integral_finsetSum_measure]
  · simp only [integral_smul_measure,integral_dirac,smul_eq_mul,ENNReal.toReal_ofReal (Moments.PositiveMomentReport.mass_nonneg _ _)]
  · intro z _
    exact ((SimpleFunc.ofFinite f).integrable_of_isFiniteMeasure (μ := Measure.dirac z)).smul_measure
      ENNReal.ofReal_ne_top

local instance : MeasurableSpace (UnsignedCutReport sites) := ⊤
local instance : DiscreteMeasurableSpace (UnsignedCutReport sites) := ⟨fun _ => trivial⟩

def markedUnsignedKey (w : MarkedSample sites × CutSample sites) : UnsignedCutReport sites :=
  ⟨w.2,markedUnsignedGrid (sampleVolume sites w.2) (selectCore w.2) w.1⟩

theorem physicalReportLaw_map_unsigned (rate : I) :
    (physicalReportLaw (p := p) (selectCore := selectCore) rate).map unsignedKey =
      (markedFiniteLaw sites p rate).map (markedUnsignedKey (selectCore := selectCore)) := by
  ext S hS
  let f := S.indicator (fun _ : UnsignedCutReport sites => (1 : ℝ))
  let k := markedUnsignedKey (selectCore := selectCore)
  let μ := physicalReportLaw (p := p) (selectCore := selectCore) rate
  let ν := markedFiniteLaw sites p rate
  haveI : IsFiniteMeasure ν := by unfold ν markedFiniteLaw; infer_instance
  have hleft : (∫ z, f (unsignedKey z) ∂μ) = (μ.map unsignedKey).real S := by
    rw [← integral_map (measurable_of_countable unsignedKey).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable]
    exact integral_indicator_one hS
  have hright : (∫ w, f (k w) ∂ν) = (ν.map k).real S := by
    rw [← integral_map (measurable_of_countable k).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable]
    exact integral_indicator_one hS
  have he : (∫ z, f (unsignedKey z) ∂μ) = ∫ w, f (k w) ∂ν := by
    rw [integral_physicalReportLaw]
    exact unsigned_report_payoff_eq_marked rate f
  rw [hleft,hright] at he
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans
    ((congrArg ENNReal.ofReal he).trans (ENNReal.ofReal_toReal (measure_ne_top _ _)))

/-- The probability of an actual unsigned bad report is its probability
under the original marked-and-cut law. -/
theorem physical_bad_report_mass (rate : I) (bad : Set (UnsignedCutReport sites)) :
    physicalReportLaw (p := p) (selectCore := selectCore) rate (unsignedKey ⁻¹' bad) =
      markedFiniteLaw sites p rate (markedUnsignedKey (selectCore := selectCore) ⁻¹' bad) := by
  have hb : MeasurableSet bad := MeasurableSet.of_discrete
  rw [← Measure.map_apply (measurable_of_countable unsignedKey) hb,
    physicalReportLaw_map_unsigned, Measure.map_apply (measurable_of_countable _) hb]

theorem physicalReportLaw_map_cut (rate : I) :
    (physicalReportLaw (p := p) (selectCore := selectCore) rate).map
      (fun z => z.cut) = cutLaw sites rate := by
  let cut (z : UnsignedCutReport sites) := z.1
  have hc : (fun z : Moments.PositiveMomentReport sites p selectCore => z.cut) =
      cut ∘ unsignedKey := rfl
  rw [hc, ← Measure.map_map (measurable_of_countable cut) (measurable_of_countable unsignedKey),
    physicalReportLaw_map_unsigned,
    Measure.map_map (measurable_of_countable cut) (measurable_of_countable markedUnsignedKey)]
  change (markedFiniteLaw sites p rate).map Prod.snd = _
  rw [markedFiniteLaw,Measure.map_snd_prod,measure_univ,one_smul]

/-- A bad-report score keeps its original event mass and the second
moment of the same physical report observable. -/
theorem original_bad_report_score_le (rate : I) (bad : Set (UnsignedCutReport sites))
    (f : Moments.PositiveMomentReport sites p selectCore → ℝ) :
    |∑ z, z.mass rate * (if unsignedKey z ∈ bad then f z else 0)| ≤
      √((markedFiniteLaw sites p rate).real (markedUnsignedKey (selectCore := selectCore) ⁻¹' bad)) *
        √(∑ z, z.mass rate * (f z)^2) := by
  let μ := physicalReportLaw (p := p) (selectCore := selectCore) rate
  let S := unsignedKey (p := p) (selectCore := selectCore) ⁻¹' bad
  let X (z : Moments.PositiveMomentReport sites p selectCore) := if unsignedKey z ∈ bad then f z else 0
  let Y (_ : Moments.PositiveMomentReport sites p selectCore) : ℝ := 0
  haveI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (physicalReportLaw rate))
  have hi (g : Moments.PositiveMomentReport sites p selectCore → ℝ) : Integrable g μ :=
    (SimpleFunc.ofFinite g).integrable_of_isFiniteMeasure
  have hm : MemLp (fun z => X z - Y z) 2 μ := MemLp.of_discrete
  have hs : ∀ᵐ z ∂μ, z ∉ S → X z = Y z :=
    Filter.Eventually.of_forall fun z hz => if_neg hz
  have h := affine_score_coupling_error X Y S MeasurableSet.of_discrete (hi _) (hi _) hm hs
  have hmass : μ.real S =
      (markedFiniteLaw sites p rate).real (markedUnsignedKey (selectCore := selectCore) ⁻¹' bad) :=
    congrArg ENNReal.toReal (physical_bad_report_mass (p := p) (selectCore := selectCore) rate bad)
  rw [hmass] at h
  have hs' : (∫ z, (X z - Y z)^2 ∂μ) ≤ ∫ z, f z ^ 2 ∂μ := by
    apply integral_mono (hi _) (hi _)
    intro z
    by_cases hz : unsignedKey z ∈ bad
    · simp [X,Y,hz]
    · simpa [X,Y,hz] using sq_nonneg (f z)
  have hh := h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs') (Real.sqrt_nonneg _))
  change |(∫ z, X z ∂physicalReportLaw rate) - ∫ z, Y z ∂physicalReportLaw rate| ≤
    _ * √(∫ z, (f z)^2 ∂physicalReportLaw rate) at hh
  simpa only [integral_physicalReportLaw,X,Y,mul_zero,Finset.sum_const_zero,sub_zero] using hh

/-- The true uniform-site bulk trial payoff attached to a signed report. -/
def reportBulkTrial (z : Moments.PositiveMomentReport sites p selectCore) (axis : Fin d) (K : ℕ) : ℝ :=
  (∑ x : sites, CutVolume.bulkTrialAt z.volume z.environment z.core z.signs axis p K x) /
    sites.card / p

theorem reportBulkTrial_sq_le (z : Moments.PositiveMomentReport sites p selectCore)
    (axis : Fin d) (K : ℕ) (hp : 0 < p) (hn : 0 < sites.card) :
    (reportBulkTrial z axis K)^2 ≤
      ((d : ℝ)*(8+128*(K : ℝ)^4)) * (∑ e, (affineIncrement z axis e)^4) / (sites.card * p^2) := by
  let b (x : sites) := CutVolume.bulkTrialAt z.volume z.environment z.core z.signs axis p K x
  let C := (d : ℝ)*(8+128*(K : ℝ)^4)
  let J := ∑ e, (affineIncrement z axis e)^4
  have hs : (∑ x, (b x)^2) ≤ C * J :=
    CutVolume.physical_bulkTrialAt_sq_le z.volume z.environment z.core z.signs axis p K
  have hc : (∑ x, b x)^2 ≤ (sites.card : ℝ) * ∑ x, (b x)^2 := by
    simpa only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,Fintype.card_coe] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : sites => (1 : ℝ)) b
  have hn' : 0 < (sites.card : ℝ) := by exact_mod_cast hn
  change ((∑ x, b x) / (sites.card : ℝ) / p)^2 ≤ C * J / (sites.card * p^2)
  rw [div_pow,div_pow,div_div]
  calc
    _ ≤ (sites.card * (C * J)) / ((sites.card : ℝ)^2 * p^2) :=
      div_le_div_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_left hs hn'.le)) (by positivity)
    _ = _ := by field_simp

/-- The physical bulk term lost on an excluded report is charged to
the actual fourth increment moment and the original bad-report mass. -/
theorem original_bad_report_bulkTrial_le (rate : I) (bad : Set (UnsignedCutReport sites))
    (axis : Fin d) (K : ℕ) (hp : 0 < p) (hn : 0 < sites.card) :
    |∑ z : Moments.PositiveMomentReport sites p selectCore,
        z.mass rate * (if unsignedKey z ∈ bad then reportBulkTrial z axis K else 0)| ≤
      √((markedFiniteLaw sites p rate).real (markedUnsignedKey (selectCore := selectCore) ⁻¹' bad)) *
        √(∑ z : Moments.PositiveMomentReport sites p selectCore,
          z.mass rate * (((d : ℝ)*(8+128*(K : ℝ)^4)) * (∑ e, (affineIncrement z axis e)^4) /
            (sites.card * p^2))) := by
  apply (original_bad_report_score_le rate bad (fun z => reportBulkTrial z axis K)).trans
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Finset.sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (reportBulkTrial_sq_le z axis K hp hn) (z.mass_nonneg rate)))
    (Real.sqrt_nonneg _)


/-- The actual terminal flux cost used in the dual bound on a signed
report. The sum includes cut terminals and the exterior of the cube. -/
def reportBoundaryFlux (z : Moments.PositiveMomentReport sites p selectCore)
    (axis : Fin d) (K : ℕ) : ℝ :=
  ∑ e ∈ z.graph.boundaryEdges,
    (z.graph.fluxWeight (affineIncrement z axis) (trial z.graph (affineIncrement z axis) K) e)^2

theorem original_report_boundaryFlux_le {side : ℕ} (axis : Fin d) (rate : I) (K : ℕ)
    (keep : ∀ c : CutSample (cube d side), BoxFlags (sampleVolume (cube d side) c) →
      BoxBits (sampleVolume (cube d side) c) → Finset (Site d)) (hp : 0 < p) :
    let sites := cube d side
    let Ω := Moments.PositiveMomentReport sites p keep
    (∑ z : Ω, z.mass rate * reportBoundaryFlux z axis K) / (p * sites.card) ≤
      (√((exteriorPortCount sites : ℝ) / sites.card + (2*d : ℕ) * (rate : ℝ)) *
        √((1/2 + 8 * (K : ℝ)^4) * ((∑ z : Ω,
          z.mass rate * ∑ e, (affineIncrement z axis e)^4) / (sites.card : ℝ)))) / p := by
  intro sites Ω
  have h := normalized_trial_boundary_le
    (physicalReportLaw (p := p) (selectCore := keep) rate)
    d side K p hp rate (fun z : Ω => z.cut) (physicalReportLaw_map_cut rate)
    (fun z => z.environment) (fun z => z.core) (fun z => z.signs) axis
  dsimp only at h
  simp only [integral_physicalReportLaw] at h
  exact h

/-- Separate the actual bulk trial from the boundary contribution while
retaining the same exact report weights used for the affine comparison. -/
theorem original_report_bulkTrial_comparison {side : ℕ} (axis : Fin d) (rate : I) (K : ℕ)
    (keep : ∀ c : CutSample (cube d side), BoxFlags (sampleVolume (cube d side) c) →
      BoxBits (sampleVolume (cube d side) c) → Finset (Site d)) (hp : 0 < p) :
    let sites := cube d side
    let Ω := Moments.PositiveMomentReport sites p keep
    let bulk (z : Ω) :=
      (∑ x : sites, CutVolume.bulkTrialAt z.volume z.environment z.core z.signs axis p K x) /
        sites.card / p
    let B := ∑ z : Ω, z.mass rate * bulk z
    let A := annealedTrial (p := p) (selectCore := keep) axis rate K
    0 ≤ A - B ∧ A - B ≤
      (√((exteriorPortCount sites : ℝ) / sites.card + (2*d : ℕ) * (rate : ℝ)) *
        √((8 + 128 * (K : ℝ)^4) * ((∑ z : Ω,
          z.mass rate * ∑ e, (affineIncrement z axis e)^4) / (sites.card : ℝ)))) / p := by
  intro sites Ω bulk B A
  have h := annealed_bulkTrial_comparison
    (physicalReportLaw (p := p) (selectCore := keep) rate)
    d side K p hp rate (fun z : Ω => z.cut) (physicalReportLaw_map_cut rate)
    (fun z => z.environment) (fun z => z.core) (fun z => z.signs) axis
  dsimp only at h
  simp only [integral_physicalReportLaw] at h
  exact h

end
end LorentzMirror.Affine.PositiveMomentReport
