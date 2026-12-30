import LorentzMirror.Moments.MarkedSampling
import LorentzMirror.Homogenization.TerminalObservables
import LorentzMirror.Moments.FiniteMoments
import LorentzMirror.Moments.ActualAssignment
import LorentzMirror.Escape.Retention.FairPhysicalExposure

namespace LorentzMirror.Moments

open MeasureTheory ProbabilityTheory
open scoped unitInterval BigOperators Classical ENNReal

variable {d : ℕ}

/-- Forgetting the marks in the actual finite marked-and-cut sample
preserves the terminal moment under the frozen law. -/
theorem expectedTerminalMoment_eq_marked (V : Finset (Site d)) (r p : ℝ) (rate : I) :
    expectedTerminalMoment V r p rate =
      ∫ z, sampledTerminalMoment V r (fun x => (z.1 x).2, z.2)
        ∂markedFiniteLaw V p rate := by
  unfold expectedTerminalMoment
  let f : MarkedSample V × CutSample V → FiniteSample V :=
    Prod.map (fun z : MarkedSample V => fun x => (z x).2) id
  have hf : Measurable f := measurable_of_countable f
  have hm : (markedFiniteLaw V p rate).map f = finiteLaw V p rate :=
    markedFiniteLaw_map_forget V p rate
  rw [← hm]
  exact integral_map hf.aemeasurable (measurable_of_countable _).aestronglyMeasurable

/-- The actual terminal moment is unchanged when the finite product
experiment is augmented by the independent fair physical path signs.
The inner law uses the given cut labels and is sampled after the cuts. -/
theorem expectedTerminalMoment_eq_fairProfile (V : Finset (Site d)) (r p : ℝ) (rate : I) :
    expectedTerminalMoment V r p rate =
      ∫ c, ∫ w : Retention.FairProfile V (sampleVolume V c).cuts,
        (sampleVolume V c).terminalMoment (Retention.profileEnvironment V w.1) r
          ∂Retention.fairProfileLaw V (sampleVolume V c).cuts p
        ∂cutLaw V rate := by
  let f (z : MarkedSample V × CutSample V) :=
    sampledTerminalMoment V r (fun x => (z.1 x).2, z.2)
  rw [expectedTerminalMoment_eq_marked]
  change (∫ z, f z ∂markedFiniteLaw V p rate) = _
  letI : IsFiniteMeasure (markedFiniteLaw V p rate) := by unfold markedFiniteLaw; infer_instance
  have hi : Integrable f (markedFiniteLaw V p rate) :=
    (SimpleFunc.ofFinite f).integrable_of_isFiniteMeasure
  unfold markedFiniteLaw at hi ⊢
  rw [integral_prod_symm f hi]
  apply integral_congr_ae
  filter_upwards with c
  let g (w : MarkedSample V) :=
    (sampleVolume V c).terminalMoment (Retention.profileEnvironment V w) r
  have he : (Retention.fairProfileLaw V (sampleVolume V c).cuts p).map Sigma.fst =
      markedBoxLaw V p := Retention.fairProfileLaw_map_fst V (sampleVolume V c).cuts p
  change (∫ w, g w ∂markedBoxLaw V p) = _
  rw [← he]
  exact integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable g).aestronglyMeasurable

/-- Decompose the original cut expectation into finite actual fair
exposure fibres. Any finite encoding of the signed report gives this
identity, with its original probability as the fibre weight. -/
theorem expectedTerminalMoment_eq_fairFibreAverage (V : Finset (Site d)) (r p : ℝ) (rate : I)
    {R : CutSample V → Type*} [∀ c, Fintype (R c)]
    [∀ c, MeasurableSpace (R c)] [∀ c, DiscreteMeasurableSpace (R c)]
    (report : ∀ c, Retention.FairProfile V (sampleVolume V c).cuts → R c)
    (hreport : ∀ c, Measurable (report c)) :
    expectedTerminalMoment V r p rate =
      ∫ c, ∑ b : R c,
        (Retention.fairProfileLaw V (sampleVolume V c).cuts p).real
            (report c ⁻¹' {b}) *
          ∫ w : Retention.FairProfile V (sampleVolume V c).cuts,
            (sampleVolume V c).terminalMoment (Retention.profileEnvironment V w.1) r
            ∂ProbabilityTheory.cond (Retention.fairProfileLaw V (sampleVolume V c).cuts p)
              (report c ⁻¹' {b})
        ∂cutLaw V rate := by
  rw [expectedTerminalMoment_eq_fairProfile]
  apply integral_congr_ae
  filter_upwards with c
  let μ := Retention.fairProfileLaw V (sampleVolume V c).cuts p
  let g (w : Retention.FairProfile V (sampleVolume V c).cuts) :=
    (sampleVolume V c).terminalMoment (Retention.profileEnvironment V w.1) r
  have hmap : μ.map Sigma.fst = markedBoxLaw V p :=
    Retention.fairProfileLaw_map_fst V (sampleVolume V c).cuts p
  have hμ : μ Set.univ = 1 := by
    have h := congrArg (fun ν : Measure (MarkedSample V) => ν Set.univ) hmap
    simpa [Measure.map_apply (show Measurable (Sigma.fst :
      Retention.FairProfile V (sampleVolume V c).cuts → MarkedSample V) from fun _ _ => trivial)
      MeasurableSet.univ] using h
  letI : IsProbabilityMeasure μ := ⟨hμ⟩
  have hpart := sum_meas_smul_cond_fiber (hreport c) μ
  have hint : ∀ b : R c, Integrable g
      (μ (report c ⁻¹' {b}) • ProbabilityTheory.cond μ (report c ⁻¹' {b})) := by
    intro b
    exact ((SimpleFunc.ofFinite g).integrable_of_isFiniteMeasure (μ :=
      ProbabilityTheory.cond μ (report c ⁻¹' {b}))).smul_measure (measure_ne_top _ _)
  change (∫ w, g w ∂μ) = ∑ b, μ.real (report c ⁻¹' {b}) *
    ∫ w, g w ∂ProbabilityTheory.cond μ (report c ⁻¹' {b})
  calc
    _ = ∫ w, g w ∂(∑ b, μ (report c ⁻¹' {b}) • ProbabilityTheory.cond μ (report c ⁻¹' {b})) :=
      congrArg (fun ν => ∫ w, g w ∂ν) hpart.symm
    _ = _ := by
      rw [integral_finsetSum_measure (fun b _ => hint b)]
      simp only [integral_smul_measure, smul_eq_mul, measureReal_def]

end LorentzMirror.Moments
