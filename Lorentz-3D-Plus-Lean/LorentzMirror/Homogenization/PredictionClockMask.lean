import LorentzMirror.Homogenization.PhysicalClockJointLaw
import LorentzMirror.Homogenization.RareRoot.GeometryCoupling
import LorentzMirror.Homogenization.RareRoot.RootedProjection
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal unitInterval Topology

namespace LorentzMirror.Homogenization

open Moments Retention
noncomputable section
variable {d b : ℕ} [NeZero b]

/-- The geometric readout of the actual marked, signed and cut sample. -/
def predictionGeometry (z : RootedSignedSample b d) : CutSampleSpace d :=
  (sampleMatching z.1,sampleCut z.1)

theorem measurable_predictionGeometry : Measurable (predictionGeometry (b := b) (d := d)) :=
  measurable_fst.comp (rootedDoubleSourceProjection_preserves (b := b) (d := d) 0 0).measurable

def predictionEscapingGate (a : State d) (rank : State d → ℕ) : Set (RootedSignedSample b d) :=
  rootedDoubleSourceProjection ⁻¹' escapingDoubleSource a rank

/-- The original two-source law and the further physical escape event. -/
def predictionDoubleSourceLaw (p : ℝ) (rate : I) (a : State d) (rank : State d → ℕ) :
    Measure (RootedSignedSample b d) :=
  ProbabilityTheory.cond (rootedSignedLaw b d p rate)
    (rootedDoubleSourceProjection ⁻¹' doubleSourceEvent a rank)

def predictionEscapeEvent (a : State d) : Set (RootedSignedSample b d) :=
  predictionGeometry ⁻¹' {z | Nonreturning z.1 a}

theorem measurableSet_predictionEscapeEvent (a : State d) :
    MeasurableSet (predictionEscapeEvent (b := b) a) :=
  measurable_predictionGeometry (measurable_fst (measurableSet_nonreturning a))

theorem predictionDoubleSourceLaw_escaping_cond (p : ℝ) (rate : I) (a : State d) (rank : State d → ℕ) :
    ProbabilityTheory.cond (predictionDoubleSourceLaw (b := b) p rate a rank) (predictionEscapeEvent a) =
      ProbabilityTheory.cond (rootedSignedLaw b d p rate) (predictionEscapingGate a rank) := by
  let π := rootedDoubleSourceProjection (b := b) (d := d)
  have hD := (rootedDoubleSourceProjection_preserves (d := d) (b := b) p rate).measurable
    (measurableSet_doubleSourceEvent a rank)
  have : IsProbabilityMeasure (rootedSignedLaw b d p rate) := by
    unfold rootedSignedLaw gridDigitLaw commonSignLaw
    infer_instance
  unfold predictionDoubleSourceLaw
  rw [cond_cond_eq_cond_inter hD (measurableSet_predictionEscapeEvent a)]
  rfl

/-- The contamination in the actual signed law is precisely the
finite-circuit fraction from (23). -/
theorem predictionDoubleSourceLaw_returning_real (p : ℝ) (rate : I)
    (hr : 0 < (rate : ℝ)) (a : State d) (rank : State d → ℕ)
    (hθ : 0 < (environmentLaw d p).real {ω | Nonreturning ω a}) :
    (predictionDoubleSourceLaw (b := b) p rate a rank).real (predictionEscapeEvent a)ᶜ =
      let rho := ∫ ω, 1 - (1 - (rate : ℝ)) ^ (circuitLength a ω - 1)
        ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω a})
      rho / ((environmentLaw d p).real {ω | Nonreturning ω a} + rho) := by
  let π := rootedDoubleSourceProjection (b := b) (d := d)
  let D := doubleSourceEvent a rank
  let A : Set (DoubleSourceSample d) := {z | Nonreturning z.1.1 a}
  let μ := rootedSignedLaw b d p rate
  let ν := doubleSourceSampleLaw d p rate
  have hp := rootedDoubleSourceProjection_preserves (d := d) (b := b) p rate
  have hD := measurableSet_doubleSourceEvent a rank
  have hA : MeasurableSet A := measurable_fst (measurable_fst (measurableSet_nonreturning a))
  have hmap (S : Set (DoubleSourceSample d)) (hS : MeasurableSet S) : μ (π ⁻¹' S) = ν S :=
    (Measure.map_apply hp.measurable hS).symm.trans (congrArg (fun m : Measure _ => m S) hp.map_eq)
  change (ProbabilityTheory.cond μ (π ⁻¹' D) (π ⁻¹' Aᶜ)).toReal = _
  rw [cond_apply (hp.measurable hD), ← preimage_inter, hmap D hD, hmap _ (hD.inter hA.compl)]
  exact (congrArg ENNReal.toReal (cond_apply (μ := ν) (t := Aᶜ) hD)).symm.trans
    (doubleSourceEvent_cond_returning p a rate hr rank hθ)

/-- The escaping two-source event has the original cut geometry
marginal. All auxiliary digits and all signs are integrated out. -/
theorem predictionEscapingGate_map_geometry (p : ℝ) (rate : I) (hr : 0 < (rate : ℝ))
    (a : State d) (rank : State d → ℕ)
    (hesc : environmentLaw d p {ω | Nonreturning ω a} ≠ 0) :
    (cond (rootedSignedLaw b d p rate) (predictionEscapingGate a rank)).map predictionGeometry =
      cond (cutSampleLaw d p rate) (escapingCutRoot a) := by
  let μ := rootedSignedLaw b d p rate
  let π := rootedDoubleSourceProjection (b := b) (d := d)
  let D := escapingDoubleSource a rank
  let E := cutSampleLaw d p rate
  have hp := rootedDoubleSourceProjection_preserves (d := d) (b := b) p rate
  have hD := measurableSet_escapingDoubleSource a rank
  have hmap : (cond μ (π ⁻¹' D)).map π = cond (doubleSourceSampleLaw d p rate) D := by
    unfold ProbabilityTheory.cond
    rw [Measure.map_smul _ hp.measurable.aemeasurable, ← Measure.restrict_map hp.measurable hD,
      show μ.map π = doubleSourceSampleLaw d p rate from hp.map_eq,
      ← Measure.map_apply hp.measurable hD, hp.map_eq]
  ext F hF
  change ((cond μ (π ⁻¹' D)).map (Prod.fst ∘ π)) F = (cond E (escapingCutRoot a)) F
  rw [← Measure.map_map measurable_fst hp.measurable, hmap, Measure.map_apply measurable_fst hF]
  exact escapingDoubleSource_cond_geometry p a rate hr rank hesc hF

/-- The two actual cut clocks under the escaping signed Palm law have
the claimed exact product with the escape law of the given root state. -/
theorem predictionEscapingGate_map_clocksAt (p : ℝ) (a : State d) (rate : I)
    (hr : 0 < (rate : ℝ)) (hr' : (rate : ℝ) < 1) (rank : State d → ℕ)
    (hesc : environmentLaw d p {ω | Nonreturning ω a} ≠ 0) (s : ℝ) (hs : 0 < s) :
    (cond (rootedSignedLaw b d p rate) (predictionEscapingGate a rank)).map
        (physicalClockReadoutAt a ∘ predictionGeometry) =
      (cond (environmentLaw d p) {ω | Nonreturning ω a}).prod (((expMeasure s).map (exponentialCutSteps s rate)).prod
        ((expMeasure s).map (exponentialCutSteps s rate))) := by
  rw [← Measure.map_map (measurable_physicalClockReadoutAt a) measurable_predictionGeometry,
    predictionEscapingGate_map_geometry p rate hr a rank hesc]
  exact physicalClockReadoutAt_map a p rate hr hr' hesc s hs

/-- The two actual cut clocks under the escaping signed Palm law have
the claimed exact product with the unchanged fixed escape law. -/
theorem predictionEscapingGate_map_clocks (p : ℝ) (hd : 0 < d) (rate : I)
    (hr : 0 < (rate : ℝ)) (hr' : (rate : ℝ) < 1) (rank : State d → ℕ)
    (hesc : environmentLaw d p (escapeEvent hd) ≠ 0) (s : ℝ) (hs : 0 < s) :
    (cond (rootedSignedLaw b d p rate) (predictionEscapingGate (root hd) rank)).map
        (physicalClockReadout hd ∘ predictionGeometry) =
      (escapeLaw p hd).prod (((expMeasure s).map (exponentialCutSteps s rate)).prod
        ((expMeasure s).map (exponentialCutSteps s rate))) := by
  rw [← Measure.map_map (measurable_physicalClockReadout hd) measurable_predictionGeometry,
    predictionEscapingGate_map_geometry p rate hr (root hd) rank hesc]
  exact physicalClockReadout_map hd p rate hr hr' hesc s hs

/-- Removing a mask on the past cut multiplies by its probability,
even if the history test and future readout use the same trajectory. -/
theorem predictionEscapingGate_integral_pastMaskAt (p : ℝ) (a : State d) (rate : I)
    (hr : 0 < (rate : ℝ)) (hr' : (rate : ℝ) < 1) (rank : State d → ℕ)
    (hesc : environmentLaw d p {ω | Nonreturning ω a} ≠ 0)
    (s : ℝ) (hs : 0 < s) (n : ℕ)
    (f : Environment d × ℕ → ℂ) (hf : Measurable f) (R : ℝ)
    (hfb : ∀ z, ‖f z‖ ≤ R) :
    let μ := cond (rootedSignedLaw b d p rate) (predictionEscapingGate a rank)
    let ν := (expMeasure s).map (exponentialCutSteps s rate)
    let read := physicalClockReadoutAt a ∘ predictionGeometry (b := b)
    (∫ z, (Set.Ici n).indicator (fun _ => (1 : ℂ)) (read z).2.1 *
      f ((read z).1,(read z).2.2) ∂μ) =
      (ν.real (Ici n) : ℂ) * ∫ z, f ((read z).1,(read z).2.2) ∂μ := by
  intro μ ν read
  let E := cond (environmentLaw d p) {ω | Nonreturning ω a}
  let Q (z : Environment d × (ℕ × ℕ)) := f (z.1,z.2.2)
  let mask := (Set.Ici n).indicator (fun _ => (1 : ℂ))
  let M (z : Environment d × (ℕ × ℕ)) := mask z.2.1 * Q z
  have hread : Measurable read := (measurable_physicalClockReadoutAt a).comp measurable_predictionGeometry
  have hq : Measurable Q := hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hmask : Measurable mask := measurable_const.indicator measurableSet_Ici
  have hm : Measurable M := (hmask.comp (measurable_fst.comp measurable_snd)).mul hq
  have hmap : μ.map read = E.prod (ν.prod ν) :=
    predictionEscapingGate_map_clocksAt (b := b) p a rate hr hr' rank hesc s hs
  haveI : IsProbabilityMeasure E := ProbabilityTheory.cond_isProbabilityMeasure hesc
  haveI : IsProbabilityMeasure (expMeasure s) := isProbabilityMeasure_expMeasure hs
  haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (measurable_exponentialCutSteps s rate).aemeasurable).mpr inferInstance
  have hqn (z : Environment d × (ℕ × ℕ)) : ‖Q z‖ ≤ R := hfb _
  have hmn (z : Environment d × (ℕ × ℕ)) : ‖M z‖ ≤ R := by
    unfold M mask
    rw [norm_mul]
    have : ‖(Ici n).indicator (fun _ => (1 : ℂ)) z.2.1‖ ≤ 1 := by
      by_cases hz : z.2.1 ∈ Ici n <;> simp [hz]
    exact (mul_le_of_le_one_left (norm_nonneg _) this).trans (hqn z)
  have hqi : Integrable Q (E.prod (ν.prod ν)) :=
    (integrable_const R).mono' hq.aestronglyMeasurable (ae_of_all _ hqn)
  have hmi : Integrable M (E.prod (ν.prod ν)) :=
    (integrable_const R).mono' hm.aestronglyMeasurable (ae_of_all _ hmn)
  change (∫ z, M (read z) ∂μ) = _ * ∫ z, Q (read z) ∂μ
  rw [← integral_map hread.aemeasurable hm.aestronglyMeasurable,
    ← integral_map hread.aemeasurable hq.aestronglyMeasurable, hmap,
    integral_prod M hmi, integral_prod Q hqi]
  rw [← integral_const_mul]
  congr 1
  funext ω
  have he : (∫ k, mask k ∂ν) = (ν.real (Ici n) : ℂ) := by
    rw [show mask = (Ici n).indicator (fun _ => (1 : ℂ)) from rfl,
      integral_indicator measurableSet_Ici,integral_const,Complex.real_smul]
    simp [measureReal_def]
  change (∫ z, mask z.1 * f (ω,z.2) ∂ν.prod ν) =
    (ν.real (Ici n) : ℂ) * (∫ z : ℕ × ℕ, f (ω,z.2) ∂ν.prod ν)
  have hsnd : (∫ z : ℕ × ℕ, f (ω,z.2) ∂ν.prod ν) = ∫ z, f (ω,z) ∂ν := by
    simpa using (integral_fun_snd (μ := ν) (ν := ν) (fun k : ℕ => f (ω,k)))
  rw [integral_prod_mul (μ := ν) (ν := ν) mask (fun k : ℕ => f (ω,k)),he,hsnd]

theorem predictionEscapingGate_integral_pastMask (p : ℝ) (hd : 0 < d) (rate : I)
    (hr : 0 < (rate : ℝ)) (hr' : (rate : ℝ) < 1) (rank : State d → ℕ)
    (hesc : environmentLaw d p (escapeEvent hd) ≠ 0)
    (s : ℝ) (hs : 0 < s) (n : ℕ)
    (f : Environment d × ℕ → ℂ) (hf : Measurable f) (R : ℝ)
    (hfb : ∀ z, ‖f z‖ ≤ R) :
    let μ := cond (rootedSignedLaw b d p rate) (predictionEscapingGate (root hd) rank)
    let ν := (expMeasure s).map (exponentialCutSteps s rate)
    let read := physicalClockReadout hd ∘ predictionGeometry (b := b)
    (∫ z, (Set.Ici n).indicator (fun _ => (1 : ℂ)) (read z).2.1 *
      f ((read z).1,(read z).2.2) ∂μ) =
      (ν.real (Ici n) : ℂ) * ∫ z, f ((read z).1,(read z).2.2) ∂μ :=
  predictionEscapingGate_integral_pastMaskAt p (root hd) rate hr hr' rank hesc s hs n f hf R hfb

end
end LorentzMirror.Homogenization
