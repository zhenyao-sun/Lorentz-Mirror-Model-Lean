import LorentzMirror.Affine.BulkTrial
import LorentzMirror.Affine.OrderedBoundary

open MeasureTheory
open scoped Classical BigOperators unitInterval

namespace LorentzMirror.Affine

open Moments DirectedNetwork

/-- Compare the actual annealed affine trial energy to its uniform-site
observable, with the explicit physical loss at exterior and cut terminals. -/
theorem annealed_bulkTrial_comparison {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (d s K : ℕ) (p : ℝ) (hp : 0 < p) (rate : I)
    (cut : Ω → CutSample (cube d s)) (hcut : μ.map cut = cutLaw (cube d s) rate)
    (ω : Ω → Environment d) (core : Ω → Finset (Site d))
    (signs : ∀ o, (sampleVolume (cube d s) (cut o)).PathSigns (ω o)) (axis : Fin d) :
    let sites := cube d s
    let V (o : Ω) := sampleVolume sites (cut o)
    let O (o : Ω) := (V o).orientationFromSigns (ω o) (core o) (signs o)
    let G (o : Ω) := (V o).directed (ω o) (core o) (O o)
    let a (o : Ω) := CutVolume.increment (V o) (ω o) (core o) (signs o) axis p
    let bulk (o : Ω) :=
      (∑ x : sites, CutVolume.bulkTrialAt (V o) (ω o) (core o) (signs o) axis p K x) /
        sites.card / p
    0 ≤ (∫ o, affineEnergy (G o) (a o) (trial (G o) (a o) K) ∂μ) / (p * sites.card) -
      (∫ o, bulk o ∂μ) ∧
    (∫ o, affineEnergy (G o) (a o) (trial (G o) (a o) K) ∂μ) / (p * sites.card) -
      (∫ o, bulk o ∂μ) ≤
      (√((exteriorPortCount sites : ℝ) / sites.card + (2*d : ℕ) * (rate : ℝ)) *
        √((8 + 128 * (K : ℝ)^4) * ((∫ o, ∑ e, (a o e)^4 ∂μ) / (sites.card : ℝ)))) / p := by
  let sites := cube d s
  let V (o : Ω) := sampleVolume sites (cut o)
  let O (o : Ω) := (V o).orientationFromSigns (ω o) (core o) (signs o)
  let G (o : Ω) := (V o).directed (ω o) (core o) (O o)
  let a (o : Ω) := CutVolume.increment (V o) (ω o) (core o) (signs o) axis p
  let bulk (o : Ω) :=
    (∑ x : sites, CutVolume.bulkTrialAt (V o) (ω o) (core o) (signs o) axis p K x) /
      sites.card / p
  let terminal (o : Ω) := ∑ e ∈ (G o).boundaryEdges, (corrected (G o) (a o) (trial (G o) (a o) K) e)^2
  let E (o : Ω) := affineEnergy (G o) (a o) (trial (G o) (a o) K)
  let den : ℝ := p * sites.card
  have hi (v : Ω → ℝ) : Integrable v μ := (SimpleFunc.ofFinite v).integrable_of_isFiniteMeasure
  have hE : (∫ o, E o ∂μ) / den - (∫ o, bulk o ∂μ) = (∫ o, terminal o ∂μ) / den := by
    have he : (fun o => E o / den) = fun o => bulk o + terminal o / den := by
      funext o
      exact CutVolume.normalized_affineEnergy_eq_uniform_bulkTrial_add_boundary
        (V o) (ω o) (core o) (signs o) axis p K
    calc
      _ = (∫ o, E o / den ∂μ) - (∫ o, bulk o ∂μ) := by simp only [integral_div]
      _ = _ := by
        simp only [he,integral_add (hi _) (hi _),integral_div,add_sub_cancel_left]
  change 0 ≤ (∫ o, E o ∂μ) / den - (∫ o, bulk o ∂μ) ∧
    (∫ o, E o ∂μ) / den - (∫ o, bulk o ∂μ) ≤ _
  rw [hE]
  refine ⟨div_nonneg (integral_nonneg (fun o => Finset.sum_nonneg
    (fun e _ => sq_nonneg _))) (by positivity),?_⟩
  exact normalized_bulkTrial_boundary_le μ d s K p hp rate cut hcut ω core signs axis

end LorentzMirror.Affine
