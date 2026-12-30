module

public import Lorentz.Transport.InsertionAtomDecomposition
public import Lorentz.Transport.ChosenRemovalLayout

@[expose] public section

namespace Lorentz.Transport

open Exposure Network.PhysicalEnergy ScaleParameterBudget MeasureTheory Set
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

/-- Read the chosen physical square from a completed insertion atom and
its clock coordinates. The full field and nomination record are fixed
within the chart, while the active mask can vary with the clocks. -/
noncomputable def chosenInsertionAtomSample (input : EnergyInput q hq n j) (s : ℝ)
    (a : InsertionLawAtom input.tile input.sites) (t : Center q hq n j ⊕ Center q hq n j → ℝ) :
    SquareSample (square input.anchor (energyRadius n j)) :=
  SquareSample.fromExposure input.sites _ input.exterior Finset.univ
    (centerDistance q hq n input.anchor j) (proximity q hq n j)
    (startTime q hq n j) s (alpha q hq n j) (a.chart t)

theorem measurable_chosenInsertionAtomSample (input : EnergyInput q hq n j) {s : ℝ}
    (hs : startTime q hq n j ≤ s) (hm : 0 < moderate q hq n j)
    (a : InsertionLawAtom input.tile input.sites) :
    Measurable (chosenInsertionAtomSample input s a) :=
  (SquareSample.measurable_fromExposure _ _ _ _ _ _ _ _ _
    hs (proximity_mono q hq n hm) (proximity_nonneg q hq n hm s) (alpha_nonneg q hq n j)).comp
      a.measurable_chart

/-- Recombining all clock sections of the actual insertion atoms
preserves the chosen physical test, including its energy. -/
theorem chosenPhysical_lintegral_insertionAtoms (input : EnergyInput q hq n j) {s : ℝ}
    (hs : startTime q hq n j ≤ s) (hm : 0 < moderate q hq n j)
    (f : SquareSample (square input.anchor (energyRadius n j)) → ℝ≥0∞) :
    (∫⁻ x, f x ∂input.law s) = ∑ a : InsertionLawAtom input.tile input.sites,
      insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination *
        ∫⁻ t in a.clockFiber (startTime q hq n j), f (chosenInsertionAtomSample input s a t)
          ∂clockLaw (Center q hq n j) := by
  let inside := square input.anchor (energyRadius n j)
  let sample := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
    (centerDistance q hq n input.anchor j) (proximity q hq n j)
    (startTime q hq n j) s (alpha q hq n j)
  have hsample : Measurable sample := SquareSample.measurable_fromExposure _ _ _ _ _ _ _ _ _
    hs (proximity_mono q hq n hm) (proximity_nonneg q hq n hm s) (alpha_nonneg q hq n j)
  have hf : Measurable f := measurable_of_finite _
  have hl := insertionSampledLaw_physicalEnergyLaw input.sites inside input.exterior input.tile q hq
    input.mass input.cap Finset.univ (centerDistance q hq n input.anchor j) (proximity q hq n j)
    (startTime q hq n j) s (alpha q hq n j) hs (proximity_mono q hq n hm)
      (proximity_nonneg q hq n hm s) (alpha_nonneg q hq n j)
  change Measure.map sample _ = input.law s at hl
  rw [← hl,lintegral_map hf hsample]
  exact lintegral_insertionSampledLaw_atoms input.sites input.exterior input.tile q hq input.mass
    input.cap (startTime q hq n j) (f ∘ sample) (hf.comp hsample)

/-- The actual sum of singleton-head star charges is controlled
pointwise by twice the subtracted physical energy. -/
theorem sum_singleton_physicalStars_le_two_D {inside : Finset Vertex}
    (geo : Geometry) (exterior : Config) (x : SquareSample inside) :
    (∑ y ∈ inside, physicalRegionalStar geo exterior {y} x) ≤
      2 * D (inside := inside) (active := x.active) geo (x.field exterior) := by
  classical
  unfold physicalRegionalStar
  simp only [Finset.sum_filter,Finset.mem_singleton]
  rw [Finset.sum_comm]
  refine le_trans (le_of_eq ?_) (sum_H_le_two_D geo _)
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single a.val]
  · simp
  · exact fun i _ hi ↦ if_neg (Ne.symm hi)
  · exact fun h ↦ (h (Finset.mem_inter.mp a.property).1).elim

/-- The total expected output star cost, recombined over all sampled
atoms and routed by the actual identity of each active head. -/
theorem chosenOutputStars_atoms_le (input : EnergyInput q hq n j) {s : ℝ}
    (hs : startTime q hq n j ≤ s) (hm : 0 < moderate q hq n j) :
    let inside := square input.anchor (energyRadius n j)
    let geo := energyGeometry q hq n input.anchor j
    (∑ a : InsertionLawAtom input.tile input.sites,
      insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination *
        ∑ y ∈ inside, ∫⁻ t in a.clockFiber (startTime q hq n j),
          ENNReal.ofReal (physicalRegionalStar geo input.exterior {y}
            (chosenInsertionAtomSample input s a t)) ∂clockLaw (Center q hq n j)) ≤
      ENNReal.ofReal (2 * input.expectedEnergy s) := by
  classical
  intro inside geo
  let point (y : Vertex) (x : SquareSample inside) :=
    ENNReal.ofReal (physicalRegionalStar geo input.exterior {y} x)
  let F (x : SquareSample inside) := x.fullEnergy geo input.exterior
  let : IsProbabilityMeasure (input.law s) := input.law_probability hm hs
  have hsum (a : InsertionLawAtom input.tile input.sites) :
      (∑ y ∈ inside, ∫⁻ t in a.clockFiber (startTime q hq n j), point y (chosenInsertionAtomSample input s a t)
        ∂clockLaw (Center q hq n j)) =
        ∫⁻ t in a.clockFiber (startTime q hq n j), ∑ y ∈ inside, point y (chosenInsertionAtomSample input s a t)
          ∂clockLaw (Center q hq n j) :=
    (lintegral_finsetSum inside (fun y _ ↦ (measurable_of_finite (point y)).comp
      (measurable_chosenInsertionAtomSample input hs hm a))).symm
  change (∑ a : InsertionLawAtom input.tile input.sites, _ * ∑ y ∈ inside, ∫⁻ t in a.clockFiber _,
    point y (chosenInsertionAtomSample input s a t) ∂clockLaw _) ≤ _
  simp_rw [hsum]
  rw [← chosenPhysical_lintegral_insertionAtoms input hs hm (fun x ↦ ∑ y ∈ inside, point y x)]
  have hpoint (y : Vertex) (x : SquareSample inside) :
      0 ≤ physicalRegionalStar geo input.exterior {y} x := by
    unfold physicalRegionalStar H activeStar stepSq
    positivity
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (2*F x) ∂input.law s := by
      apply lintegral_mono
      intro x
      unfold point
      dsimp only
      rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hpoint y x)]
      apply ENNReal.ofReal_le_ofReal
      apply (sum_singleton_physicalStars_le_two_D geo input.exterior x).trans
      unfold F SquareSample.fullEnergy Network.PhysicalEnergy.F
      linarith
    _ = _ := by
      have hF (x : SquareSample inside) : 0 ≤ F x := zero_le_one.trans (one_le_F geo (x.field input.exterior))
      rw [← ofReal_integral_eq_lintegral_ofReal (SquareSample.integrable (fun x ↦ 2 * F x))
        (ae_of_all _ (fun x ↦ mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (hF x))),integral_const_mul]
      rfl


/-- The completed-output test can read exterior pairings on its finite
extension and the actual clock data. Dropping unused nominations
preserves their joint law with the physical active record. -/
theorem insertionSampledLaw_completedOutputJoint (input : EnergyInput q hq n j) {s : ℝ}
    (hs : startTime q hq n j ≤ s) (hm : 0 < moderate q hq n j) :
    let inside := square input.anchor (energyRadius n j)
    let sample := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
      (centerDistance q hq n input.anchor j) (proximity q hq n j)
      (startTime q hq n j) s (alpha q hq n j)
    let read (o : ExposureOutcome (Center q hq n j) input.sites) := (o.1,sample o,o.2.2)
    let μ := finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap
    (μ.map (insertionSampledOutcome (startTime q hq n j))).map read = μ.map read := by
  intro inside sample read μ
  have hsample : Measurable sample := SquareSample.measurable_fromExposure _ _ _ _ _ _ _ _ _
    hs (proximity_mono q hq n hm) (proximity_nonneg q hq n hm s) (alpha_nonneg q hq n j)
  have hread : Measurable read := measurable_fst.prodMk (hsample.prodMk (measurable_snd.comp measurable_snd))
  have he : read ∘ insertionSampledOutcome (startTime q hq n j) = read := by
    funext o
    have hSample : sample (insertionSampledOutcome (startTime q hq n j) o) = sample o :=
      squareSample_insertionSampledOutcome input.sites inside input.exterior Finset.univ
        (centerDistance q hq n input.anchor j) (proximity q hq n j) (startTime q hq n j)
        s (alpha q hq n j) hs o
    exact congrArg (fun z : SquareSample inside ↦ (o.1,z,o.2.2)) hSample
  rw [Measure.map_map hread (measurable_insertionSampledOutcome _),he]

/-- Recombine the insertion atoms for scores that inspect both the
entire padded field and the active energy mask. In particular this
allows fixed boundary stubs to traverse outside the energy square. -/
theorem chosenCompleted_lintegral_insertionAtoms (input : EnergyInput q hq n j) {s : ℝ}
    (hs : startTime q hq n j ≤ s) (hm : 0 < moderate q hq n j)
    (f : (input.sites → Pairing) → SquareSample (square input.anchor (energyRadius n j)) → ℝ≥0∞) :
    let inside := square input.anchor (energyRadius n j)
    let μ := finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap
    let sample := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
      (centerDistance q hq n input.anchor j) (proximity q hq n j)
      (startTime q hq n j) s (alpha q hq n j)
    (∫⁻ o, f o.1 (sample o) ∂μ) = ∑ a : InsertionLawAtom input.tile input.sites,
      insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination *
        ∫⁻ t in a.clockFiber (startTime q hq n j), f a.field (chosenInsertionAtomSample input s a t)
          ∂clockLaw (Center q hq n j) := by
  intro inside μ sample
  let read (o : ExposureOutcome (Center q hq n j) input.sites) := (o.1,sample o,o.2.2)
  let g : (input.sites → Pairing) × SquareSample inside × (Center q hq n j ⊕ Center q hq n j → ℝ) →
      ℝ≥0∞ := fun p ↦ f p.1 p.2.1
  have hsample : Measurable sample := SquareSample.measurable_fromExposure _ _ _ _ _ _ _ _ _
    hs (proximity_mono q hq n hm) (proximity_nonneg q hq n hm s) (alpha_nonneg q hq n j)
  have hread : Measurable read := measurable_fst.prodMk
    (hsample.prodMk (measurable_snd.comp measurable_snd))
  have hg : Measurable g := (measurable_of_finite (fun p : (input.sites → Pairing) × SquareSample inside ↦ f p.1 p.2)).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hlaw := insertionSampledLaw_completedOutputJoint input hs hm
  change (μ.map (insertionSampledOutcome (startTime q hq n j))).map read = μ.map read at hlaw
  change (∫⁻ o, g (read o) ∂μ) = _
  rw [← lintegral_map hg hread,← hlaw,lintegral_map hg hread]
  exact lintegral_insertionSampledLaw_atoms input.sites input.exterior input.tile q hq input.mass
    input.cap (startTime q hq n j) (g ∘ read) (hg.comp hread)

end Lorentz.Transport
