module

public import Lorentz.Transport.DepthOutputLaw
public import Lorentz.Transport.InsertionPhysicalMeasure

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry MeasureTheory Network Network.PhysicalEnergy ScaleParameterBudget
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

/-- A fixed-network statistic can be integrated under the chosen
energy law with its uniform per-record budget. -/
theorem chosenCompletedScore_le (input : EnergyInput q hq n j)
    (hanchor : input.anchor = 0) (hb : selectedMeshIndex q hq n j ≤ n j)
    (hpad : square 0 (1024 * 2^(n j)) ⊆ input.sites)
    (htile : ∀ (i : Center q hq n j) x, x ∈ (input.tile i).sites →
      dist (ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint
        x.toPoint ≤ mesh q hq n j)
    (hM : 1 ≤ moderate q hq n j) (hα : alpha q hq n j ≤ 1/4)
    {s : ℝ} (hs : startTime q hq n j ≤ s) (C : ℝ) (hC : 0 ≤ C)
    (score : (active : Finset Vertex) → Config →
      (↥(square input.anchor (energyRadius n j) ∩ active) → Pairing) → ℝ)
    (hmean : ∀ active base, (∫ p, score active base p ∂ProbabilityTheory.uniformOn Set.univ) ≤
      C * D (inside := square input.anchor (energyRadius n j)) (active := active)
        (energyGeometry q hq n input.anchor j) base) :
    let μ := finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap
    let inside := square input.anchor (energyRadius n j)
    let geo := energyGeometry q hq n input.anchor j
    let sample (o : ExposureOutcome (Center q hq n j) input.sites) := SquareSample.fromExposure
      input.sites inside input.exterior Finset.univ (centerDistance q hq n input.anchor j)
      (proximity q hq n j) (startTime q hq n j) s (alpha q hq n j) o
    (∫ o, score (sample o).active
      (depthReference (inside ∩ (sample o).active) (fill input.sites input.exterior o.1))
      (fun x ↦ fill input.sites input.exterior o.1 x.val) ∂μ) ≤ C * input.expectedEnergy s := by
  classical
  intro μ inside geo sample
  let layout := chosenRemovalLayout input htile
  let center (i : Center q hq n j) :=
    (ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint
  let radius := mesh q hq n j
  let T : ClockTest (Center q hq n j) := ⟨centerDistance q hq n input.anchor j,
    proximity q hq n j,startTime q hq n j,s,alpha q hq n j,fun _ ↦ none,input.exterior,inside⟩
  let M := moderate q hq n j
  have hm : 0 < M := zero_lt_one.trans_le hM
  have hlayout : layout.sites = input.sites :=
    chosenRemovalLayout_sites input htile (chosenEnergy_tile_subset_sites input hanchor hb hpad htile)
  have hmono := proximity_mono q hq n hm
  have hg := proximity_nonneg q hq n hm s
  have hα₀ := alpha_nonneg q hq n j
  have hbound := finiteExposure_completedScore_le layout input.sites hlayout input.exterior inside
    T center radius rfl (chosenCenterDistance_eq_dist input.anchor)
    (by unfold radius mesh; exact one_le_pow₀ (by norm_num))
    (fun i k h ↦ chosenCenter_spacing input.anchor h) htile hs hmono hg hα₀ hα
    geo C score hmean q hq input.mass input.cap
  let E (o : ExposureOutcome (Center q hq n j) input.sites) :=
    D (inside := inside) (active := (sample o).active) geo (fill input.sites input.exterior o.1)
  have he (o) : E o ≤ (sample o).fullEnergy geo input.exterior := by
    have h := outputEnergy_D_eq_of_visible
      (inside := inside) (active := (sample o).active)
      (ω := (sample o).field input.exterior) (η := fill input.sites input.exterior o.1)
      (fun x hx ↦ SquareSample.fromExposure_field_eq_of_mem _ _ _ _ _ _ _ _ _ o (Finset.mem_sdiff.mp hx).1) geo
    change E o ≤ 1 + D (inside := inside) (active := (sample o).active) geo ((sample o).field input.exterior)
    rw [h]
    unfold E
    linarith
  have hsample : Measurable sample := SquareSample.measurable_fromExposure _ _ _ _ _ _ _ _ _ hs hmono hg hα₀
  let : IsProbabilityMeasure (input.law s) := input.law_probability hm hs
  have hlaw : μ.map sample = input.law s := rfl
  let : IsProbabilityMeasure (μ.map sample) := by rw [hlaw]; infer_instance
  let : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_of_map hsample.aemeasurable
  have hint (f : SquareSample inside → ℝ) : Integrable (f ∘ sample) μ :=
    integrable_finite_test μ sample hsample f
  have hintE : Integrable E μ := integrable_finite_test μ (fun o ↦ (o.1,sample o))
    (measurable_fst.prodMk hsample)
    (fun p ↦ D (inside := inside) (active := p.2.active) geo (fill input.sites input.exterior p.1))
  have hEnergy : (∫ o, E o ∂μ) ≤ input.expectedEnergy s := by
    have h := integral_mono hintE (hint (SquareSample.fullEnergy geo input.exterior)) he
    exact h.trans_eq (integral_map hsample.aemeasurable
      (SquareSample.integrable (μ := μ.map sample) (SquareSample.fullEnergy geo input.exterior)).aestronglyMeasurable).symm
  exact hbound.trans (mul_le_mul_of_nonneg_left hEnergy hC)

/-- The canonical slab-score budget holds under the same chosen energy
law as the insertion atoms. The factor is uniform in the scale and
number of rows and uses the actual logarithmic stopping cap. -/
theorem chosenCompletedDepthSlabs_le (input : EnergyInput q hq n j)
    (hanchor : input.anchor = 0) (hb : selectedMeshIndex q hq n j ≤ n j)
    (hpad : square 0 (1024 * 2^(n j)) ⊆ input.sites)
    (htile : ∀ (i : Center q hq n j) x, x ∈ (input.tile i).sites →
      dist (ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint
        x.toPoint ≤ mesh q hq n j)
    (hM : 1 ≤ moderate q hq n j) (hα : alpha q hq n j ≤ 1/4)
    {s : ℝ} (hs : startTime q hq n j ≤ s) (axis : Bool) (region : Set Point)
    (r v : ℕ) (hv : 530 ≤ v) (unit : Fin 256) (rows : Finset ℤ) :
    let μ := finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap
    let inside := square input.anchor (energyRadius n j)
    let geo := energyGeometry q hq n input.anchor j
    let sample (o : ExposureOutcome (Center q hq n j) input.sites) := SquareSample.fromExposure
      input.sites inside input.exterior Finset.univ (centerDistance q hq n input.anchor j)
      (proximity q hq n j) (startTime q hq n j) s (alpha q hq n j) o
    (∫ o, ∑ k ∈ rows, completedDepthScore inside (sample o).active geo axis
        (transportDepthSlab r v unit k) (transportSlabDepth v unit k) region
        (depthScoreCap (moderate q hq n j)) (fill input.sites input.exterior o.1) ∂μ) ≤
      (300 * transportLineBound * (2 + (4 / Real.log 3 + 5) / 4)) * input.expectedEnergy s := by
  let inside := square input.anchor (energyRadius n j)
  let geo := energyGeometry q hq n input.anchor j
  let M := moderate q hq n j
  let cap := depthScoreCap M
  let C : ℝ := 300 * transportLineBound * (2 + (4 / Real.log 3 + 5) / 4)
  let score (active : Finset Vertex) (base : Config) (p : ↥(inside ∩ active) → Pairing) :=
    ∑ k ∈ rows, physicalDepthFillingScore (inside := inside) (active := active) geo axis
      (transportDepthSlab r v unit k) (transportSlabDepth v unit k) region base cap p
  have hw : 0 ≤ geo.weak := by change 0 ≤ (M^2)⁻¹; positivity
  have hcap : (cap : ℝ) * geo.weak ≤ 4 / Real.log 3 + 5 :=
    (depthScoreCap_mul_weak_le hM).trans (div_le_self (by positivity) hM)
  have hCoef : 2 + (cap : ℝ) * geo.weak / 4 ≤ 2 + (4 / Real.log 3 + 5) / 4 := by
    linarith only [hcap]
  have hmean (active : Finset Vertex) (base : Config) :
      (∫ p, score active base p ∂ProbabilityTheory.uniformOn Set.univ) ≤
        C * D (inside := inside) (active := active) geo base := by
    refine (depthFillingSlabs_uniform_le inside active geo axis region base r v hv unit rows cap).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCoef (by positivity)) (D_nonneg geo base)
  exact chosenCompletedScore_le input hanchor hb hpad htile hM hα hs C (by unfold C; positivity) score hmean

/-- Recombine the actual atom measures for a score with a uniform
fixed-network expectation bound. -/
theorem chosenCompletedScore_atoms_le (input : EnergyInput q hq n j)
    (hanchor : input.anchor = 0) (hb : selectedMeshIndex q hq n j ≤ n j)
    (hpad : square 0 (1024 * 2^(n j)) ⊆ input.sites)
    (htile : ∀ (i : Center q hq n j) x, x ∈ (input.tile i).sites →
      dist (ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint
        x.toPoint ≤ mesh q hq n j)
    (hM : 1 ≤ moderate q hq n j) (hα : alpha q hq n j ≤ 1/4)
    {s : ℝ} (hs : startTime q hq n j ≤ s) (C : ℝ) (hC : 0 ≤ C)
    (score : (active : Finset Vertex) → Config →
      (↥(square input.anchor (energyRadius n j) ∩ active) → Pairing) → ℝ)
    (hmean : ∀ active base, (∫ p, score active base p ∂ProbabilityTheory.uniformOn Set.univ) ≤
      C * D (inside := square input.anchor (energyRadius n j)) (active := active)
        (energyGeometry q hq n input.anchor j) base)
    (hnon : ∀ active base p, 0 ≤ score active base p) :
    let inside := square input.anchor (energyRadius n j)
    (∑ a : InsertionLawAtom input.tile input.sites,
      insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination *
      ∫⁻ t in a.clockFiber (startTime q hq n j),
        let active := (chosenInsertionAtomSample input s a t).active
        let ω := fill input.sites input.exterior a.field
        ENNReal.ofReal (score active (depthReference (inside ∩ active) ω) (fun x ↦ ω x.val))
          ∂clockLaw (Center q hq n j)) ≤ ENNReal.ofReal (C * input.expectedEnergy s) := by
  classical
  intro inside
  let μ := finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap
  let sample := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
    (centerDistance q hq n input.anchor j) (proximity q hq n j)
    (startTime q hq n j) s (alpha q hq n j)
  let F (p : (input.sites → Pairing) × SquareSample inside) :=
    let ω := fill input.sites input.exterior p.1
    score p.2.active (depthReference (inside ∩ p.2.active) ω) (fun x ↦ ω x.val)
  let read (o : ExposureOutcome (Center q hq n j) input.sites) := (o.1,sample o)
  have hm : 0 < moderate q hq n j := zero_lt_one.trans_le hM
  let : IsProbabilityMeasure (input.law s) := input.law_probability hm hs
  have hsample : Measurable sample := SquareSample.measurable_fromExposure _ _ _ _ _ _ _ _ _
    hs (proximity_mono q hq n hm) (proximity_nonneg q hq n hm s) (alpha_nonneg q hq n j)
  have hlaw : μ.map sample = input.law s := rfl
  let : IsProbabilityMeasure (μ.map sample) := by rw [hlaw]; infer_instance
  let : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_of_map hsample.aemeasurable
  have hscore : Integrable (F ∘ read) μ :=
    integrable_finite_test μ read (measurable_fst.prodMk hsample) F
  rw [← chosenCompleted_lintegral_insertionAtoms input hs hm (fun field a ↦ ENNReal.ofReal (F (field,a)))]
  change (∫⁻ o, ENNReal.ofReal ((F ∘ read) o) ∂μ) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hscore (ae_of_all μ (fun o ↦ hnon _ _ _))]
  exact ENNReal.ofReal_le_ofReal
    (chosenCompletedScore_le input hanchor hb hpad htile hM hα hs C hC score hmean)

/-- Recombining all completed insertion atoms bounds the total inward
stub scores in the exact measures used by the weighted inverse. -/
theorem chosenCompletedDepthSlabs_atoms_le (input : EnergyInput q hq n j)
    (hanchor : input.anchor = 0) (hb : selectedMeshIndex q hq n j ≤ n j)
    (hpad : square 0 (1024 * 2^(n j)) ⊆ input.sites)
    (htile : ∀ (i : Center q hq n j) x, x ∈ (input.tile i).sites →
      dist (ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint
        x.toPoint ≤ mesh q hq n j)
    (hM : 1 ≤ moderate q hq n j) (hα : alpha q hq n j ≤ 1/4)
    {s : ℝ} (hs : startTime q hq n j ≤ s) (axis : Bool) (region : Set Point)
    (r v : ℕ) (hv : 530 ≤ v) (unit : Fin 256) (rows : Finset ℤ) :
    let inside := square input.anchor (energyRadius n j)
    let geo := energyGeometry q hq n input.anchor j
    let cap := depthScoreCap (moderate q hq n j)
    (∑ a : InsertionLawAtom input.tile input.sites,
      insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination *
      ∫⁻ t in a.clockFiber (startTime q hq n j), ENNReal.ofReal (∑ k ∈ rows,
        completedDepthScore inside (chosenInsertionAtomSample input s a t).active geo axis
          (transportDepthSlab r v unit k) (transportSlabDepth v unit k) region cap
          (fill input.sites input.exterior a.field)) ∂clockLaw (Center q hq n j)) ≤
      ENNReal.ofReal ((300 * transportLineBound * (2 + (4 / Real.log 3 + 5) / 4)) *
        input.expectedEnergy s) := by
  classical
  intro inside geo cap
  let μ := finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap
  let sample := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
    (centerDistance q hq n input.anchor j) (proximity q hq n j)
    (startTime q hq n j) s (alpha q hq n j)
  let score (p : (input.sites → Pairing) × SquareSample inside) := ∑ k ∈ rows,
    completedDepthScore inside p.2.active geo axis (transportDepthSlab r v unit k)
      (transportSlabDepth v unit k) region cap (fill input.sites input.exterior p.1)
  let read (o : ExposureOutcome (Center q hq n j) input.sites) := (o.1,sample o)
  have hm : 0 < moderate q hq n j := zero_lt_one.trans_le hM
  let : IsProbabilityMeasure (input.law s) := input.law_probability hm hs
  have hsample : Measurable sample := SquareSample.measurable_fromExposure _ _ _ _ _ _ _ _ _
    hs (proximity_mono q hq n hm) (proximity_nonneg q hq n hm s) (alpha_nonneg q hq n j)
  have hlaw : μ.map sample = input.law s := rfl
  let : IsProbabilityMeasure (μ.map sample) := by rw [hlaw]; infer_instance
  let : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_of_map hsample.aemeasurable
  have hscore : Integrable (score ∘ read) μ :=
    integrable_finite_test μ read (measurable_fst.prodMk hsample) score
  have hnon (p) : 0 ≤ score p := Finset.sum_nonneg fun k _ ↦
    completedDepthScore_nonneg inside p.2.active geo axis (transportDepthSlab r v unit k)
      (transportSlabDepth v unit k) region cap (fill input.sites input.exterior p.1)
  rw [← chosenCompleted_lintegral_insertionAtoms input hs hm (fun field a ↦ ENNReal.ofReal (score (field,a)))]
  change (∫⁻ o, ENNReal.ofReal ((score ∘ read) o) ∂μ) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hscore (ae_of_all μ (fun o ↦ hnon (read o)))]
  exact ENNReal.ofReal_le_ofReal
    (chosenCompletedDepthSlabs_le input hanchor hb hpad htile hM hα hs axis region r v hv unit rows)

end Lorentz.Transport
