import LorentzMirror.Affine.OriginalGapDefect
import LorentzMirror.Affine.SelectedCrossAverage

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention

noncomputable section
set_option quotPrecheck false

private theorem cutSectionLaw {A C R : Type*} [MeasurableSpace A] [MeasurableSpace C]
    [MeasurableSpace R] (μ : Measure A) (κ : Measure C) (ν : Measure R)
    [SFinite μ] [SFinite κ] [SFinite ν] :
    Measure.map (fun z : (A × C) × R => (z.1.2,z.1.1,z.2)) ((μ.prod κ).prod ν) =
      κ.prod (μ.prod ν) := by
  let E : ((C × A) × R) ≃ᵐ C × (A × R) := MeasurableEquiv.prodAssoc
  let F : ((A × C) × R) → ((C × A) × R) := Prod.map Prod.swap id
  have hF : Measurable F := measurable_swap.prodMap measurable_id
  change Measure.map (E ∘ F) ((μ.prod κ).prod ν) = _
  rw [← Measure.map_map E.measurable hF]
  have hswap : Measure.map F ((μ.prod κ).prod ν) = (κ.prod μ).prod ν :=
    (Measure.map_prod_map (μ.prod κ) ν measurable_swap (measurable_id : Measurable (id : R → R))).symm.trans
      (by rw [Measure.prod_swap, Measure.map_id])
  rw [hswap]
  exact Measure.prodAssoc_prod


private theorem finite_cutSection_le {C X : Type*} [Finite C] [MeasurableSpace C]
    [MeasurableSingletonClass C] [MeasurableSpace X] (κ : Measure C) (μ : Measure X)
    [SFinite μ] (S : C → Set X) :
    (κ.prod μ) {z | z.2 ∈ S z.1} ≤ ∫⁻ c, μ (S c) ∂κ := by
  letI := Fintype.ofFinite C
  have he : {z : C × X | z.2 ∈ S z.1} = ⋃ c, {c} ×ˢ S c := by
    ext z
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨z.1,rfl,h⟩
    · intro h
      obtain ⟨c,hc,hs⟩ := Set.mem_iUnion.mp h
      change z.2 ∈ S z.1
      rwa [Set.mem_singleton_iff.mp hc]
  rw [he, lintegral_fintype]
  refine (measure_iUnion_fintype_le _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun c _ => by rw [Measure.prod_prod, mul_comm]

private theorem measurable_cutSections {C X : Type*} [Finite C] [MeasurableSpace C]
    [MeasurableSingletonClass C] [MeasurableSpace X]
    (T : C → Set X) (hT : ∀ c, MeasurableSet (T c)) :
    MeasurableSet {z : C × X | z.2 ∈ T z.1} := by
  have he : {z : C × X | z.2 ∈ T z.1} = ⋃ c, {c} ×ˢ T c := by ext z; simp
  rw [he]
  exact MeasurableSet.iUnion fun c => (measurableSet_singleton _).prod (hT c)

private theorem finite_cutSection_charge {C X : Type*} [Finite C] [MeasurableSpace C]
    [MeasurableSingletonClass C] [MeasurableSpace X] (κ : Measure C) (μ : Measure X)
    [SFinite μ] (a : ℝ≥0∞) (S T : C → Set X) (hT : ∀ c, MeasurableSet (T c))
    (hcharge : ∀ c, a * μ (S c) ≤ μ (T c)) :
    a * (κ.prod μ) {z | z.2 ∈ S z.1} ≤ (κ.prod μ) {z | z.2 ∈ T z.1} := by
  have hm := measurable_cutSections T hT
  refine (mul_le_mul' le_rfl (finite_cutSection_le κ μ S)).trans ?_
  rw [← lintegral_const_mul a (measurable_of_countable _), Measure.prod_apply hm]
  exact lintegral_mono hcharge

private theorem measurable_uniform_sections {Ω J : Type*} [MeasurableSpace Ω] [MeasurableSpace J]
    [MeasurableSingletonClass J] [Fintype J] (G : J → Set Ω)
    (hG : ∀ j, MeasurableSet (G j)) : MeasurableSet {z : Ω × J | z.1 ∈ G z.2} := by
  have he : {z : Ω × J | z.1 ∈ G z.2} = ⋃ j, G j ×ˢ {j} := by ext z; simp
  rw [he]
  exact MeasurableSet.iUnion fun j => (hG j).prod (measurableSet_singleton _)

private theorem weighted_uniform_sections {Ω J : Type*} [MeasurableSpace Ω] [MeasurableSpace J]
    [MeasurableSingletonClass J] [Fintype J] [Nonempty J]
    (μ : Measure Ω) [IsFiniteMeasure μ] (a : ℝ≥0∞) (F G : J → Set Ω)
    (hG : ∀ j, MeasurableSet (G j)) (hcost : ∀ j, a * μ (F j) ≤ μ (G j)) :
    a * (μ.prod (uniformOn (Set.univ : Set J))) {z | z.1 ∈ F z.2} ≤
      (μ.prod (uniformOn (Set.univ : Set J))) {z | z.1 ∈ G z.2} := by
  rw [product_uniform_sections_eq_sum μ G hG]
  apply (mul_le_mul' le_rfl (product_uniform_sections_le μ F)).trans
  rw [div_eq_mul_inv, ← mul_assoc, Finset.mul_sum, ← div_eq_mul_inv]
  exact ENNReal.div_le_div_right (Finset.sum_le_sum fun j _ => hcost j) _

private theorem faceExperiment_cutFirst_map {d : ℕ} {sites : Finset (Site d)} {J : Type*}
    [MeasurableSpace J] (p rate : I) (U : Measure J) [SFinite U] :
    let toCut (z : FaceExperiment sites × J) := (z.1.2,(faceExperimentPhysical z.1).1,z.2)
    Measurable toCut ∧ ((faceExperimentLaw sites p rate).prod U).map toCut =
      (cutLaw sites rate).prod ((markedEnvironmentLaw d (p : ℝ)).prod U) := by
  intro toCut
  constructor
  · exact (measurable_snd.comp measurable_fst).prodMk
      (((measurable_fst.comp (faceExperimentPhysical_measurable sites)).comp measurable_fst).prodMk
        measurable_snd)
  · let project : ((Site d → Bool × Matching d) × CutSample sites) × J →
        CutSample sites × ((Site d → Bool × Matching d) × J) := fun z => (z.1.2,z.1.1,z.2)
    change Measure.map (project ∘ Prod.map faceExperimentPhysical id) _ = _
    have hm : Measurable project := by fun_prop
    rw [← Measure.map_map hm ((faceExperimentPhysical_measurable sites).prodMap measurable_id),
      faceExperiment_map_global_pairs]
    let : IsProbabilityMeasure (markedEnvironmentLaw d (p : ℝ)) := by
      unfold markedEnvironmentLaw
      infer_instance
    exact cutSectionLaw _ _ _

variable {d B : ℕ} [NeZero B] {sites : Finset (Site d)}
variable {R : Type*} [Fintype R] [Nonempty R] [MeasurableSpace R] [MeasurableSingletonClass R]

/-- The live same-root exterior failure. It keeps the original cut
sample and the original two ordered roots even when forcing is used
to bound its probability. -/
def originalFaceSameRoot (root : R → Site d) (cutoff : ℕ)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (region : Finset (Site d)) :
    Set (FaceExperiment sites × (R × R)) :=
  {z | (faceExperimentPhysical z.1).1 ∈ midpointSelectedSameRoot
    (sampleVolume sites z.1.2) cutoff (root z.2.1) (root z.2.2) normal K hc region}

/-- A forced inactive incidence contributes to the same physical
cell count even if the matched profile after forcing changes the
retained hierarchy. The defect count is evaluated on that profile. -/
theorem originalFlagDefect_cellGapHit
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (root : R → Site d) (rt : R × R)
    (normal : Fin d) (K : ℕ) (region : Finset (Site d))
    (hcover : ∀ x ∈ region, ∃ c ∈ cells, x ∈ CutVolume.cellSites c B)
    (η : Site d → Bool × Matching d) (cuts : CutSample sites)
    (h : η ∈ flagWindowDefect (sampleVolume sites cuts)
      (faceGapWindow (sampleVolume sites cuts) region normal K (root rt.1) (root rt.2))) :
    ((sites.restrict η,cuts),rt) ∈ originalCellGapHit corners inside cells root normal K := by
  let V := sampleVolume sites cuts
  let z := (sites.restrict η,cuts)
  obtain ⟨⟨x,u⟩,hwindow,hmarked,ha⟩ := h
  obtain ⟨hxregion,_,hreach⟩ := Finset.mem_filter.mp hwindow
  obtain ⟨c,hc,hxc⟩ := hcover x.val hxregion
  have hs : x.val ∈ sites := x.property
  have hmark : finiteMarkField z.1 x.val = true := by
    simpa [finiteMarkField,z,hs,Finset.restrict] using hmarked
  have hscatter : V.scatter (profileEnvironment sites z.1) = V.scatter (fun x => (η x).2) := by
    funext a
    cases a with
    | inl q =>
      have hq : q.1.val ∈ sites := q.1.property
      simp [CutVolume.scatter,profileEnvironment,z,Finset.restrict,hq]
    | inr q => rfl
  have hinactive : ¬ V.Active (profileEnvironment sites z.1) (.inl (x,u)) := by
    rwa [V.active_eq_of_scatter_eq hscatter]
  have hflags : extendFlags V (fun a => (η a.val).1) = finiteMarkField z.1 := by
    funext a
    simp [extendFlags,finiteMarkField,z,V,Finset.restrict,sampleVolume]
  rw [hflags] at hreach
  refine ⟨c,hc,x,?_,hreach⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
    ⟨hxc,hmark,Or.inr ⟨hs,u,hinactive⟩⟩⟩

/-- Force inside the actual same-root erased window at each physical
cut, then average over the original independent cut distribution.
The resulting charge is the ordinary live cell-gap event. -/
theorem cutFirst_sameRoot_charge
    (p rate : I) (hp : 0 < (p : ℝ))
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (root : R → Site d) (cutoff : ℕ)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (region : Finset (Site d))
    (hcover : ∀ x ∈ region, ∃ c ∈ cells, x ∈ CutVolume.cellSites c B) :
    let P := markedEnvironmentLaw d (p : ℝ)
    let U := uniformOn (Set.univ : Set (R × R))
    let ν := (cutLaw sites rate).prod (P.prod U)
    let S : Set (CutSample sites × ((Site d → Bool × Matching d) × (R × R))) :=
      {z | z.2.1 ∈ midpointSelectedSameRoot (sampleVolume sites z.1) cutoff
        (root z.2.2.1) (root z.2.2.2) normal K hc region}
    let A : Set (CutSample sites × ((Site d → Bool × Matching d) × (R × R))) :=
      {z | ((sites.restrict z.2.1,z.1),z.2.2) ∈ originalCellGapHit corners inside cells root normal K}
    ENNReal.ofReal ((1 / (2 * (d : ℝ)-1))^(2*K+2)) * ν S ≤ ν A := by
  intro P U ν S A
  let κ := cutLaw sites rate
  let : IsProbabilityMeasure P := by unfold P markedEnvironmentLaw; infer_instance
  let a := ENNReal.ofReal ((1 / (2 * (d : ℝ)-1))^(2*K+2))
  let F (c : CutSample sites) (rt : R × R) :=
    midpointSelectedSameRoot (sampleVolume sites c) cutoff (root rt.1) (root rt.2) normal K hc region
  let G (c : CutSample sites) (rt : R × R) :=
    flagWindowDefect (sampleVolume sites c)
      (faceGapWindow (sampleVolume sites c) region normal K (root rt.1) (root rt.2))
  let T (c : CutSample sites) := {z : (Site d → Bool × Matching d) × (R × R) | z.1 ∈ G c z.2}
  have hG (c : CutSample sites) (rt : R × R) : MeasurableSet (G c rt) :=
    flagWindowDefect_measurable _ _
  have hT (c : CutSample sites) : MeasurableSet (T c) :=
    measurable_uniform_sections (G c) (hG c)
  have hcost (c : CutSample sites) : a * (P.prod U) {z | z.1 ∈ F c z.2} ≤ (P.prod U) (T c) :=
    weighted_uniform_sections P a (F c) (G c) (hG c) (fun rt =>
      midpointSelectedSameRoot_gap_charge (sampleVolume sites c) cutoff
        (root rt.1) (root rt.2) normal K hc region hp p.property.2)
  refine (finite_cutSection_charge κ (P.prod U) a (fun c => {z | z.1 ∈ F c z.2}) T hT hcost).trans ?_
  apply measure_mono
  intro z hz
  exact originalFlagDefect_cellGapHit corners inside cells root z.2.2 normal K region hcover z.2.1 z.1 hz

/-- The independent-cut bound for same-root selected routes applies
to the live padded experiment by its exact marked projection. -/
theorem originalFaceSameRoot_charge
    (p rate : I) (hp : 0 < (p : ℝ))
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (root : R → Site d) (cutoff : ℕ)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (region : Finset (Site d))
    (hcover : ∀ x ∈ region, ∃ c ∈ cells, x ∈ CutVolume.cellSites c B) :
    let μ := (faceExperimentLaw sites p rate).prod (uniformOn (Set.univ : Set (R × R)))
    let project (z : FaceExperiment sites × (R × R)) :=
      ((sites.restrict (faceExperimentPhysical z.1).1,z.1.2),z.2)
    ENNReal.ofReal ((1 / (2 * (d : ℝ)-1))^(2*K+2)) *
      μ (originalFaceSameRoot root cutoff normal K hc region) ≤
      μ (project ⁻¹' originalCellGapHit corners inside cells root normal K) := by
  intro μ project
  let U := uniformOn (Set.univ : Set (R × R))
  let toCut (z : FaceExperiment sites × (R × R)) :=
    (z.1.2,(faceExperimentPhysical z.1).1,z.2)
  let P := markedEnvironmentLaw d (p : ℝ)
  let ν := (cutLaw sites rate).prod (P.prod U)
  let Ω := CutSample sites × ((Site d → Bool × Matching d) × (R × R))
  let S : Set Ω := {z | z.2.1 ∈ midpointSelectedSameRoot (sampleVolume sites z.1)
    cutoff (root z.2.2.1) (root z.2.2.2) normal K hc region}
  let eval (z : Ω) := ((sites.restrict z.2.1,z.1),z.2.2)
  let A := eval ⁻¹' originalCellGapHit corners inside cells root normal K
  obtain ⟨hpj,hmap⟩ := faceExperiment_cutFirst_map (sites := sites) p rate U
  have hm : Measurable eval := by
    exact ((sites.measurable_restrict.comp (measurable_fst.comp measurable_snd)).prodMk
      measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  have hA : MeasurableSet A := (Set.toFinite _).measurableSet.preimage hm
  have hbound := cutFirst_sameRoot_charge p rate hp corners inside cells root cutoff normal K hc region hcover
  change _ * ν S ≤ ν A at hbound
  have hleft : μ (originalFaceSameRoot root cutoff normal K hc region) ≤ ν S := by
    change μ (toCut ⁻¹' S) ≤ ν S
    calc
      _ ≤ (μ.map toCut) S := Measure.le_map_apply hpj.aemeasurable S
      _ = ν S := by rw [hmap]
  have hright : ν A = μ (project ⁻¹' originalCellGapHit corners inside cells root normal K) := by
    have hν : μ.map toCut = ν := hmap
    rw [← hν, Measure.map_apply hpj hA]
    rfl
  exact (mul_le_mul' le_rfl hleft).trans (hbound.trans_eq hright)

/-- Pass the selected cross-window event through the actual random
cut law and the exact marked projection of the padded experiment.
The common-label pair counts are evaluated with the same cut and
marked field that selected the exterior route. -/
theorem originalFaceCross_charge
    (p rate : I) (core : MarkedSample sites × CutSample sites → Finset (Site d))
    (root : R → Site d) (cutoff : ℕ) (normal : Fin d) (plane : ℤ)
    (hinj : Function.Injective root) (hplane : ∀ r, root r normal = plane) (K : ℕ) (hc : 1 < cutoff) :
    let μ := (faceExperimentLaw sites p rate).prod (uniformOn (Set.univ : Set (R × R)))
    let region := faceInspectionRegion root ((K+1)*cutoff+1)
    μ {z | selectedAdaptiveCross (sampleVolume sites z.1.2)
      (core (sites.restrict (faceExperimentPhysical z.1).1,z.1.2))
      root z.2.1 z.2.2 cutoff normal K hc (faceExperimentPhysical z.1).1} ≤
      (((2*d+1)^K : ℕ) : ℝ≥0∞)^2 *
        ∫⁻ cuts, (∫⁻ η, (selectedSamePathPairs (sampleVolume sites cuts) (fun x => (η x).2)
            (core (sites.restrict η,cuts)) region).card / (Fintype.card R : ℝ≥0∞)^2
          ∂markedEnvironmentLaw d (p : ℝ)) ∂cutLaw sites rate := by
  intro μ region
  let κ := cutLaw sites rate
  let P := markedEnvironmentLaw d (p : ℝ)
  let U := uniformOn (Set.univ : Set (R × R))
  let : IsProbabilityMeasure P := by unfold P markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure U := by unfold U; infer_instance
  let S (c : CutSample sites) := {z : (Site d → Bool × Matching d) × (R × R) |
    selectedAdaptiveCross (sampleVolume sites c) (core (sites.restrict z.1,c))
      root z.2.1 z.2.2 cutoff normal K hc z.1}
  let toCut (z : FaceExperiment sites × (R × R)) :=
    (z.1.2,(faceExperimentPhysical z.1).1,z.2)
  obtain ⟨hpj,hmap⟩ := faceExperiment_cutFirst_map (sites := sites) p rate U
  change μ (toCut ⁻¹' {z | z.2 ∈ S z.1}) ≤ _
  apply (Measure.le_map_apply hpj.aemeasurable _).trans
  rw [hmap]
  apply (finite_cutSection_le κ (P.prod U) S).trans
  rw [← lintegral_const_mul _ (measurable_of_countable _)]
  apply lintegral_mono
  intro c
  exact originalLaw_selectedAdaptiveCross_le (sampleVolume sites c)
    (fun η => core (sites.restrict η,c))
    (fun η ζ h => by
      have he : sites.restrict η = sites.restrict ζ := by
        funext x
        exact h x.val x.property
      rw [he])
    root plane cutoff normal K hc p hinj hplane

end
end LorentzMirror.Affine.Raw
