import LorentzMirror.Escape.Retention.MarkedLaw

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory
open scoped Classical ProbabilityTheory

variable {d : ℕ}

private noncomputable def assembleMatchingRecord (inside known : Finset (Site d))
    (record : known → Matching d) (fresh : (inside \ known : Finset (Site d)) → Matching d) :
    inside → Matching d :=
  fun a => if h : a.val ∈ known then record ⟨a.val,h⟩ else
    fresh ⟨a.val,Finset.mem_sdiff.mpr ⟨a.property,h⟩⟩

private theorem assemble_record_from_fresh_law {X : Type*} [MeasurableSpace X]
    (μ : Measure (Site d → X)) (inside known : Finset (Site d))
    (record : known → X) (matching : X → Matching d) (hm : Measurable matching)
    (hfix : ∀ᵐ field ∂μ, ∀ a : ↥known, field a.val = record a)
    (law : Measure (Matching d))
    (hfresh : μ.map (fun field (a : ↥(inside \ known : Finset (Site d))) => matching (field a.val)) =
      Measure.pi (fun _ : ↥(inside \ known : Finset (Site d)) => law)) :
    μ.map (fun field (a : ↥inside) => matching (field a.val)) =
      (Measure.pi (fun _ : ↥(inside \ known : Finset (Site d)) => law)).map
        (assembleMatchingRecord inside known (matching ∘ record)) := by
  let A := assembleMatchingRecord inside known (matching ∘ record)
  let get (field : Site d → X) (a : ↥(inside \ known : Finset (Site d))) := matching (field a.val)
  have hA : Measurable A := Measurable.of_discrete
  have hget : Measurable get := Measurable.of_eval fun _ => hm.comp (measurable_pi_apply _)
  have he : (fun (field : Site d → X) (a : ↥inside) => matching (field a.val)) =ᵐ[μ] A ∘ get := by
    filter_upwards [hfix] with field hfield
    funext a
    unfold A get assembleMatchingRecord
    simp only [Function.comp_apply]
    split
    · rename_i ha
      exact congrArg matching (hfield ⟨a.val,ha⟩)
    · rfl
  rw [Measure.map_congr he,← Measure.map_map hA hget,hfresh]

private theorem known_cond_record_ae {X : Type*} [MeasurableSpace X]
    (μ : Measure (Site d → X)) (known : Finset (Site d)) (r : known → X)
    (he : MeasurableSet (known.restrict (π := fun _ => X) ⁻¹' ({r} : Set (known → X)))) :
    ∀ᵐ field ∂μ[|known.restrict (π := fun _ => X) ⁻¹' ({r} : Set (known → X))],
      ∀ a : ↥known, field a.val = r a := by
  filter_upwards [ae_cond_mem he] with field hfield
  intro a
  exact congrFun (show known.restrict field = r from hfield) a

/-- A positive marked record projects to a positive matching record. -/
theorem matching_record_pos_of_full_marked
    (d : ℕ) (p : ℝ) (known : Finset (Site d)) (record : known → Bool × Matching d)
    (hpos : markedEnvironmentLaw d p (known.restrict ⁻¹' {record}) ≠ 0) :
    environmentLaw d p (known.restrict ⁻¹' {Prod.snd ∘ record}) ≠ 0 := by
  let project (field : Site d → Bool × Matching d) : Environment d := fun z => (field z).2
  let K := known.restrict (π := fun _ => Bool × Matching d) ⁻¹' ({record} : Set (known → Bool × Matching d))
  let C := known.restrict (π := fun _ => Matching d) ⁻¹' ({Prod.snd ∘ record} : Set (known → Matching d))
  intro hzero
  apply hpos
  have hproject : Measurable project :=
    Measurable.of_eval fun z => measurable_snd.comp (measurable_pi_apply z)
  have hC : MeasurableSet C := known.measurable_restrict MeasurableSet.of_discrete
  have hsub : K ⊆ project ⁻¹' C := by
    intro field hfield
    change known.restrict field = record at hfield
    change known.restrict (project field) = Prod.snd ∘ record
    funext a
    exact congrArg Prod.snd (congrFun hfield a)
  have hmap : ((markedEnvironmentLaw d p).map project) C = environmentLaw d p C :=
    congrArg (fun μ : Measure (Environment d) => μ C) (markedEnvironmentLaw_map_matching d p)
  rw [Measure.map_apply hproject hC,hzero] at hmap
  exact measure_mono_null hsub hmap

set_option maxHeartbeats 1000000 in
/-- Reading the full mark and matching at each already queried
site leaves the same conditional matching field as reading just
those known matchings. The remaining sites retain their original
product law; this statement works on any finite interior. -/
theorem fullMarkedRecord_matching_projection
    (d : ℕ) (p : ℝ) (inside known : Finset (Site d))
    (record : known → Bool × Matching d)
    (hpos : markedEnvironmentLaw d p (known.restrict ⁻¹' {record}) ≠ 0) :
    ((markedEnvironmentLaw d p)[|known.restrict ⁻¹' {record}]).map
      (fun field (a : ↥inside) => (field a.val).2) =
    ((environmentLaw d p)[|known.restrict ⁻¹' {Prod.snd ∘ record}]).map inside.restrict := by
  let marked := markedEnvironmentLaw d p
  let original := environmentLaw d p
  let K := known.restrict (π := fun _ => Bool × Matching d) ⁻¹' ({record} : Set (known → Bool × Matching d))
  let C := known.restrict (π := fun _ => Matching d) ⁻¹' ({Prod.snd ∘ record} : Set (known → Matching d))
  let fresh := inside \ known
  have hdis : Disjoint fresh known := Finset.disjoint_left.mpr fun _ he hk => (Finset.mem_sdiff.mp he).2 hk
  have hK : MeasurableSet K := known.measurable_restrict MeasurableSet.of_discrete
  have hC : MeasurableSet C := known.measurable_restrict MeasurableSet.of_discrete
  have hCpos : original C ≠ 0 := matching_record_pos_of_full_marked d p known record hpos
  have hfMarked : (marked[|K]).map
      (fun field (a : ↥fresh) => (field a.val).2) = Measure.pi (fun _ : ↥fresh => siteLaw d p) := by
    let f (v : fresh → Bool × Matching d) (a : ↥fresh) := (v a).2
    have hf : Measurable f := Measurable.of_eval fun a => measurable_snd.comp (measurable_pi_apply a)
    change (marked[|K]).map (f ∘ fresh.restrict) = _
    rw [← Measure.map_map hf fresh.measurable_restrict,
      markedEnvironmentLaw_cond_exterior d p fresh known hdis _ MeasurableSet.of_discrete hpos]
    unfold f
    rw [Measure.pi_map_pi (fun _ => measurable_snd.aemeasurable)]
    simp only [markedSiteLaw_map_matching]
  have hfOriginal : (original[|C]).map fresh.restrict = Measure.pi (fun _ : ↥fresh => siteLaw d p) :=
    environmentLaw_cond_exterior d p fresh known hdis _ MeasurableSet.of_discrete hCpos
  have hmarked := assemble_record_from_fresh_law (marked[|K]) inside known record Prod.snd measurable_snd
    (known_cond_record_ae marked known record hK) (siteLaw d p) hfMarked
  have horiginal := assemble_record_from_fresh_law (original[|C]) inside known (Prod.snd ∘ record)
    (fun m => m) measurable_id
    (known_cond_record_ae original known (Prod.snd ∘ record) hC) (siteLaw d p) hfOriginal
  exact hmarked.trans horiginal.symm

set_option maxHeartbeats 1000000 in
/-- Conditioning on the full marked record and then forgetting the marks
recovers the conditional environment law on the whole physical field. -/
theorem fullMarkedRecord_environment_projection
    (d : ℕ) (p : ℝ) (known : Finset (Site d))
    (record : known → Bool × Matching d)
    (hpos : markedEnvironmentLaw d p (known.restrict ⁻¹' {record}) ≠ 0) :
    ((markedEnvironmentLaw d p)[|known.restrict ⁻¹' {record}]).map
      (fun field z => (field z).2) =
    (environmentLaw d p)[|known.restrict ⁻¹' {Prod.snd ∘ record}] := by
  let project (field : Site d → Bool × Matching d) : Environment d := fun z => (field z).2
  let marked := (markedEnvironmentLaw d p)[|known.restrict ⁻¹' {record}]
  let original := (environmentLaw d p)[|known.restrict ⁻¹' {Prod.snd ∘ record}]
  have hproject : Measurable project :=
    Measurable.of_eval fun z => measurable_snd.comp (measurable_pi_apply z)
  change marked.map project = original
  refine Measure.ext_of_generateFrom_of_iUnion
    (measurableCylinders fun _ : Site d => Matching d) (fun _ => Set.univ)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    (Set.iUnion_const Set.univ) (fun _ => ?_) (fun _ => ?_) ?_
  · simpa using cylinder_mem_measurableCylinders
      (α := fun _ : Site d => Matching d) ∅ Set.univ MeasurableSet.univ
  · rw [Measure.map_apply hproject MeasurableSet.univ,Set.preimage_univ]
    exact measure_ne_top marked _
  · intro E hE
    obtain ⟨inside,S,hS,rfl⟩ := (mem_measurableCylinders E).mp hE
    change (marked.map project) (inside.restrict ⁻¹' S) = original (inside.restrict ⁻¹' S)
    rw [← Measure.map_apply inside.measurable_restrict hS,
      ← Measure.map_apply inside.measurable_restrict hS,Measure.map_map inside.measurable_restrict hproject]
    exact congrArg (fun μ : Measure (inside → Matching d) => μ S)
      (fullMarkedRecord_matching_projection d p inside known record hpos)

end LorentzMirror.Retention
