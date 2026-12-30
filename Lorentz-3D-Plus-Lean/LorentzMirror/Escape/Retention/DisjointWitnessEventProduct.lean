import LorentzMirror.Escape.Retention.MarkedMatchingPosterior
import Mathlib.Probability.Independence.Basic

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory BigOperators

/-- Events defined by disjoint finite site restrictions multiply under
an independent family of observations. The event on each block may
use an arbitrary measurable property of all its sites. -/
theorem measure_disjoint_block_restrictions {I X Ω : Type*} [MeasurableSpace Ω]
    {A : Type*} [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : X → Ω → A)
    (hf : iIndepFun f μ) (hm : ∀ x, Measurable (f x))
    (blocks : I → Finset X) (hblocks : Pairwise fun i j => Disjoint (blocks i) (blocks j))
    (event : ∀ i, Set (blocks i → A)) (s : Finset I) :
    μ (⋂ i ∈ s, (fun ω => (blocks i).restrict (fun x => f x ω)) ⁻¹' event i) =
      ∏ i ∈ s, μ ((fun ω => (blocks i).restrict (fun x => f x ω)) ⁻¹' event i) := by
  classical
  let E (i : I) := (fun ω => (blocks i).restrict (fun x => f x ω)) ⁻¹' event i
  change μ (⋂ i ∈ s, E i) = ∏ i ∈ s, μ (E i)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      let T := s.biUnion blocks
      let read (j : s) (g : T → A) (x : blocks j.val) : A :=
        g ⟨x.val,Finset.mem_biUnion.mpr ⟨j.val,j.property,x.property⟩⟩
      let F : Set (T → A) := ⋂ j : s, read j ⁻¹' event j.val
      have hE : (⋂ j ∈ s, E j) = (fun ω => T.restrict (fun x => f x ω)) ⁻¹' F := by
        ext ω
        simp only [Set.mem_iInter,Set.mem_preimage,E,F]
        exact ⟨fun h j => h j.val j.property,fun h j hj => h ⟨j,hj⟩⟩
      have hT : Disjoint (blocks i) T := by
        apply Finset.disjoint_left.mpr
        intro x hxi hxT
        obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp hxT
        have hne : i ≠ j := fun he => hi (he.symm ▸ hj)
        exact Finset.disjoint_left.mp (hblocks hne) hxi hxj
      have hfactor := (hf.indepFun_finset (blocks i) T hT hm).measure_inter_preimage_eq_mul
        (event i) F MeasurableSet.of_discrete MeasurableSet.of_discrete
      rw [Finset.set_biInter_insert,Finset.prod_insert hi,← ih,hE]
      exact hfactor

/-- Conditional on exact original matchings, events depending only on
flags in disjoint physical cells multiply. The chosen cell sets and
events may depend on the pinned matching profile. -/
theorem markedMatchingProfile_disjoint_flagEvents {d : ℕ} {p : ℝ}
    (hp : p ∈ Set.Ioc 0 1) {ambient : Finset (Site d)} (record : ambient → Matching d)
    {I : Type*} (blocks : I → Finset ↥ambient)
    (hblocks : Pairwise fun i j => Disjoint (blocks i) (blocks j))
    (events : ∀ i, Set (blocks i → Bool)) (s : Finset I) :
    let cell := ambient.restrict (π := fun _ => Bool × Matching d) ⁻¹'
      Set.pi Set.univ (fun i => (Prod.snd : Bool × Matching d → Matching d) ⁻¹' {record i})
    let μ := (markedEnvironmentLaw d p)[|cell]
    let E (i : I) := (fun η : Site d → Bool × Matching d =>
      (blocks i).restrict (fun x => (η x.val).1)) ⁻¹' events i
    μ (⋂ i ∈ s, E i) = ∏ i ∈ s, μ (E i) := by
  classical
  intro cell μ E
  let g (η : Site d → Bool × Matching d) (x : ambient) := (η x.val).1
  have hg : Measurable g := Measurable.of_eval fun x => measurable_fst.comp (measurable_pi_apply x.val)
  let ν (x : ambient) :=
    ((markedSiteLaw d p)[|Prod.snd ⁻¹' {record x}]).map (Prod.fst : Bool × Matching d → Bool)
  haveI hν (i : ambient) : IsProbabilityMeasure (ν i) := by
    have hpos : markedSiteLaw d p (Prod.snd ⁻¹' {record i}) ≠ 0 := by
      rw [← Measure.map_apply measurable_snd (measurableSet_singleton _),markedSiteLaw_map_matching]
      exact siteLaw_matching_singleton_pos d hp _
    haveI := cond_isProbabilityMeasure hpos
    unfold ν
    infer_instance
  have hμ : μ.map g = Measure.pi ν := by exact markedMatchingProfile_cond_flags p record
  let D (i : I) := (blocks i).restrict (π := fun _ => Bool) ⁻¹' events i
  have hmap (S : Set (ambient → Bool)) : μ (g ⁻¹' S) = Measure.pi ν S := by
    rw [← Measure.map_apply hg MeasurableSet.of_discrete,hμ]
  have he (i : I) : E i = g ⁻¹' D i := rfl
  simp_rw [he]
  rw [← Set.preimage_iInter₂,hmap]
  simp_rw [hmap]
  exact measure_disjoint_block_restrictions (Measure.pi ν) _ (iIndepFun_pi (fun _ => measurable_id.aemeasurable))
    (fun _ => measurable_pi_apply _) blocks hblocks events s

end LorentzMirror.Retention
