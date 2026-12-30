import LorentzMirror.Escape.Retention.MarkedExposure
import Mathlib.Basic.ENNReal.BigOperators

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory
open scoped Classical ProbabilityTheory ENNReal BigOperators

private theorem map_cond_preimage {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) {C : Set Y} (hC : MeasurableSet C) :
    (μ[|f ⁻¹' C]).map f = (μ.map f)[|C] := by
  ext S hS
  rw [Measure.map_apply hf hS,cond_apply (hf hC),cond_apply hC,Measure.map_apply hf hC,
    Measure.map_apply hf (hC.inter hS)]
  rfl

private theorem cond_pi_rectangle {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (law : ι → Measure X) [∀ i, IsProbabilityMeasure (law i)]
    (C : ι → Set X) (hC : ∀ i, MeasurableSet (C i)) :
    (Measure.pi law)[|Set.pi Set.univ C] = Measure.pi (fun i => (law i)[|C i]) := by
  symm
  refine Measure.pi_eq fun S hS => ?_
  rw [cond_apply (MeasurableSet.pi Set.countable_univ fun i _ => hC i),Measure.pi_pi]
  rw [show Set.pi Set.univ C ∩ Set.pi Set.univ S = Set.pi Set.univ (fun i => C i ∩ S i) by
    ext x; simp only [Set.mem_inter_iff,Set.mem_pi,Set.mem_univ,true_implies,forall_and]]
  rw [Measure.pi_pi]
  simp_rw [cond_apply (hC _)]
  have hInv : (∏ i, ((law i) (C i))⁻¹) = (∏ i, law i (C i))⁻¹ :=
    (ENNReal.prod_inv_distrib (s := Finset.univ) (f := fun i => law i (C i))
      (fun _ _ _ _ _ => Or.inr (measure_ne_top _ _))).symm
  rw [← hInv,Finset.prod_mul_distrib]

/-- Conditioning on the original finite profile of matching values
preserves independence of the corresponding posterior mark flags. -/
theorem markedMatchingProfile_cond_product (p : ℝ) {sites : Finset (Site d)}
    (record : sites → Matching d) :
    let X : Set (sites → Bool × Matching d) :=
      Set.pi Set.univ (fun i => (Prod.snd : Bool × Matching d → Matching d) ⁻¹' {record i})
    let E := sites.restrict (π := fun _ => Bool × Matching d) ⁻¹' X
    ((markedEnvironmentLaw d p)[|E]).map sites.restrict =
      Measure.pi (fun i : sites => (markedSiteLaw d p)[|Prod.snd ⁻¹' {record i}]) := by
  intro X E
  have hX : MeasurableSet X := by
    refine MeasurableSet.pi Set.countable_univ fun i _ => ?_
    exact measurable_snd (measurableSet_singleton _)
  rw [map_cond_preimage _ sites.measurable_restrict hX,markedEnvironmentLaw_map_profile]
  exact cond_pi_rectangle (fun _ => markedSiteLaw d p) _ (fun _ => MeasurableSet.of_discrete)

/-- The probability of an auxiliary flag in the posterior at a
straight site is the conditional true atom at that matching. -/
noncomputable def straightPosteriorFlag (d : ℕ) (p : ℝ) : ℝ≥0∞ :=
  (markedSiteLaw d p)[Prod.fst ⁻¹' {true} | Prod.snd ⁻¹' {Matching.straight d}]

theorem markedMatchingProfile_cond_flags (p : ℝ) {sites : Finset (Site d)}
    (record : sites → Matching d) :
    let X : Set (sites → Bool × Matching d) :=
      Set.pi Set.univ (fun i => (Prod.snd : Bool × Matching d → Matching d) ⁻¹' {record i})
    let E := sites.restrict (π := fun _ => Bool × Matching d) ⁻¹' X
    ((markedEnvironmentLaw d p)[|E]).map (fun η (i : ↥sites) => (η i.val).1) =
      Measure.pi (fun i : sites => ((markedSiteLaw d p)[|Prod.snd ⁻¹' {record i}]).map Prod.fst) := by
  intro X E
  let get (v : sites → Bool × Matching d) (i : ↥sites) := (v i).1
  have hg : Measurable get := Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
  change ((markedEnvironmentLaw d p)[|E]).map (get ∘ sites.restrict) = _
  rw [← Measure.map_map hg sites.measurable_restrict,markedMatchingProfile_cond_product]
  let μ (i : ↥sites) := (markedSiteLaw d p)[|Prod.snd ⁻¹' {record i}]
  haveI (i : ↥sites) : IsFiniteMeasure ((μ i).map (Prod.fst : Bool × Matching d → Bool)) := by
    unfold μ
    infer_instance
  haveI hsig : ∀ i : ↥sites, SigmaFinite ((μ i).map (Prod.fst : Bool × Matching d → Bool)) :=
    fun _ => inferInstance
  exact @Measure.pi_map_pi _ _ _ _ _ μ _ (fun _ => Prod.fst) hsig
    (fun _ => measurable_fst.aemeasurable)

theorem siteLaw_matching_singleton_pos (d : ℕ) {p : ℝ} (hp : p ∈ Set.Ioc 0 1)
    (m : Matching d) : siteLaw d p {m} ≠ 0 := by
  rw [siteLaw_of_mem d ⟨hp.1.le,hp.2⟩,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    uniformMatching_apply_singleton]
  have hc : (Fintype.card (Matching d) : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (by simp)
  have ht : ENNReal.ofReal p * (Fintype.card (Matching d) : ℝ≥0∞)⁻¹ ≠ 0 :=
    mul_ne_zero (by simpa using hp.1) hc
  exact ne_of_gt ((pos_iff_ne_zero.mpr ht).trans_le le_add_self)

theorem markedSite_posterior_nonstraight (d : ℕ) {p : ℝ} (hp : p ∈ Set.Ioc 0 1)
    {m : Matching d} (hm : m ≠ Matching.straight d) :
    (markedSiteLaw d p)[Prod.fst ⁻¹' {true} | Prod.snd ⁻¹' {m}] = 1 := by
  have h := markedSiteLaw_cond_mark_given_matching p m
  have hmap : markedSiteLaw d p (Prod.snd ⁻¹' {m}) = siteLaw d p {m} := by
    rw [← Measure.map_apply measurable_snd (measurableSet_singleton m),markedSiteLaw_map_matching]
  have hmass : siteLaw d p {m} =
      ENNReal.ofReal (density p) * (Fintype.card (Matching d) : ℝ≥0∞)⁻¹ := by
    rw [siteLaw,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton m),uniformMatching_apply_singleton]
    simp [Ne.symm hm]
  rw [h,← hmass,ENNReal.inv_mul_cancel (siteLaw_matching_singleton_pos d hp m) (measure_ne_top _ _)]

theorem straightPosteriorFlag_le_markedSite_posterior (d : ℕ) {p : ℝ}
    (hp : p ∈ Set.Ioc 0 1) (m : Matching d) :
    straightPosteriorFlag d p ≤
      (markedSiteLaw d p)[Prod.fst ⁻¹' {true} | Prod.snd ⁻¹' {m}] := by
  by_cases hm : m = Matching.straight d
  · subst m
    exact le_rfl
  · rw [markedSite_posterior_nonstraight d hp hm]
    let C := (Prod.snd : Bool × Matching d → Matching d) ⁻¹' {Matching.straight d}
    have hC : markedSiteLaw d p C ≠ 0 := by
      rw [← Measure.map_apply measurable_snd (measurableSet_singleton (Matching.straight d)),
        markedSiteLaw_map_matching]
      exact siteLaw_matching_singleton_pos d hp _
    haveI : IsProbabilityMeasure ((markedSiteLaw d p)[|C]) := cond_isProbabilityMeasure hC
    exact prob_le_one

end LorentzMirror.Retention
