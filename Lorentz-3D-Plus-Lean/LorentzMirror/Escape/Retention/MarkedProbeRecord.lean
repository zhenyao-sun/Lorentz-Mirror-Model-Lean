import LorentzMirror.Escape.Retention.PhysicalProbeTranscript
import LorentzMirror.Escape.Retention.PhysicalLineSpacing

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory
open scoped Classical ProbabilityTheory BigOperators

local instance (d : ℕ) (p : ℝ) : IsProbabilityMeasure (markedEnvironmentLaw d p) := by
  unfold markedEnvironmentLaw
  infer_instance

/-- At a site outside the disclosed record, a local report updates
only the site's original marked law. The earlier record can include
both flags and full matching answers. -/
theorem markedEnvironmentLaw_cond_local_report {d : ℕ} (p : ℝ)
    (past : Finset (Site d)) {x : Site d} (hx : x ∉ past)
    (report : Set (past → Bool × Matching d)) (hreport : MeasurableSet report)
    (hpos : markedEnvironmentLaw d p (past.restrict ⁻¹' report) ≠ 0)
    (localReport : Set (Bool × Matching d)) :
    let eval := fun field : Site d → Bool × Matching d => field x
    ((markedEnvironmentLaw d p)[|(past.restrict ⁻¹' report) ∩ eval ⁻¹' localReport]).map eval =
      (markedSiteLaw d p)[|localReport] := by
  intro eval
  let μ := markedEnvironmentLaw d p
  haveI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (markedEnvironmentLaw d p))
  let A : Set (Site d → Bool × Matching d) := past.restrict ⁻¹' report
  have hA : MeasurableSet A := past.measurable_restrict hreport
  have he : Measurable eval := measurable_pi_apply x
  have hs : MeasurableSet localReport := MeasurableSet.of_discrete
  have hmap : (μ[|A]).map eval = markedSiteLaw d p :=
    markedEnvironmentLaw_cond_fresh_site d p past hx report hreport hpos
  change (μ[|A ∩ eval ⁻¹' localReport]).map eval = _
  rw [← cond_cond_eq_cond_inter hA (he hs)]
  ext T hT
  rw [Measure.map_apply he hT,cond_apply (he hs),cond_apply hs]
  have hmass (S : Set (Bool × Matching d)) (hS : MeasurableSet S) :
      (μ[|A]) (eval ⁻¹' S) = markedSiteLaw d p S := by
    rw [← Measure.map_apply he hS,hmap]
  rw [hmass _ hs,← Set.preimage_inter,hmass _ (hs.inter hT)]

private theorem markedSiteLaw_cond_matching_projection (d : ℕ) (p : ℝ) (S : Set (Matching d)) :
    ((markedSiteLaw d p)[|Prod.snd ⁻¹' S]).map Prod.snd = (siteLaw d p)[|S] := by
  have hs : MeasurableSet S := MeasurableSet.of_discrete
  ext T hT
  rw [Measure.map_apply measurable_snd hT,cond_apply (measurable_snd hs),cond_apply hs,
    ← Set.preimage_inter,← Measure.map_apply measurable_snd hs,
    ← Measure.map_apply measurable_snd (hs.inter hT),markedSiteLaw_map_matching]

/-- The exact departure posterior on a probe transcript with a
full marked record from all preceding probes. The current site may
have straight observations during the current probe. -/
theorem markedProbeHistory_straight_site_law {d : ℕ} (p : ℝ)
    (past : Finset (Site d)) (previous : Set (past → Bool × Matching d))
    (answers : List (ProbeAnswer d)) (x : Site d) (hx : x ∉ past)
    (hs : ∀ q ∈ answers, q.1.1 = x → q.2 = q.1.2.opposite)
    (hpos : markedEnvironmentLaw d p
      ((past.restrict ⁻¹' previous) ∩ (fun f y => (f y).2) ⁻¹' probeHistoryEvent answers) ≠ 0) :
    ((markedEnvironmentLaw d p)[|(past.restrict ⁻¹' previous) ∩
      (fun f y => (f y).2) ⁻¹' probeHistoryEvent answers]).map (fun field => (field x).2) =
      (siteLaw d p)[|straightReport (probeAtSite answers x)] := by
  obtain ⟨other,_,he⟩ := probeHistoryEvent_split_straight answers x hs
  let now := probeOtherSites answers x
  let all := past ∪ now
  have hn : x ∉ now := by simp [now,probeOtherSites]
  have hall : x ∉ all := by simp [all,hx,hn]
  have hin (y : past) : y.val ∈ all := Finset.mem_union.mpr (Or.inl y.property)
  have hnow (y : now) : y.val ∈ all := Finset.mem_union.mpr (Or.inr y.property)
  let report : Set (all → Bool × Matching d) :=
    {f | (fun y : past => f ⟨y.val,hin y⟩) ∈ previous ∧
      (fun y : now => (f ⟨y.val,hnow y⟩).2) ∈ other}
  let A : Set (Site d → Bool × Matching d) := all.restrict ⁻¹' report
  let B := (fun f : Site d → Bool × Matching d => f x) ⁻¹'
    (Prod.snd ⁻¹' straightReport (probeAtSite answers x))
  have hAB : (past.restrict ⁻¹' previous) ∩
      (fun f y => (f y).2) ⁻¹' probeHistoryEvent answers = A ∩ B := by
    rw [he]
    ext f
    simp only [A,B,report,Set.mem_inter_iff,Set.mem_preimage,Set.mem_ofPred_eq,Finset.restrict]
    exact and_assoc.symm
  have hA : markedEnvironmentLaw d p A ≠ 0 := by
    intro h
    apply hpos
    rw [hAB]
    exact measure_mono_null Set.inter_subset_left h
  rw [hAB]
  have heval : Measurable (fun f : Site d → Bool × Matching d => f x) := measurable_pi_apply x
  change ((markedEnvironmentLaw d p)[|A ∩ B]).map
    (Prod.snd ∘ (fun f : Site d → Bool × Matching d => f x)) = _
  rw [← Measure.map_map measurable_snd heval]
  rw [markedEnvironmentLaw_cond_local_report p all hall report MeasurableSet.of_discrete hA]
  exact markedSiteLaw_cond_matching_projection d p _

/-- The comparison charge for a physical repeated straight query
remains at most `p` when the complete records of preceding probes
are included in the conditioning. -/
theorem markedProbeHistory_straight_discrepancy_le {d : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (past : Finset (Site d)) (previous : Set (past → Bool × Matching d))
    (answers : List (ProbeAnswer d)) (x : Site d) (a : Port d) (hx : x ∉ past)
    (hs : ∀ q ∈ answers, q.1.1 = x → q.2 = q.1.2.opposite)
    (hpos : markedEnvironmentLaw d p
      ((past.restrict ⁻¹' previous) ∩ (fun f y => (f y).2) ⁻¹' probeHistoryEvent answers) ≠ 0) :
    let posterior := ((markedEnvironmentLaw d p)[|(past.restrict ⁻¹' previous) ∩
      (fun f y => (f y).2) ⁻¹' probeHistoryEvent answers]).map (fun field => (field x).2)
    (∑ b, max (probeDepartureVector posterior a b-probeDepartureVector (siteLaw d p) a b) 0) ≤ p := by
  intro posterior
  let μ := (markedEnvironmentLaw d p)[|(past.restrict ⁻¹' previous) ∩
    (fun f y => (f y).2) ⁻¹' probeHistoryEvent answers]
  haveI : IsProbabilityMeasure μ := cond_isProbabilityMeasure hpos
  haveI : IsProbabilityMeasure posterior := ⟨by
    let eval := fun field : Site d → Bool × Matching d => (field x).2
    have he : Measurable eval := measurable_snd.comp (measurable_pi_apply x)
    change (μ.map eval) Set.univ = 1
    rw [Measure.map_apply he MeasurableSet.univ]
    simp⟩
  apply probeDeparture_discrepancy_le hp posterior a
  have h := markedProbeHistory_straight_site_law p past previous answers x hx hs hpos
  change posterior = _ at h
  rw [h]
  exact siteLaw_straightReport_nonstraight_le hp _ a

/-- At a site absent from both the previous and current records,
the next probe departure has the exact original matching law. -/
theorem markedProbeHistory_fresh_site_law {d : ℕ} (p : ℝ)
    (past : Finset (Site d)) (previous : Set (past → Bool × Matching d))
    (answers : List (ProbeAnswer d)) (x : Site d) (hx : x ∉ past)
    (hfresh : ∀ q ∈ answers, q.1.1 ≠ x)
    (hpos : markedEnvironmentLaw d p
      ((past.restrict ⁻¹' previous) ∩ (fun f y => (f y).2) ⁻¹' probeHistoryEvent answers) ≠ 0) :
    ((markedEnvironmentLaw d p)[|(past.restrict ⁻¹' previous) ∩
      (fun f y => (f y).2) ⁻¹' probeHistoryEvent answers]).map (fun field => (field x).2) =
      siteLaw d p := by
  have h := markedProbeHistory_straight_site_law p past previous answers x hx
    (fun q hq hx' => (hfresh q hq hx').elim) hpos
  have hz : probeAtSite answers x = ∅ := by
    unfold probeAtSite
    have he : answers.filter (fun q => q.1.1 == x) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro q hq
      simp [hfresh q hq]
    simp [he]
  have hS : straightReport (∅ : Finset (Port d)) = Set.univ := by ext; simp [straightReport]
  rwa [hz,hS,cond_univ] at h

/-- A previous disclosure of an unmarked site certifies a straight
departure whenever that site is queried again. The complete
probability comparison charges at most `p` at such a query. -/
theorem markedProbe_known_blank_discrepancy_le {d : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (event : Set (Site d → Bool × Matching d)) (hevent : MeasurableSet event)
    (x : Site d) (a : Port d) (hblank : ∀ f ∈ event, (f x).1 = false)
    (hpos : markedEnvironmentLaw d p event ≠ 0) :
    let posterior := ((markedEnvironmentLaw d p)[|event]).map (fun field => (field x).2)
    (∑ b, max (probeDepartureVector posterior a b-probeDepartureVector (siteLaw d p) a b) 0) ≤ p := by
  intro posterior
  let μ := (markedEnvironmentLaw d p)[|event]
  let eval := fun field : Site d → Bool × Matching d => (field x).2
  have he : Measurable eval := measurable_snd.comp (measurable_pi_apply x)
  haveI : IsProbabilityMeasure μ := cond_isProbabilityMeasure hpos
  haveI : IsProbabilityMeasure posterior := ⟨by
    change (μ.map eval) Set.univ = 1
    rw [Measure.map_apply he MeasurableSet.univ]
    simp⟩
  apply probeDeparture_discrepancy_le hp posterior a
  let T : Set (Matching d) := {m | m a ≠ a.opposite}
  have hnull : markedEnvironmentLaw d p (event ∩ eval ⁻¹' T) = 0 := by
    refine le_antisymm ?_ bot_le
    suffices ∀ᵐ f ∂markedEnvironmentLaw d p, f ∈ event ∩ eval ⁻¹' T → f ∈ (∅ : Set _) by
      simpa using measure_mono_ae this
    filter_upwards [markedEnvironment_blank_ae d p] with f hf hh
    exact (hh.2 (by simp [eval,hf x (hblank f hh.1),Matching.straight])).elim
  change ((μ.map eval) T).toReal ≤ p
  rw [Measure.map_apply he MeasurableSet.of_discrete,show μ = (markedEnvironmentLaw d p)[|event] from rfl,
    cond_apply hevent,hnull,mul_zero]
  simpa using hp.1

end LorentzMirror.Retention
