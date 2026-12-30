import LorentzMirror.Escape.Retention.FullMarkedRecordProjection
import LorentzMirror.Escape.Retention.ProbeAdaptiveMarkAbort
import LorentzMirror.Escape.Retention.PhysicalFrozenSurvivalMass

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory LorentzMirror.Escape.Coefficient
open scoped Classical ProbabilityTheory

variable {d : ℕ}

/-- A realizable adaptive history is a singleton rectangle on the
actually queried sites, even when a site is queried more than once. -/
theorem adaptiveMarkRecord_fiber
    (choose : List (MarkedSite d) → Site d) (ξ : MarkedEnvironment d) (n : ℕ) :
    {η | adaptiveMarkRecord choose η n = adaptiveMarkRecord choose ξ n} =
      (adaptiveMarkSites choose (adaptiveMarkRecord choose ξ n)).restrict (π := fun _ => MarkedSite d) ⁻¹'
        {(adaptiveMarkSites choose (adaptiveMarkRecord choose ξ n)).restrict ξ} := by
  ext η
  change adaptiveMarkRecord choose η n = adaptiveMarkRecord choose ξ n ↔ _
  induction n with
  | zero =>
      simp only [adaptiveMarkRecord,adaptiveMarkSites,Set.mem_preimage,true_iff]
      funext a
      exact (Finset.notMem_empty a.val a.property).elim
  | succ n ih =>
      let h := adaptiveMarkRecord choose ξ n
      let known := adaptiveMarkSites choose h
      have earlier :
          adaptiveMarkRecord choose η n = h ↔ ∀ a ∈ known, η a = ξ a := by
        rw [ih]
        change known.restrict η = known.restrict ξ ↔ _
        exact ⟨fun e a ha => congrFun e ⟨a,ha⟩,fun e => funext fun a => e a.val a.property⟩
      constructor
      · change η (choose (adaptiveMarkRecord choose η n)) :: adaptiveMarkRecord choose η n =
          ξ (choose h) :: h → _
        intro he
        obtain ⟨hh,ht⟩ := List.cons.inj he
        rw [ht] at hh
        change (insert (choose h) known : Finset (Site d)).restrict η =
          (insert (choose h) known : Finset (Site d)).restrict ξ
        funext a
        rcases Finset.mem_insert.mp a.property with ea | ha
        · change η a.val = ξ a.val
          rw [ea]
          exact hh
        · exact earlier.mp ht _ ha
      · change (insert (choose h) known : Finset (Site d)).restrict η =
          (insert (choose h) known : Finset (Site d)).restrict ξ → _
        intro he
        have ht := earlier.mpr fun a ha => congrFun he ⟨a,Finset.mem_insert_of_mem ha⟩
        have hh := congrFun he ⟨choose h,Finset.mem_insert_self _ _⟩
        change η (choose (adaptiveMarkRecord choose η n)) :: adaptiveMarkRecord choose η n =
          ξ (choose h) :: h
        rw [ht]
        exact congrArg (fun x => x :: h) hh

theorem adaptiveMarkRecord_fiber_measurable
    (choose : List (MarkedSite d) → Site d) (ξ : MarkedEnvironment d) (n : ℕ) :
    MeasurableSet {η | adaptiveMarkRecord choose η n = adaptiveMarkRecord choose ξ n} := by
  rw [adaptiveMarkRecord_fiber]
  exact (adaptiveMarkSites choose (adaptiveMarkRecord choose ξ n)).measurable_restrict
    MeasurableSet.of_discrete

/-- Every positive-probability adaptive record gives the positive
ordinary prior cell required by the finite one-probe estimate. -/
theorem adaptiveMarkRecord_probePriorEvent_pos
    (p : ℝ) (choose : List (MarkedSite d) → Site d) (ξ : MarkedEnvironment d) (n : ℕ)
    (hpos : markedEnvironmentLaw d p
      {η | adaptiveMarkRecord choose η n = adaptiveMarkRecord choose ξ n} ≠ 0) :
    let known := adaptiveMarkSites choose (adaptiveMarkRecord choose ξ n)
    environmentLaw d p (probePriorEvent known (known.restrict fun x => (ξ x).2) []) ≠ 0 := by
  intro known
  rw [adaptiveMarkRecord_fiber] at hpos
  simp [probePriorEvent,probeHistoryEvent]
  exact matching_record_pos_of_full_marked d p known (known.restrict ξ) hpos

/-- Projecting the law after the exact adaptive marked record gives
the matching posterior fixed on the queried sites of that record. -/
theorem adaptiveMarkRecord_environment_projection
    (p : ℝ) (choose : List (MarkedSite d) → Site d) (ξ : MarkedEnvironment d) (n : ℕ)
    (hpos : markedEnvironmentLaw d p
      {η | adaptiveMarkRecord choose η n = adaptiveMarkRecord choose ξ n} ≠ 0) :
    let known := adaptiveMarkSites choose (adaptiveMarkRecord choose ξ n)
    ((markedEnvironmentLaw d p)[|{η | adaptiveMarkRecord choose η n =
      adaptiveMarkRecord choose ξ n}]).map (fun η x => (η x).2) =
      (environmentLaw d p)[|known.restrict ⁻¹' {known.restrict (fun x => (ξ x).2)}] := by
  intro known
  rw [adaptiveMarkRecord_fiber] at hpos ⊢
  apply fullMarkedRecord_environment_projection d p known (known.restrict ξ) hpos

/-- Any matching-measurable event, including frozen survival, has
its exact ordinary matching posterior after the full adaptive record. -/
theorem adaptiveMarkRecord_matching_event_probability
    (p : ℝ) (choose : List (MarkedSite d) → Site d) (ξ : MarkedEnvironment d) (n : ℕ)
    (hpos : markedEnvironmentLaw d p
      {η | adaptiveMarkRecord choose η n = adaptiveMarkRecord choose ξ n} ≠ 0)
    (E : Set (Environment d)) (hE : MeasurableSet E) :
    let known := adaptiveMarkSites choose (adaptiveMarkRecord choose ξ n)
    ((markedEnvironmentLaw d p)[|{η | adaptiveMarkRecord choose η n =
      adaptiveMarkRecord choose ξ n}]) {η | (fun x => (η x).2) ∈ E} =
      ((environmentLaw d p)[|known.restrict ⁻¹' {known.restrict (fun x => (ξ x).2)}]) E := by
  intro known
  have hproject : Measurable (fun η : MarkedEnvironment d => fun x => (η x).2) :=
    Measurable.of_eval fun x => measurable_snd.comp (measurable_pi_apply x)
  have he := congrArg (fun m : Measure (Environment d) => m E)
    (adaptiveMarkRecord_environment_projection p choose ξ n hpos)
  exact (Measure.map_apply hproject hE).symm.trans he

/-- Applying the exact adaptive marked posterior to the next
frozen survival event gives the conditional mass used by the
one-probe theorem, with an empty new-probe departure record. -/
theorem adaptiveMarkRecord_frozen_survival_probability
    (p : ℝ) (choose : List (MarkedSite d) → Site d) (ξ : MarkedEnvironment d) (n : ℕ)
    (hpos : markedEnvironmentLaw d p
      {η | adaptiveMarkRecord choose η n = adaptiveMarkRecord choose ξ n} ≠ 0)
    {ι : Type*} (links : ExteriorLinks ι d) (physical : ι → Site d)
    (start : ι × Port d) (horizon : ℕ) :
    let known := adaptiveMarkSites choose (adaptiveMarkRecord choose ξ n)
    ((markedEnvironmentLaw d p)[|{η | adaptiveMarkRecord choose η n =
      adaptiveMarkRecord choose ξ n}])
      {η | frozenProbeSurvives links physical (fun x => (η x).2) horizon start} =
      ((environmentLaw d p)[|probePriorEvent known (known.restrict (fun x => (ξ x).2)) []])
        {ω | frozenProbeSurvives links physical ω horizon start} := by
  intro known
  simpa [probePriorEvent,probeHistoryEvent] using
    adaptiveMarkRecord_matching_event_probability p choose ξ n hpos
      {ω | frozenProbeSurvives links physical ω horizon start}
      (frozenProbeSurvival_measurable links physical horizon start)

end LorentzMirror.Retention
