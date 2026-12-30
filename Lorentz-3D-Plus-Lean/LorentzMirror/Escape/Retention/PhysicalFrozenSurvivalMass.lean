import LorentzMirror.Escape.Retention.PhysicalPlaneDefectSurvival
import LorentzMirror.Escape.Retention.PhysicalProbeComparison

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory BigOperators

variable {d : ℕ} {ι : Type*}

/-- A word present in the frozen experiment produces exactly the
same final arrival as replaying its departures. -/
theorem physicalProbeReplay_eq_frozen_iterate (L : ExteriorLinks ι d) (physical : ι → Site d)
    (ω : Environment d) (start : Option (ι × Port d)) (w : List (Port d)) (h : List (Port d))
    (hw : ω ∈ frozenProbeWordEvent L physical w (physicalProbeReplay L physical start h).2) :
    (physicalProbeReplay L physical start (w.reverse++h)).2 =
      (frozenProbeStep L physical ω)^[w.length] (physicalProbeReplay L physical start h).2 := by
  induction w generalizing h with
  | nil => rfl
  | cons b w ih =>
      cases hs : (physicalProbeReplay L physical start h).2 with
      | none => simp [hs,frozenProbeWordEvent] at hw
      | some a =>
          rw [hs] at hw
          have h₁ : ω (physical a.1) a.2 = b := hw.1
          have he : (physicalProbeReplay L physical start (b::h)).2 = L.move (a.1,b) := by
            simp [physicalProbeReplay,hs]
          rw [List.reverse_cons,List.append_assoc,List.singleton_append,ih (b::h) (he.symm ▸ hw.2),
            List.length_cons,Function.iterate_succ_apply,he]
          simp [frozenProbeStep,h₁]

private theorem frozenProbeWordEvent_unique (L : ExteriorLinks ι d) (physical : ι → Site d)
    (ω : Environment d) (start : Option (ι × Port d)) (w v : List (Port d))
    (hlen : w.length = v.length) (hw : ω ∈ frozenProbeWordEvent L physical w start)
    (hv : ω ∈ frozenProbeWordEvent L physical v start) :
    w = v := by
  induction w generalizing v start with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons b w ih =>
      cases v with
      | nil => simp at hlen
      | cons c v =>
          cases start with
          | none => simp [frozenProbeWordEvent] at hw
          | some a =>
              have hb : ω (physical a.1) a.2 = b := hw.1
              have hc : ω (physical a.1) a.2 = c := hv.1
              have he := hb.symm.trans hc
              rw [← he] at hv ⊢
              exact congrArg (List.cons b) (ih _ _ (by simpa using hlen) hw.2 hv.2)

private theorem frozenProbeWordEvent_measurable (L : ExteriorLinks ι d) (physical : ι → Site d)
    (w : List (Port d)) (start : Option (ι × Port d)) :
    MeasurableSet (frozenProbeWordEvent L physical w start) := by
  induction w generalizing start with
  | nil => exact MeasurableSet.univ
  | cons b w ih =>
      cases start with
      | none => exact MeasurableSet.empty
      | some a =>
          have h : Measurable (fun m : Matching d => m a.2) := Measurable.of_discrete
          exact ((h.comp (measurable_pi_apply (physical a.1))) (measurableSet_singleton b)).inter (ih _)

private theorem frozenProbeWordEvent_exists_of_survives (L : ExteriorLinks ι d) (physical : ι → Site d)
    (ω : Environment d) (n : ℕ) (start : Option (ι × Port d))
    (hs : (frozenProbeStep L physical ω)^[n] start ≠ none) :
    ∃ w : ProbeWords d n, ω ∈ frozenProbeWordEvent L physical w.ports start := by
  induction n generalizing start with
  | zero => exact ⟨(),Set.mem_univ _⟩
  | succ n ih =>
      cases start with
      | none =>
          have hnone (k : ℕ) : (frozenProbeStep L physical ω)^[k] none = none := by
            induction k with
            | zero => rfl
            | succ k ih => rw [Function.iterate_succ_apply',ih]; rfl
          exact (hs (hnone _)).elim
      | some a =>
          rw [Function.iterate_succ_apply] at hs
          let b := ω (physical a.1) a.2
          obtain ⟨w,hw⟩ := ih (L.move (a.1,b)) hs
          exact ⟨(b,w),⟨rfl,hw⟩⟩

/-- Deterministic-time frozen survival depends measurably on the
physical matching field, even with an exterior ending the route. -/
theorem frozenProbeSurvival_measurable (L : ExteriorLinks ι d) (physical : ι → Site d)
    (n : ℕ) (start : ι × Port d) :
    MeasurableSet {ω | frozenProbeSurvives L physical ω n start} := by
  suffices h : ∀ a : Option (ι × Port d),
      MeasurableSet {ω | (frozenProbeStep L physical ω)^[n] a ≠ none} from h (some start)
  clear start
  induction n with
  | zero =>
      intro a
      cases a <;> simp
  | succ n ih =>
      intro a
      cases a with
      | none =>
          simpa [Function.iterate_succ_apply,frozenProbeStep] using ih none
      | some a =>
          have hE : {ω | (frozenProbeStep L physical ω)^[n+1] (some a) ≠ none} =
              ⋃ b : Port d, {ω | ω (physical a.1) a.2 = b} ∩
                {ω | (frozenProbeStep L physical ω)^[n] (L.move (a.1,b)) ≠ none} := by
            ext ω
            simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff,
              Function.iterate_succ_apply]
            change (frozenProbeStep L physical ω)^[n] (L.move (a.1,ω (physical a.1) a.2)) ≠ none ↔ _
            constructor
            · exact fun h => ⟨_,rfl,h⟩
            · rintro ⟨b,hb,h⟩
              rwa [hb]
          rw [hE]
          refine MeasurableSet.iUnion fun b => MeasurableSet.inter ?_ (ih _)
          have eval : Measurable (fun m : Matching d => m a.2) := Measurable.of_discrete
          exact (eval.comp (measurable_pi_apply (physical a.1))) (measurableSet_singleton b)

/-- The frozen physical survival payoff is exactly the joint
probability of survival and the full previously disclosed record. -/
theorem physicalProbeFrozenSurvival_joint_mass (L : ExteriorLinks ι d) (physical : ι → Site d)
    (p : ℝ) (start : ι × Port d) (known : Finset (Site d)) (record : known → Matching d) (n : ℕ) :
    let reward h := if (physicalProbeReplay L physical (some start) h).2 ≠ none then (1 : ℝ) else 0
    ((environmentLaw d p) (probePriorEvent known record [])).toReal *
      probePayoff (physicalProbeFrozenKernel L physical p (some start) known record) reward n [] =
      ((environmentLaw d p) (probePriorEvent known record [] ∩
        {ω | frozenProbeSurvives L physical ω n start})).toReal := by
  intro reward
  rw [physicalProbeFrozenPayoff_joint_mass]
  let E := probePriorEvent known record []
  let S := Finset.univ.filter fun w : ProbeWords d n =>
    (physicalProbeReplay L physical (some start) w.ports.reverse).2 ≠ none
  let A := fun w : ProbeWords d n => E ∩ frozenProbeWordEvent L physical w.ports (some start)
  have hsets : E ∩ {ω | frozenProbeSurvives L physical ω n start} = ⋃ w ∈ S, A w := by
    ext ω
    constructor
    · rintro ⟨hE,hs⟩
      obtain ⟨w,hw⟩ := frozenProbeWordEvent_exists_of_survives L physical ω n (some start) hs
      have hv := physicalProbeReplay_eq_frozen_iterate L physical ω (some start) w.ports [] hw
      simp only [physicalProbeReplay,List.append_nil,ProbeWords.ports_length] at hv
      have hS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w,hv.symm ▸ hs⟩
      exact Set.mem_iUnion.mpr ⟨w,Set.mem_iUnion.mpr ⟨hS,⟨hE,hw⟩⟩⟩
    · intro h
      obtain ⟨w,hw⟩ := Set.mem_iUnion.mp h
      obtain ⟨hS,hE,hw⟩ := Set.mem_iUnion.mp hw
      have hv := physicalProbeReplay_eq_frozen_iterate L physical ω (some start) w.ports [] hw
      simp only [physicalProbeReplay,List.append_nil,ProbeWords.ports_length] at hv
      refine ⟨hE,?_⟩
      change (frozenProbeStep L physical ω)^[n] (some start) ≠ none
      rw [← hv]
      exact (Finset.mem_filter.mp hS).2
  have hm (w) : MeasurableSet (A w) := (probePriorEvent_measurable known record []).inter
    (frozenProbeWordEvent_measurable L physical w.ports _)
  have hdis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (A i) (A j) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    apply hij
    apply ProbeWords.ports_injective
    exact frozenProbeWordEvent_unique L physical ω (some start) _ _
      (by simp) hi.2 hj.2
  rw [hsets,measure_biUnion_finset hdis (fun w _ => hm w)]
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  simp only [reward,A,E,mul_ite,mul_one,mul_zero,← Finset.sum_filter]
  rfl

/-- The actual conditional frozen survival probability is bounded
by the fresh surviving payoff and the first-unsafe and safe-repeat
prefix costs. The comparison acts on the physical clipped kernel. -/
theorem physicalProbeFrozenSurvival_cond_le (L : ExteriorLinks ι d) (physical : ι → Site d)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (start : ι × Port d) (known : Finset (Site d))
    (record : known → Matching d) (hpos : environmentLaw d p (probePriorEvent known record []) ≠ 0)
    (extra : List (Port d) → Prop) (n : ℕ) :
    let P := physicalProbeFreshKernel L physical p (some start)
    let repeatCost := physicalProbeRepeatCost L physical p (some start) known record
    let stop h := physicalProbeUnsafeCost L physical (some start) known record h = 1 ∨ extra h
    let S := probeSafeKernel P stop
    let reward h := if (physicalProbeReplay L physical (some start) h).2 ≠ none then (1 : ℝ) else 0
    (((environmentLaw d p)[|probePriorEvent known record []])
      {ω | frozenProbeSurvives L physical ω n start}).toReal ≤
      probePayoff S reward n [] +
      (∑ j ∈ Finset.range n, probePayoff S (fun h => @ite ℝ (stop h) (Classical.propDecidable _) 1 0) j []) +
      ∑ j ∈ Finset.range n, probePayoff S
        (fun h => @ite ℝ (stop h) (Classical.propDecidable _) 0 (repeatCost h)) j [] := by
  intro P repeatCost stop S reward
  let μ := environmentLaw d p
  let E := probePriorEvent known record []
  let D := {ω | frozenProbeSurvives L physical ω n start}
  have hm : MeasurableSet E := probePriorEvent_measurable known record []
  have hreal : (μ E).toReal ≠ 0 := (ENNReal.toReal_pos hpos (measure_ne_top _ _)).ne'
  have hcond : ((μ[|E]) D).toReal =
      probePayoff (physicalProbeFrozenKernel L physical p (some start) known record) reward n [] := by
    rw [cond_apply hm,ENNReal.toReal_mul,ENNReal.toReal_inv]
    change (μ E).toReal⁻¹ * (μ (E ∩ D)).toReal = _
    rw [← physicalProbeFrozenSurvival_joint_mass L physical p start known record n]
    field_simp
    rfl
  change ((μ[|E]) D).toReal ≤ _
  rw [hcond]
  exact physicalProbePayoff_le_firstUnsafe L physical hp (some start) known record extra reward
    (fun h => by unfold reward; split <;> norm_num) n

end LorentzMirror.Retention
