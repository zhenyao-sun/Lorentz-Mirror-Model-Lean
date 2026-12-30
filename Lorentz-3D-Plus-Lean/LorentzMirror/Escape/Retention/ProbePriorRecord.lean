import LorentzMirror.Escape.Retention.PhysicalProbeTranscript

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory BigOperators

variable {d : ℕ}

/-- Full answers carried over from previous probes, together with
the departure-only answers seen at the current probe. -/
def probePriorEvent (known : Finset (Site d)) (record : known → Matching d)
    (answers : List (ProbeAnswer d)) : Set (Environment d) :=
  (known.restrict ⁻¹' {record}) ∩ probeHistoryEvent answers

theorem probePriorEvent_measurable (known : Finset (Site d)) (record : known → Matching d)
    (answers : List (ProbeAnswer d)) : MeasurableSet (probePriorEvent known record answers) := by
  have hm (q : ProbeAnswer d) : MeasurableSet {ω : Environment d | ω q.1.1 q.1.2 = q.2} := by
    have hf : Measurable (fun m : Matching d => m q.1.2) := Measurable.of_discrete
    exact (hf.comp (measurable_pi_apply q.1.1)) (measurableSet_singleton q.2)
  have he : probeHistoryEvent answers =
      ⋂ q : ↥answers.toFinset, {ω : Environment d | ω q.val.1.1 q.val.1.2 = q.val.2} := by
    ext ω
    simp [probeHistoryEvent]
  unfold probePriorEvent
  rw [he]
  exact (known.measurable_restrict (measurableSet_singleton record)).inter
    (MeasurableSet.iInter fun q => hm q.val)

/-- The full previous record can be combined with the current
departure cylinder without changing the local straight posterior
at a site outside that previous record. -/
theorem probePriorEvent_unrecorded_law (p : ℝ) (known : Finset (Site d))
    (record : known → Matching d) (answers : List (ProbeAnswer d)) (x : Site d)
    (hx : x ∉ known)
    (hs : ∀ q ∈ answers, q.1.1 = x → q.2 = q.1.2.opposite)
    (hpos : environmentLaw d p (probePriorEvent known record answers) ≠ 0) :
    ((environmentLaw d p)[|probePriorEvent known record answers]).map (fun ω : Environment d => ω x) =
      (siteLaw d p)[|straightReport (probeAtSite answers x)] := by
  obtain ⟨preport,_,he⟩ := probeHistoryEvent_split_straight answers x hs
  let past := known ∪ probeOtherSites answers x
  have hknown : known ⊆ past := Finset.subset_union_left
  have hother : probeOtherSites answers x ⊆ past := Finset.subset_union_right
  let report : Set (past → Matching d) :=
    {f | (fun y : ↥known => f ⟨y.val,hknown y.property⟩) = record ∧
      (fun y : ↥(probeOtherSites answers x) => f ⟨y.val,hother y.property⟩) ∈ preport}
  have hn : x ∉ past := by simp [past,hx,probeOtherSites]
  have he' : probePriorEvent known record answers = (past.restrict ⁻¹' report) ∩
      ((fun ω : Environment d => ω x) ⁻¹' straightReport (probeAtSite answers x)) := by
    rw [probePriorEvent,he]
    ext ω
    change (known.restrict ω = record ∧
      (probeOtherSites answers x).restrict ω ∈ preport ∧
      ω x ∈ straightReport (probeAtSite answers x)) ↔
      (known.restrict ω = record ∧ (probeOtherSites answers x).restrict ω ∈ preport) ∧
        ω x ∈ straightReport (probeAtSite answers x)
    exact and_assoc.symm
  have hpositive : environmentLaw d p (past.restrict ⁻¹' report) ≠ 0 := by
    intro hz
    exact hpos (he'.symm ▸ measure_mono_null Set.inter_subset_left hz)
  rw [he']
  exact environmentLaw_cond_other_and_straight p past x hn report MeasurableSet.of_discrete hpositive _

/-- At an untouched site, the actual comparison kernel has exactly
the fresh local law. -/
theorem probePriorEvent_untouched_law (p : ℝ) (known : Finset (Site d))
    (record : known → Matching d) (answers : List (ProbeAnswer d)) (x : Site d)
    (hx : x ∉ known) (hfresh : ∀ q ∈ answers, q.1.1 ≠ x)
    (hpos : environmentLaw d p (probePriorEvent known record answers) ≠ 0) :
    ((environmentLaw d p)[|probePriorEvent known record answers]).map (fun ω : Environment d => ω x) =
      siteLaw d p := by
  have hempty : probeAtSite answers x = ∅ := by
    ext a
    constructor
    · intro ha
      obtain ⟨q,hq,he,_⟩ := (probeAtSite_mem answers x a).mp ha
      exact (hfresh q hq he).elim
    · simp
  rw [probePriorEvent_unrecorded_law p known record answers x hx
    (fun q hq h => (hfresh q hq h).elim) hpos,hempty]
  rw [show straightReport (∅ : Finset (Port d)) = Set.univ by ext m; simp [straightReport],cond_univ]

/-- A previously disclosed site has its exact recorded value,
even after further departure-only observations. -/
theorem probePriorEvent_recorded_law (p : ℝ) (known : Finset (Site d))
    (record : known → Matching d) (answers : List (ProbeAnswer d)) (x : ↥known)
    (hpos : environmentLaw d p (probePriorEvent known record answers) ≠ 0) :
    ((environmentLaw d p)[|probePriorEvent known record answers]).map (fun ω : Environment d => ω x.val) =
      Measure.dirac (record x) := by
  let E := probePriorEvent known record answers
  let μ := environmentLaw d p
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply x.val) hs,cond_apply
    (probePriorEvent_measurable known record answers),Measure.dirac_apply' _ hs]
  have hmatch (ω : Environment d) (h : ω ∈ E) : ω x.val = record x :=
    congrFun h.1 x
  by_cases h : record x ∈ s
  · have hh : ((fun ω : Environment d => ω x.val) ⁻¹' s) ∩ E = E := by
      ext ω
      exact ⟨And.right,fun he => ⟨by change ω x.val ∈ s; rwa [hmatch ω he],he⟩⟩
    rw [Set.inter_comm,hh,Set.indicator_of_mem h]
    exact ENNReal.inv_mul_cancel hpos (measure_ne_top _ _)
  · have hh : ((fun ω : Environment d => ω x.val) ⁻¹' s) ∩ E = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω ho
      apply h
      rw [← hmatch ω ho.2]
      exact ho.1
    rw [Set.inter_comm,hh,Set.indicator_of_notMem h,measure_empty,mul_zero]

/-- Actual frozen-to-fresh one-step charge at a safe repeat. Old
known blanks are included, as are current-probe sites with only
straight observations. -/
theorem probePriorEvent_safeRepeat_discrepancy_le {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (known : Finset (Site d)) (record : known → Matching d) (answers : List (ProbeAnswer d))
    (x : Site d) (a : Port d)
    (hblank : ∀ hx : x ∈ known, record ⟨x,hx⟩ = Matching.straight d)
    (hs : ∀ q ∈ answers, q.1.1 = x → q.2 = q.1.2.opposite)
    (hpos : environmentLaw d p (probePriorEvent known record answers) ≠ 0) :
    let posterior := ((environmentLaw d p)[|probePriorEvent known record answers]).map
      (fun ω : Environment d => ω x)
    (∑ b, max (probeDepartureVector posterior a b-probeDepartureVector (siteLaw d p) a b) 0) ≤ p := by
  intro posterior
  let μ := (environmentLaw d p)[|probePriorEvent known record answers]
  haveI : IsProbabilityMeasure μ := cond_isProbabilityMeasure hpos
  haveI : IsProbabilityMeasure posterior := ⟨by
    change (μ.map (fun ω : Environment d => ω x)) Set.univ = 1
    rw [Measure.map_apply (measurable_pi_apply x) MeasurableSet.univ]
    simp⟩
  apply probeDeparture_discrepancy_le hp posterior a
  by_cases hx : x ∈ known
  · rw [show posterior = Measure.dirac (record ⟨x,hx⟩) from
      probePriorEvent_recorded_law p known record answers ⟨x,hx⟩ hpos,hblank hx]
    have h : Matching.straight d ∉ {m : Matching d | m a ≠ a.opposite} := by exact fun hn => hn rfl
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_of_notMem h,ENNReal.toReal_zero]
    exact hp.1
  · rw [show posterior = _ from probePriorEvent_unrecorded_law p known record answers x hx hs hpos]
    exact siteLaw_straightReport_nonstraight_le hp _ a

/-- Extending a record by its next actual matching answer multiplies
its original mass by the local posterior departure probability.
This identity applies also to null prefix events. -/
theorem probePriorEvent_extend_mass (p : ℝ) (known : Finset (Site d))
    (record : known → Matching d) (answers : List (ProbeAnswer d))
    (x : Site d) (a b : Port d) :
    let μ := environmentLaw d p
    let E := probePriorEvent known record answers
    let posterior := (μ[|E]).map (fun ω : Environment d => ω x)
    (μ E).toReal * probeDepartureVector posterior a b =
      (μ (probePriorEvent known record (((x,a),b)::answers))).toReal := by
  intro μ E posterior
  let D : Set (Matching d) := {m | m a = b}
  let Y := fun ω : Environment d => ω x
  have hD : MeasurableSet D := MeasurableSet.of_discrete
  have hY : Measurable Y := measurable_pi_apply _
  have hE : MeasurableSet E := probePriorEvent_measurable known record answers
  have he : probePriorEvent known record (((x,a),b)::answers) = E ∩ Y ⁻¹' D := by
    ext ω
    simp only [probePriorEvent,probeHistoryEvent,Set.mem_inter_iff,Set.mem_setOf_eq,
      List.forall_mem_cons,Set.mem_preimage,Y,D,E]
    tauto
  rw [he]
  have hpost : probeDepartureVector posterior a b = (μ[|E] (Y ⁻¹' D)).toReal := by
    unfold probeDepartureVector posterior
    exact congrArg ENNReal.toReal (Measure.map_apply hY hD)
  rw [hpost,← ENNReal.toReal_mul,cond_apply hE]
  by_cases hzero : μ E = 0
  · have hz := measure_mono_null (μ := μ) (Set.inter_subset_left (s := E) (t := Y ⁻¹' D)) hzero
    simp [hzero,hz]
  · rw [← mul_assoc,ENNReal.mul_inv_cancel hzero (measure_ne_top _ _),one_mul]

/-- Safe history discrepancy using the actual fresh scattering
kernel and the exact frozen conditional prior record. -/
theorem probePriorEvent_safe_discrepancy_le {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (known : Finset (Site d)) (record : known → Matching d) (answers : List (ProbeAnswer d))
    (x : Site d) (a : Port d)
    (hblank : ∀ hx : x ∈ known, record ⟨x,hx⟩ = Matching.straight d)
    (hs : ∀ q ∈ answers, q.1.1 = x → q.2 = q.1.2.opposite)
    (hpos : environmentLaw d p (probePriorEvent known record answers) ≠ 0) :
    let posterior := ((environmentLaw d p)[|probePriorEvent known record answers]).map
      (fun ω : Environment d => ω x)
    (∑ b, max (probeDepartureVector posterior a b-freshScatter p a b) 0) ≤
      if x ∈ known ∨ ∃ q ∈ answers, q.1.1 = x then p else 0 := by
  intro posterior
  simp_rw [freshScatter_eq_siteLaw hp]
  by_cases h : x ∈ known ∨ ∃ q ∈ answers, q.1.1 = x
  · rw [ite_eq_left h]
    exact probePriorEvent_safeRepeat_discrepancy_le hp known record answers x a hblank hs hpos
  · rw [ite_eq_right h]
    have hfresh (q) (hq : q ∈ answers) : q.1.1 ≠ x := fun he => h (Or.inr ⟨q,hq,he⟩)
    rw [show posterior = siteLaw d p from
      probePriorEvent_untouched_law p known record answers x (fun hx => h (Or.inl hx)) hfresh hpos]
    simp [probeDepartureVector]

end LorentzMirror.Retention
