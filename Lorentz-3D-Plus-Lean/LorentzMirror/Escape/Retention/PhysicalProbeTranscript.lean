import LorentzMirror.Escape.Retention.ExteriorKernel
import LorentzMirror.Escape.Retention.StraightPosterior
import LorentzMirror.Escape.Retention.AdaptiveProbeComparison

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory

variable {d : ℕ}

/-- A query observes only the matching partner of the incoming
half-port, even when the full site is hidden. -/
abbrev ProbeAnswer (d : ℕ) := State d × Port d

/-- Fixed-exterior finite probe, killed at an unmatched departure.
A further stopping test can terminate a probe on its own history. -/
def probeTranscript (L : ExteriorLinks (Site d) d) (ω : Environment d)
    (stop : List (ProbeAnswer d) → State d → Bool) :
    ℕ → List (ProbeAnswer d) → Option (State d) → List (ProbeAnswer d)
  | 0, _, _ => []
  | _+1, _, none => []
  | n+1, past, some a =>
    if stop past a then [] else
      let b := ω a.1 a.2
      (a,b) :: probeTranscript L ω stop n ((a,b)::past) (L.move (a.1,b))

def probeHistoryEvent (answers : List (ProbeAnswer d)) : Set (Environment d) :=
  {ω | ∀ q ∈ answers, ω q.1.1 q.1.2 = q.2}

/-- The exact online fixed-exterior history is a cylinder whose only
constraints are the recorded departure pins. -/
theorem probeTranscript_replay (L : ExteriorLinks (Site d) d)
    (stop : List (ProbeAnswer d) → State d → Bool) (n : ℕ)
    (past : List (ProbeAnswer d)) (start : Option (State d)) (ω η : Environment d) :
    probeTranscript L η stop n past start = probeTranscript L ω stop n past start ↔
      η ∈ probeHistoryEvent (probeTranscript L ω stop n past start) := by
  induction n generalizing past start with
  | zero => simp [probeTranscript,probeHistoryEvent]
  | succ n ih =>
    cases start with
    | none => simp [probeTranscript,probeHistoryEvent]
    | some a =>
      by_cases h : stop past a = true
      · simp [probeTranscript,probeHistoryEvent,h]
      · have unfold_eq (ξ : Environment d) : probeTranscript L ξ stop (n+1) past (some a) =
            (a,ξ a.1 a.2) :: probeTranscript L ξ stop n ((a,ξ a.1 a.2)::past)
              (L.move (a.1,ξ a.1 a.2)) := by simp [probeTranscript,h]
        rw [unfold_eq η,unfold_eq ω]
        constructor
        · intro he
          have hb : η a.1 a.2 = ω a.1 a.2 := congrArg Prod.snd (List.cons.inj he).1
          have ht := (List.cons.inj he).2
          rw [hb] at ht
          have hp := (ih ((a,ω a.1 a.2)::past) (L.move (a.1,ω a.1 a.2))).mp ht
          intro q hq
          rcases List.mem_cons.mp hq with heq | hq
          · rw [heq]
            exact hb
          · exact hp q hq
        · intro hp
          have hb : η a.1 a.2 = ω a.1 a.2 := hp _ List.mem_cons_self
          rw [hb]
          congr 1
          exact (ih _ _).mpr (fun q hq => hp q (List.mem_cons_of_mem _ hq))

/-- All previous query sites other than the site about to be queried. -/
def probeOtherSites (answers : List (ProbeAnswer d)) (x : Site d) : Finset (Site d) :=
  (answers.map (fun q => q.1.1)).toFinset.erase x

def probeAtSite (answers : List (ProbeAnswer d)) (x : Site d) : Finset (Port d) :=
  ((answers.filter fun q => q.1.1 == x).map (fun q => q.1.2)).toFinset

theorem probeAtSite_mem (answers : List (ProbeAnswer d)) (x : Site d) (a : Port d) :
    a ∈ probeAtSite answers x ↔ ∃ q ∈ answers, q.1.1 = x ∧ q.1.2 = a := by
  simp [probeAtSite,and_assoc]

/-- Split the physical history into an exterior cylinder and the local
straight report at the current site. -/
theorem probeHistoryEvent_split_straight (answers : List (ProbeAnswer d)) (x : Site d)
    (hs : ∀ q ∈ answers, q.1.1 = x → q.2 = q.1.2.opposite) :
    ∃ report : Set (probeOtherSites answers x → Matching d), MeasurableSet report ∧
      probeHistoryEvent answers = (probeOtherSites answers x).restrict ⁻¹' report ∩
        ((fun ω : Environment d => ω x) ⁻¹' straightReport (probeAtSite answers x)) := by
  let other := probeOtherSites answers x
  have hm (q : ProbeAnswer d) (hq : q ∈ answers) (hne : q.1.1 ≠ x) : q.1.1 ∈ other :=
    Finset.mem_erase.mpr ⟨hne,List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,hq,rfl⟩)⟩
  let report : Set (other → Matching d) :=
    {f | ∀ q (hq : q ∈ answers) (hne : q.1.1 ≠ x), f ⟨_,hm q hq hne⟩ q.1.2 = q.2}
  refine ⟨report,MeasurableSet.of_discrete,?_⟩
  ext ω
  constructor
  · intro h
    refine ⟨fun q hq _ => h q hq,?_⟩
    intro a ha
    obtain ⟨q,hq,hqx,rfl⟩ := (probeAtSite_mem answers x a).mp ha
    have he := h q hq
    rwa [hqx,hs q hq hqx] at he
  · rintro ⟨ho,hl⟩ q hq
    by_cases hqx : q.1.1 = x
    · have ha : q.1.2 ∈ probeAtSite answers x := (probeAtSite_mem answers x q.1.2).mpr ⟨q,hq,hqx,rfl⟩
      have hh := hl q.1.2 ha
      rw [hqx,hs q hq hqx]
      exact hh
    · exact ho q hq hqx

/-- Conditioning on a positive-probability departure history leaves
the exact straight-report posterior at any previously queried site
whose observed departures were all straight. -/
theorem probeHistory_straight_site_law (p : ℝ) (answers : List (ProbeAnswer d)) (x : Site d)
    (hs : ∀ q ∈ answers, q.1.1 = x → q.2 = q.1.2.opposite)
    (hpos : environmentLaw d p (probeHistoryEvent answers) ≠ 0) :
    ((environmentLaw d p)[|probeHistoryEvent answers]).map (fun ω : Environment d => ω x) =
    (siteLaw d p)[|straightReport (probeAtSite answers x)] := by
  obtain ⟨report,hreport,he⟩ := probeHistoryEvent_split_straight answers x hs
  have hn : x ∉ probeOtherSites answers x := by simp [probeOtherSites]
  have hp : environmentLaw d p ((probeOtherSites answers x).restrict ⁻¹' report) ≠ 0 := by
    intro h
    apply hpos
    rw [he]
    exact measure_mono_null Set.inter_subset_left h
  rw [he]
  exact environmentLaw_cond_other_and_straight p _ x hn report hreport hp _

end LorentzMirror.Retention

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory

variable {d : ℕ}

/-- One-departure law at a specified incoming half-port, as a finite
probability vector. It can be instantiated on either the fresh site
law or its frozen posterior. -/
noncomputable def probeDepartureVector (μ : Measure (Matching d)) (a : Port d)
    (b : Port d) : ℝ := (μ {m | m a = b}).toReal

theorem probeDepartureVector_sum (μ : Measure (Matching d)) [IsProbabilityMeasure μ]
    (a : Port d) : ∑ b, probeDepartureVector μ a b = 1 := by
  let ν := μ.map (fun m : Matching d => m a)
  haveI : IsProbabilityMeasure ν := ⟨by
    rw [show ν = μ.map (fun m : Matching d => m a) from rfl,
      Measure.map_apply Measurable.of_discrete MeasurableSet.univ]
    simp⟩
  have he (b : Port d) : probeDepartureVector μ a b = (ν {b}).toReal := by
    unfold probeDepartureVector ν
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    rfl
  simp_rw [he]
  rw [← ENNReal.toReal_sum (fun b _ => measure_ne_top ν {b})]
  simp

private theorem probeDepartureVector_off (μ : Measure (Matching d)) [IsProbabilityMeasure μ]
    (a : Port d) :
    (∑ b ∈ Finset.univ.erase a.opposite, probeDepartureVector μ a b) =
      (μ {m | m a ≠ a.opposite}).toReal := by
  let ν := μ.map (fun m : Matching d => m a)
  haveI : IsProbabilityMeasure ν := ⟨by
    rw [show ν = μ.map (fun m : Matching d => m a) from rfl,
      Measure.map_apply Measurable.of_discrete MeasurableSet.univ]
    simp⟩
  have he (b : Port d) : probeDepartureVector μ a b = (ν {b}).toReal := by
    unfold probeDepartureVector ν
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    rfl
  simp_rw [he]
  rw [← ENNReal.toReal_sum (fun b _ => measure_ne_top ν {b}),sum_measure_singleton]
  unfold ν
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have he' : (fun m : Matching d => m a) ⁻¹' (↑(Finset.univ.erase a.opposite) : Set (Port d)) =
      {m | m a ≠ a.opposite} := by
    ext b
    simp
  rw [he']

/-- If the frozen departure law has nonstraight mass at most
`p`, the fresh-to-frozen positive-part charge is at most `p`. -/
theorem probeDeparture_discrepancy_le {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (posterior : Measure (Matching d)) [IsProbabilityMeasure posterior] (a : Port d)
    (hoff : (posterior {m | m a ≠ a.opposite}).toReal ≤ p) :
    (∑ b, max (probeDepartureVector posterior a b-probeDepartureVector (siteLaw d p) a b) 0) ≤ p := by
  classical
  have hF : (∑ b ∈ Finset.univ.erase a.opposite, probeDepartureVector posterior a b) ≤ p := by
    rwa [probeDepartureVector_off]
  have hR : (∑ b ∈ Finset.univ.erase a.opposite, probeDepartureVector (siteLaw d p) a b) ≤ p := by
    rw [probeDepartureVector_off]
    have he : straightReport (∅ : Finset (Port d)) = Set.univ := by
      ext m
      simp [straightReport]
    have h := siteLaw_straightReport_nonstraight_le hp ∅ a
    rwa [he,cond_univ] at h
  exact (positivePart_discrepancy_le (probeDepartureVector posterior a)
    (probeDepartureVector (siteLaw d p) a) a.opposite
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    (probeDepartureVector_sum posterior a) (probeDepartureVector_sum (siteLaw d p) a)).trans
    (by
      apply max_le
      · convert hF using 1
        apply Finset.sum_congr
        · ext b
          simp
        · intro _ _
          rfl
      · convert hR using 1
        apply Finset.sum_congr
        · ext b
          simp
        · intro _ _
          rfl)

/-- The actual frozen one-step discrepancy on a straight-only
history is at most `p`, in positive-part total variation. This is
the per-visit charge used for repeated blank observations. -/
theorem probeHistory_straight_discrepancy_le {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (answers : List (ProbeAnswer d)) (x : Site d) (a : Port d)
    (hs : ∀ q ∈ answers, q.1.1 = x → q.2 = q.1.2.opposite)
    (hpos : environmentLaw d p (probeHistoryEvent answers) ≠ 0) :
    let posterior := ((environmentLaw d p)[|probeHistoryEvent answers]).map
      (fun ω : Environment d => ω x)
    (∑ b, max (probeDepartureVector posterior a b-probeDepartureVector (siteLaw d p) a b) 0) ≤ p := by
  classical
  intro posterior
  let μ := (environmentLaw d p)[|probeHistoryEvent answers]
  haveI : IsProbabilityMeasure μ := cond_isProbabilityMeasure hpos
  haveI : IsProbabilityMeasure posterior := ⟨by
    change (μ.map (fun ω : Environment d => ω x)) Set.univ = 1
    rw [Measure.map_apply (measurable_pi_apply x) MeasurableSet.univ]
    simp⟩
  apply probeDeparture_discrepancy_le hp posterior a
  have he := probeHistory_straight_site_law p answers x hs hpos
  change posterior = _ at he
  rw [he]
  exact siteLaw_straightReport_nonstraight_le hp _ a

end LorentzMirror.Retention
