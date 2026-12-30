import LorentzMirror.Homogenization.RootedCutoffPass
import LorentzMirror.Homogenization.RootedGraphReconstruction
import LorentzMirror.Homogenization.IndependentStoppedScore

open MeasureTheory Set Filter
open scoped Classical Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The signed rooted law, with the two auxiliary walk tapes integrated out. -/
noncomputable def rootedSignedLaw (b d : ℕ) [NeZero b] (p : ℝ) (rate : I) :
    Measure (RootedSignedSample b d) :=
  ((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (commonSignLaw d)

noncomputable def rootedAssignedPayoff (f : State d → ℂ) (a : State d)
    (s : RootedSignedSample b d) : ℂ :=
  ((terminalReadout (sampleMatching s.1) (infiniteKept (sampleCut s.1))
    (reverseState a)).map (f ∘ Prod.snd)).getD 0

def rootedOutgoingCutSource (rank : State d → ℕ) (a : State d)
    (s : RootedSignedSample b d) : Prop :=
  sampleCut s.1 (physicalBond a) = true ∧ ¬ hasOutgoingPathWitness rank a s

variable (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)

local instance rootedProjectionReadoutSpace : MeasurableSpace (RootedGraphReadout d) := ⊤

/-- The sigma field of all exposed physical graph observations. -/
noncomputable def rootedGraphSigma : MeasurableSpace (RootedSignedSample b d) :=
  MeasurableSpace.comap
    (rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank) inferInstance

theorem rootedGraphSigma_le :
    rootedGraphSigma (B := B) (b := b) lineCap trailCap incompleteCap expansion rank ≤
      (inferInstance : MeasurableSpace (RootedSignedSample b d)) :=
  (measurable_rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank).comap_le

theorem measurable_rootedGraphWalkMean (a : State d) (f : State d → ℂ) :
    Measurable[rootedGraphSigma (B := B) lineCap trailCap incompleteCap expansion rank]
      (fun s : RootedSignedSample b d => reportedWalkMean a f
        (rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s)) :=
  (measurable_reportedWalkMean a f).comp (Measurable.of_comap_le le_rfl)

/-- A cut at the observed half makes that half active at time zero.
Consequently its direction bit determines source membership. -/
theorem rootedOutgoingCutSource_iff_report (a : State d) (s : RootedSignedSample b d) :
    rootedOutgoingCutSource rank a s ↔
      let r := rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s a
      r.1 = true ∧ r.2.2.2.1 = false := by
  change (_ ∧ _) ↔ (_ ∧ _)
  simp only [rootedGraphReport, rootedGraphAt]
  constructor
  · rintro ⟨hc, hd⟩
    exact ⟨hc, by simp [hd]⟩
  · rintro ⟨hc, hd⟩
    have ha : Active (sampleMatching s.1) (infiniteKept (sampleCut s.1)) a :=
      Or.inl ⟨0, by simp [hc]⟩
    exact ⟨hc, by simpa [ha] using hd⟩

theorem measurableSet_rootedOutgoingCutSource (a : State d) :
    MeasurableSet[rootedGraphSigma (B := B) (b := b) lineCap trailCap incompleteCap expansion rank]
      {s | rootedOutgoingCutSource rank a s} := by
  change MeasurableSet[MeasurableSpace.comap
    (rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank) inferInstance] _
  let E : Set (RootedGraphReadout d) := {r | r.1 = true ∧ r.2.2.2.1 = false}
  have hE : @MeasurableSet (RootedGraphReadout d) rootedProjectionReadoutSpace E := trivial
  refine ⟨(fun g : RootedGraphReport d => g a) ⁻¹' E, (measurable_pi_apply a) hE, ?_⟩
  exact Set.ext fun s =>
    (rootedOutgoingCutSource_iff_report (B := B) lineCap trailCap incompleteCap expansion rank a s).symm

/-- The localized score on the physical signed sample, using the two
conditional walk means decoded from its exposed graph. -/
noncomputable def rootedProjectedScore (ports : List (State d))
    (C : Set (List (RootedGraphReadout d))) (a other : State d) (f : State d → ℂ)
    (depth : ℕ) (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    (s : RootedSignedSample b d) : ℝ :=
  let report := rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s
  let c := ports.map report
  let test := g c ((List.range (depth+1)).map
    (rootedAssignedTrace (B := B) lineCap trailCap incompleteCap expansion s a))
  if c ∈ C ∧ rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank other s then
    exitScore (rootedAssignedPayoff f a s) (rootedAssignedPayoff f other s) test
      (reportedWalkMean a f report) (reportedWalkMean other f report)
  else 0

set_option maxHeartbeats 600000 in
theorem rootedInfiniteFullScore_integral_on_digits_eq_projected (E : Set (Fin d × ℕ → Fin b))
    (ports : List (State d))
    (C : Set (List (RootedGraphReadout d))) (a other : State d) (f : State d → ℂ)
    (depth : ℕ) (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ q, ‖f q‖ ≤ R) (hg : ∀ c path, ‖g c path‖ ≤ R)
    (p : ℝ) (rate : I) :
    (∫ z in {z : JointScoreSample b d | z.1.1 ∈ E}, rootedInfiniteFullScore (B := B) (b := b) lineCap trailCap incompleteCap expansion rank
      ports C a other f depth g z
      ∂((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d)) =
    ∫ s in {s : RootedSignedSample b d | s.1.1 ∈ E}, rootedProjectedScore (B := B) lineCap trailCap incompleteCap expansion rank
      ports C a other f depth g s ∂rootedSignedLaw b d p rate := by
  let D := ((gridDigitLaw b d).restrict E).prod (markedCutSampleLaw d p rate)
  let S := commonSignLaw d
  let W := walkCoinLaw d
  let T := W.prod W
  letI : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  letI : IsProbabilityMeasure S := by unfold S commonSignLaw; infer_instance
  letI : IsProbabilityMeasure W := walkCoinLaw_probability d
  let assoc := measurePreserving_prodAssoc D S T
  let F := rootedInfiniteFullScore (B := B) (b := b) lineCap trailCap incompleteCap expansion rank
    ports C a other f depth g
  have hm : Measurable F := by
    apply measurable_of_tendsto_metrizable (f := fun M => rootedInfiniteScore (B := B)
      lineCap trailCap incompleteCap expansion rank ports C a other f depth g M)
    · exact measurable_rootedInfiniteScore (B := B) lineCap trailCap incompleteCap expansion rank
        ports C a other f depth g
    · exact tendsto_pi_nhds.mpr fun z => tendsto_nhds_of_eventually_eq
        (rootedInfiniteScore_eventually_eq_full (B := B) lineCap trailCap incompleteCap
          expansion rank ports C a other f depth g z)
  have hbnd (z : RootedScorePoint b d) : ‖F z‖ ≤ 7 * R^2 := by
    simp only [F,rootedInfiniteFullScore,rootedInfiniteScoreWith,Real.norm_eq_abs]
    split
    · apply exitScore_abs_le
      · cases terminalReadout _ _ _ <;> simp [hf,hR]
      · cases terminalReadout _ _ _ <;> simp [hf,hR]
      · exact hg _ _
      · exact chartExitPayoff_norm_le _ _ _ hR hf _
      · exact chartExitPayoff_norm_le _ _ _ hR hf _
    · simp [pow_nonneg hR]
  let H : RootedSignedSample b d × ((ℕ → PortCoin d) × (ℕ → PortCoin d)) → ℝ :=
    F ∘ MeasurableEquiv.prodAssoc
  have hH : Integrable H ((D.prod S).prod T) :=
    Integrable.mono' (integrable_const (7 * R^2))
      (hm.comp assoc.measurable).aestronglyMeasurable (ae_of_all _ fun z => hbnd _)
  have hE₁ : {z : JointScoreSample b d | z.1.1 ∈ E} =
      (E ×ˢ (Set.univ : Set (MarkedCutSample d))) ×ˢ Set.univ := by ext z; simp
  have hE₂ : {s : RootedSignedSample b d | s.1.1 ∈ E} =
      (E ×ˢ (Set.univ : Set (MarkedCutSample d))) ×ˢ Set.univ := by ext s; simp
  rw [hE₁,hE₂]
  change (∫ z in ((E ×ˢ (Set.univ : Set (MarkedCutSample d))) ×ˢ Set.univ),
      F z ∂((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (S.prod T)) =
    ∫ s in ((E ×ˢ (Set.univ : Set (MarkedCutSample d))) ×ˢ Set.univ),
      rootedProjectedScore (B := B) lineCap trailCap incompleteCap expansion rank
        ports C a other f depth g s ∂((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod S
  simp only [← Measure.prod_restrict, Measure.restrict_univ]
  change (∫ z, F z ∂D.prod (S.prod T)) =
    ∫ s, rootedProjectedScore (B := B) lineCap trailCap incompleteCap expansion rank
      ports C a other f depth g s ∂D.prod S
  rw [← assoc.map_eq, integral_map assoc.measurable.aemeasurable hm.aestronglyMeasurable]
  change (∫ z, H z ∂(D.prod S).prod T) = _
  rw [integral_prod H hH]
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  let report := rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s
  let c := ports.map report
  let test := g c ((List.range (depth+1)).map
    (rootedAssignedTrace (B := B) lineCap trailCap incompleteCap expansion s a))
  let P (q : State d) := chartExitPayoff (reportedWalkChart report) (reportedSourceHead report q) f
  have hP (q : State d) : Integrable (P q) W :=
    Integrable.mono' (integrable_const R)
      (measurable_chartExitPayoff _ _ _).aestronglyMeasurable
      (ae_of_all _ fun tape => chartExitPayoff_norm_le _ _ _ hR hf tape)
  have hcond : (c ∈ C ∧ sampleCut s.1 (physicalBond a) = true ∧
      sampleCut s.1 (physicalBond other) = true ∧ ¬ hasOutgoingPathWitness rank a s ∧
      ¬ hasOutgoingPathWitness rank other s) ↔
      (c ∈ C ∧ rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank other s) := by
    unfold rootedOutgoingCutSource
    tauto
  have hHval (t : (ℕ → PortCoin d) × (ℕ → PortCoin d)) :
      H (s,t) = if c ∈ C ∧ rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank other s
        then exitScore (rootedAssignedPayoff f a s) (rootedAssignedPayoff f other s) test
          (P a t.1) (P other t.2) else 0 := by
    have ha := reportedSourceHead_eq_rootedSourceHead (B := B) lineCap trailCap incompleteCap expansion rank s a
    have hb := reportedSourceHead_eq_rootedSourceHead (B := B) lineCap trailCap incompleteCap expansion rank s other
    change F (s.1,(s.2,t)) = _
    simp only [F,rootedInfiniteFullScore,rootedInfiniteScoreWith,scoreSigned,rootedAssignedPayoff]
    change (if c ∈ C ∧ sampleCut s.1 (physicalBond a) = true ∧
        sampleCut s.1 (physicalBond other) = true ∧ ¬ hasOutgoingPathWitness rank a s ∧
        ¬ hasOutgoingPathWitness rank other s then exitScore _ _ test (chartExitPayoff _ _ f t.1)
      (chartExitPayoff _ _ f t.2) else 0) = _
    rw [if_congr hcond]
    · simp only [P, report, ha, hb,
        reportedWalkChart_eq_rootedInfiniteChart (B := B) lineCap trailCap incompleteCap expansion rank s a.2]
    · rfl
  simp_rw [hHval]
  change (∫ t, (if c ∈ C ∧ rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank other s
    then exitScore (rootedAssignedPayoff f a s) (rootedAssignedPayoff f other s) test (P a t.1)
      (P other t.2) else 0) ∂T) = _
  by_cases h : c ∈ C ∧ rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank other s
  · simp only [if_pos h]
    change _ = if c ∈ C ∧ rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank other s
      then exitScore _ _ test (∫ tape, P a tape ∂W) (∫ tape, P other tape ∂W) else 0
    rw [if_pos h]
    exact exitScore_integral_independent (hP a) (hP other) _ _ _
  · simp [h,show rootedProjectedScore (B := B) lineCap trailCap incompleteCap expansion rank
      ports C a other f depth g s = 0 from if_neg h]

set_option maxHeartbeats 600000 in
theorem rootedInfiniteFullScore_integral_eq_projected (ports : List (State d))
    (C : Set (List (RootedGraphReadout d))) (a other : State d) (f : State d → ℂ)
    (depth : ℕ) (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ q, ‖f q‖ ≤ R) (hg : ∀ c path, ‖g c path‖ ≤ R)
    (p : ℝ) (rate : I) :
    (∫ z, rootedInfiniteFullScore (B := B) (b := b) lineCap trailCap incompleteCap expansion rank
      ports C a other f depth g z
      ∂((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d)) =
    ∫ s, rootedProjectedScore (B := B) lineCap trailCap incompleteCap expansion rank
      ports C a other f depth g s ∂rootedSignedLaw b d p rate := by
  simpa using rootedInfiniteFullScore_integral_on_digits_eq_projected (B := B)
    lineCap trailCap incompleteCap expansion rank Set.univ ports C a other f depth g hR hf hg p rate

theorem rootedProjectedScore_integral_on_digits_nonpos (hr : Function.Injective rank)
    (E : Set (Fin d × ℕ → Fin b)) (hE : MeasurableSet E) (ports : List (State d))
    (C : Set (List (RootedGraphReadout d))) (a other : State d) (hne : a ≠ other)
    (f : State d → ℂ) (depth : ℕ)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ q, ‖f q‖ ≤ R) (hg : ∀ c path, ‖g c path‖ ≤ R)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    (∫ s in {s : RootedSignedSample b d | s.1.1 ∈ E}, rootedProjectedScore (B := B) lineCap trailCap incompleteCap expansion rank
      ports C a other f depth g s ∂rootedSignedLaw b d p rate) ≤ 0 := by
  rw [← rootedInfiniteFullScore_integral_on_digits_eq_projected (B := B) lineCap trailCap incompleteCap
    expansion rank E ports C a other f depth g hR hf hg p rate]
  exact rootedInfiniteFullScore_integral_on_digits_nonpos (B := B) E hE lineCap trailCap incompleteCap expansion
    rank hr ports C a other hne f depth g hR hf hg hb p rate hpos

theorem rootedProjectedScore_integral_nonpos (hr : Function.Injective rank) (ports : List (State d))
    (C : Set (List (RootedGraphReadout d))) (a other : State d) (hne : a ≠ other)
    (f : State d → ℂ) (depth : ℕ)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ q, ‖f q‖ ≤ R) (hg : ∀ c path, ‖g c path‖ ≤ R)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    (∫ s, rootedProjectedScore (B := B) lineCap trailCap incompleteCap expansion rank
      ports C a other f depth g s ∂rootedSignedLaw b d p rate) ≤ 0 := by
  simpa using rootedProjectedScore_integral_on_digits_nonpos (B := B) lineCap trailCap
    incompleteCap expansion rank hr Set.univ MeasurableSet.univ ports C a other hne f depth g
    hR hf hg hb p rate hpos

end LorentzMirror.Homogenization
