import LorentzMirror.Homogenization.RootedGraphLocalization
import LorentzMirror.Homogenization.RootedHierarchySigma

open MeasureTheory Set
open scoped Classical unitInterval ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]
variable (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)

local instance hierarchicalScoreDartSpace : MeasurableSpace (Option (PhysicalDart d)) := ⊤
local instance hierarchicalScoreReadoutSpace : MeasurableSpace (RootedGraphReadout d) := ⊤
local instance hierarchicalScoreListSpace {X : Type*} : MeasurableSpace (List X) := ⊤
local instance digitReadoutSpace (n : ℕ) : MeasurableSpace (GridDigitPrefix b d n) := ⊤

local instance digitReadoutSingleton (n : ℕ) :
    MeasurableSingletonClass (GridDigitPrefix b d n) := ⟨fun _ => trivial⟩

private theorem rootedGraphCylinder_measurable_rootedGraphCoordinates
    (hr : Function.Injective rank) (k : ℕ) :
    Measurable[rootedGraphCoordinates (B := B) (b := b)
      lineCap trailCap incompleteCap expansion rank k]
      (rootedGraphCylinder (B := B) lineCap trailCap incompleteCap expansion rank
        (rootedPrefixPorts rank k)) := by
  have h (ports : List (State d)) (hp : ∀ q ∈ ports, rank q ≤ k) :
      Measurable[rootedGraphCoordinates (B := B) (b := b)
        lineCap trailCap incompleteCap expansion rank k]
        (rootedGraphCylinder (B := B) lineCap trailCap incompleteCap expansion rank ports) := by
    induction ports with
    | nil => exact measurable_const
    | cons q qs ih =>
      have hq : Measurable[rootedGraphCoordinates (B := B) (b := b)
          lineCap trailCap incompleteCap expansion rank k]
          (fun s : RootedSignedSample b d => rootedGraphAt (B := B)
            lineCap trailCap incompleteCap expansion rank s q) := by
        apply Measurable.of_comap_le
        unfold rootedGraphCoordinates
        exact (le_iSup (fun _ : rank q ≤ k => _) (hp q List.mem_cons_self)).trans
          (le_iSup (fun u => ⨆ _ : rank u ≤ k,
            MeasurableSpace.comap (fun s : RootedSignedSample b d => rootedGraphAt (B := B)
              lineCap trailCap incompleteCap expansion rank s u) ⊤) q)
      exact (measurable_of_countable (fun u : RootedGraphReadout d × List (RootedGraphReadout d) =>
        u.1 :: u.2)).comp (hq.prodMk (ih (fun u hu => hp u (List.mem_cons_of_mem q hu))))
  exact h _ fun q hq => (mem_rootedPrefixPorts rank hr q k).mp hq

private theorem measurable_hierarchicalPrefixTest (a : State d) (n : ℕ)
    (g : GridDigitPrefix b d (n+1) → List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ) :
    Measurable (fun s : RootedSignedSample b d =>
      let z := rootedHierarchicalPrefixObservation (B := B) lineCap trailCap incompleteCap expansion rank a n s
      g z.1 z.2.1 z.2.2) := by
  let U (s : RootedSignedSample b d) := readDigitPrefix (n+1) s.1.1
  have hU : Measurable U := (measurable_readDigitPrefix_finite (n+1)).comp
    (measurable_fst.comp measurable_fst)
  have hG := measurable_rootedGraphCylinder (B := B) (b := b) lineCap trailCap incompleteCap
    expansion rank (rootedPrefixPorts rank n)
  have hP (js : List ℕ) : Measurable (fun s : RootedSignedSample b d =>
      js.map (rootedAssignedTrace (B := B) lineCap trailCap incompleteCap expansion s a)) := by
    induction js with
    | nil => exact measurable_const
    | cons j js ih =>
      exact (measurable_of_countable (fun z : Option (PhysicalDart d) × List (Option (PhysicalDart d)) =>
        z.1 :: z.2)).comp
        ((measurable_rootedAssignedTrace (B := B) lineCap trailCap incompleteCap expansion a j).prodMk ih)
  exact (measurable_of_countable (fun z : GridDigitPrefix b d (n+1) ×
    (List (RootedGraphReadout d) × List (Option (PhysicalDart d))) =>
    g z.1 z.2.1 z.2.2)).comp (hU.prodMk (hG.prodMk (hP _)))

set_option maxHeartbeats 800000 in
/-- The localized two-source score bound holds on the complete hierarchy
and physical graph field. A finite joint test is split on its digit
values before applying the physical cylinder inequality. -/
theorem rootedProjectedScore_integral_on_hierarchy (hr : Function.Injective rank)
    (a other : State d) (hne : a ≠ other) (f : State d → ℂ) (n : ℕ)
    (C : Set (RootedSignedSample b d))
    (hC : MeasurableSet[rootedHierarchicalGraphSigma (B := B)
      lineCap trailCap incompleteCap expansion rank] C)
    (g : GridDigitPrefix b d (n+1) → List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ q, ‖f q‖ ≤ R) (hg : ∀ e c path, ‖g e c path‖ ≤ R)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    let G := {s : RootedSignedSample b d |
      rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank other s}
    let F (s : RootedSignedSample b d) :=
      let r := rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s
      let z := rootedHierarchicalPrefixObservation (B := B) lineCap trailCap incompleteCap expansion rank a n s
      exitScore (rootedAssignedPayoff f a s) (rootedAssignedPayoff f other s) (g z.1 z.2.1 z.2.2)
        (reportedWalkMean a f r) (reportedWalkMean other f r)
    (∫ s in C ∩ G, F s ∂rootedSignedLaw b d p rate) ≤ 0 := by
  intro G F
  let μ := rootedSignedLaw b d p rate
  letI : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  letI : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw; infer_instance
  have hLe := sup_le (rootedDigitSigma_le (b := b) (d := d))
    (rootedGraphSigma_le (B := B) (b := b) lineCap trailCap incompleteCap expansion rank)
  have hG : MeasurableSet G := (rootedGraphSigma_le (B := B) lineCap trailCap incompleteCap expansion rank) _
    (measurableSet_rootedTwoSourceGate (B := B) lineCap trailCap incompleteCap expansion rank a other)
  have hF : Measurable F := by
    let W : RootedSignedSample b d → ℂ × ℂ × ℂ × ℂ × ℂ := fun s =>
      (rootedAssignedPayoff f a s, rootedAssignedPayoff f other s,
        (let z := rootedHierarchicalPrefixObservation (B := B) lineCap trailCap incompleteCap expansion rank a n s
         g z.1 z.2.1 z.2.2),
        reportedWalkMean a f (rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s),
        reportedWalkMean other f (rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s))
    have hA := measurable_rootedAssignedPayoff (b := b) f a
    have hB := measurable_rootedAssignedPayoff (b := b) f other
    have hR := measurable_rootedGraphReport (B := B) (b := b) lineCap trailCap incompleteCap expansion rank
    have hw₁ := (measurable_reportedWalkMean a f).comp hR
    have hw₂ := (measurable_reportedWalkMean other f).comp hR
    have hg₀ := measurable_hierarchicalPrefixTest (B := B) (b := b)
      lineCap trailCap incompleteCap expansion rank a n g
    have hW : Measurable W := hA.prodMk (hB.prodMk (hg₀.prodMk (hw₁.prodMk hw₂)))
    have hex : Measurable (fun z : ℂ × ℂ × ℂ × ℂ × ℂ =>
        exitScore z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
      apply Continuous.measurable
      unfold exitScore payoffPair
      fun_prop
    change Measurable ((fun z : ℂ × ℂ × ℂ × ℂ × ℂ =>
        exitScore z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) ∘ W)
    exact hex.comp hW
  have hIF : MemLp F 2 μ := MemLp.of_bound hF.aestronglyMeasurable (7 * R^2)
    (ae_of_all _ fun s => exitScore_abs_le (rootedAssignedPayoff_norm_le f hR hf a s)
      (rootedAssignedPayoff_norm_le f hR hf other s) (hg _ _ _)
      (reportedWalkMean_norm_le f hR hf a _) (reportedWalkMean_norm_le f hR hf other _))
  have hInt : Integrable F μ := memLp_one_iff_integrable.mp (hIF.mono_exponent one_le_two)
  rw [← setIntegral_indicator hG]
  apply setIntegral_mem_closed_of_prefix hLe μ
    (rootedHierarchicalGraphCoordinates (B := B) lineCap trailCap incompleteCap expansion rank)
    (monotone_rootedHierarchicalGraphCoordinates lineCap trailCap incompleteCap expansion rank)
    (iSup_rootedHierarchicalGraphCoordinates lineCap trailCap incompleteCap expansion rank)
    (G.indicator F) (hIF.indicator hG.nullMeasurableSet) isClosed_Iic _ C hC
  intro k A hA
  rw [setIntegral_indicator hG]
  obtain ⟨O,hO⟩ := rootedHierarchicalGraphCoordinates_event (B := B)
    lineCap trailCap incompleteCap expansion rank hr k hA
  let K := GridDigitPrefix b d (k+1) × GridDigitPrefix b d (n+1)
  let digits (e : K) : Set (Fin d × ℕ → Fin b) :=
    {w | (readDigitPrefix (k+1) w, readDigitPrefix (n+1) w) = e}
  let obs := rootedGraphCylinder (B := B) (b := b) lineCap trailCap incompleteCap expansion rank
    (rootedPrefixPorts rank k)
  let reports (e : K) : Set (List (RootedGraphReadout d)) := {r | (e.1,r) ∈ O}
  let E (e : K) := obs ⁻¹' reports e
  let S (e : K) : Set (RootedSignedSample b d) := (E e ∩ G) ∩ {s | s.1.1 ∈ digits e}
  have hE (e : K) : MeasurableSet[rootedGraphCoordinates (B := B)
      lineCap trailCap incompleteCap expansion rank k] (E e) := by
    -- Each port coordinate of the list is present by the rank bound.
    apply rootedGraphCylinder_measurable_rootedGraphCoordinates (B := B)
      lineCap trailCap incompleteCap expansion rank hr k
    trivial
  have hD (e : K) : MeasurableSet (digits e) :=
    (((measurable_readDigitPrefix_finite (k+1)).prodMk (measurable_readDigitPrefix_finite (n+1))))
      (measurableSet_singleton e)
  have hEg (e : K) : MeasurableSet (E e ∩ G) := by
    have hGraph := rootedGraphSigma_le (B := B) (b := b) lineCap trailCap incompleteCap expansion rank
    have hStage : rootedGraphCoordinates (B := B) (b := b) lineCap trailCap incompleteCap expansion rank k ≤
        rootedGraphSigma (B := B) lineCap trailCap incompleteCap expansion rank := by
      rw [← iSup_rootedGraphCoordinates (B := B) lineCap trailCap incompleteCap expansion rank]
      exact le_iSup (rootedGraphCoordinates (B := B) lineCap trailCap incompleteCap expansion rank) k
    exact (hGraph _ (hStage _ (hE e))).inter hG
  have hS (e : K) : MeasurableSet (S e) :=
    (hEg e).inter ((measurable_fst.comp measurable_fst) (hD e))
  have hDisj : Pairwise (fun e q => Disjoint (S e) (S q)) := by
    intro e q hne
    rw [Set.disjoint_left]
    exact fun s hs ht => hne (hs.2.symm.trans ht.2)
  have hUnion : A ∩ G = ⋃ e, S e := by
    rw [hO]
    ext s
    simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_iUnion,S,E,reports,digits,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨(readDigitPrefix (k+1) s.1.1, readDigitPrefix (n+1) s.1.1),⟨h₁,h₂⟩,rfl⟩
    · rintro ⟨e,⟨h₁,h₂⟩,h₃⟩
      have hd : readDigitPrefix (k+1) s.1.1 = e.1 := congrArg Prod.fst h₃
      refine ⟨?_,h₂⟩
      change (readDigitPrefix (k+1) s.1.1, obs s) ∈ O
      rw [hd]
      exact h₁
  rw [hUnion, integral_iUnion_fintype hS hDisj (fun _ => hInt.restrict)]
  change _ ≤ (0 : ℝ)
  apply Finset.sum_nonpos
  intro e _
  have heq (s : RootedSignedSample b d) (hs : s ∈ S e) :
      F s = let r := rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s
        let z := rootedPrefixObservation (B := B) lineCap trailCap incompleteCap expansion rank a n s
        exitScore (rootedAssignedPayoff f a s) (rootedAssignedPayoff f other s) (g e.2 z.1 z.2)
          (reportedWalkMean a f r) (reportedWalkMean other f r) := by
    have hp : readDigitPrefix (n+1) s.1.1 = e.2 := congrArg Prod.snd hs.2
    simp [F,rootedHierarchicalPrefixObservation,hp]
  rw [setIntegral_congr_fun (hS e) heq]
  change (∫ s in (E e ∩ G) ∩ {s | s.1.1 ∈ digits e}, _ ∂μ) ≤ 0
  rw [← Measure.restrict_restrict (hEg e)]
  exact rootedProjectedScore_integral_on_digits_prefix (B := B) lineCap trailCap incompleteCap expansion
    rank hr (digits e) (hD e) a other hne f k n (E e) (hE e) (g e.2) hR hf (hg e.2) hb p rate hpos

end LorentzMirror.Homogenization
