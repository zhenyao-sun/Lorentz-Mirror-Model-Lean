import LorentzMirror.Homogenization.RootedPrefixSigma

open MeasureTheory Set
open scoped Classical unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]
variable (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)

/-- The pair-source gate belongs to the physical graph observation field. -/
theorem measurableSet_rootedTwoSourceGate (a other : State d) :
    MeasurableSet[rootedGraphSigma (B := B) (b := b)
      lineCap trailCap incompleteCap expansion rank]
      {s | rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank other s} :=
  (measurableSet_rootedOutgoingCutSource _ _ _ _ rank a).inter
    (measurableSet_rootedOutgoingCutSource _ _ _ _ rank other)

set_option maxHeartbeats 420000 in
/-- Localize the real variational score to any finite graph event and any
bounded test on a possibly different finite graph-and-path stage. -/
theorem rootedProjectedScore_integral_on_digits_prefix (hr : Function.Injective rank)
    (E : Set (Fin d × ℕ → Fin b)) (hE : MeasurableSet E)
    (a other : State d) (hne : a ≠ other)
    (f : State d → ℂ) (k n : ℕ) (C : Set (RootedSignedSample b d))
    (hC : MeasurableSet[rootedGraphCoordinates (B := B)
      lineCap trailCap incompleteCap expansion rank k] C)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ q, ‖f q‖ ≤ R) (hg : ∀ c path, ‖g c path‖ ≤ R)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    let G := {s : RootedSignedSample b d |
      rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank other s}
    let ν := (rootedSignedLaw b d p rate).restrict {s : RootedSignedSample b d | s.1.1 ∈ E}
    let F (s : RootedSignedSample b d) :=
      let r := rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s
      let z := rootedPrefixObservation (B := B) lineCap trailCap incompleteCap expansion rank a n s
      exitScore (rootedAssignedPayoff f a s) (rootedAssignedPayoff f other s) (g z.1 z.2)
        (reportedWalkMean a f r) (reportedWalkMean other f r)
    (∫ s in C ∩ G, F s ∂ν) ≤ 0 := by
  intro G ν F
  let ports := rootedPrefixPorts rank k
  let reads := rootedPrefixPorts rank n
  obtain ⟨A, hA⟩ := rootedGraphCoordinates_event (B := B) lineCap trailCap incompleteCap expansion
    rank hr k hC
  let scope : Set (List (RootedGraphReadout d)) := {c | c.take ports.length ∈ A}
  let test (c : List (RootedGraphReadout d)) (path : List (Option (PhysicalDart d))) :=
    g (c.drop ports.length) path
  have hscalar := rootedProjectedScore_integral_on_digits_nonpos (B := B) lineCap trailCap incompleteCap
    expansion rank hr E hE (ports ++ reads) scope a other hne f n test hR hf (fun _ _ => hg _ _) hb p rate hpos
  have hG := measurableSet_rootedTwoSourceGate (B := B) (b := b)
    lineCap trailCap incompleteCap expansion rank a other
  have hLe : rootedGraphCoordinates (B := B) (b := b) lineCap trailCap incompleteCap expansion rank k ≤
      rootedGraphSigma (B := B) lineCap trailCap incompleteCap expansion rank := by
    rw [← iSup_rootedGraphCoordinates (B := B) lineCap trailCap incompleteCap expansion rank]
    exact le_iSup (rootedGraphCoordinates (B := B) lineCap trailCap incompleteCap expansion rank) k
  have hAmb := rootedGraphSigma_le (B := B) (b := b) lineCap trailCap incompleteCap expansion rank
  rw [← integral_indicator (hAmb _ ((hLe _ hC).inter hG))]
  convert hscalar using 2
  funext s
  have hc : ((ports ++ reads).map (rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s)).take
      ports.length ∈ A ↔ s ∈ C := by
    rw [hA]
    simp [rootedGraphCylinder, rootedGraphReport, ports]
  have hd : ((ports ++ reads).map (rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s)).drop
      ports.length = reads.map (rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s) := by
    simp
  have ht : s ∈ C ∩ G ↔
      (ports ++ reads).map (rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s) ∈
        scope ∧ rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank other s := by
    change (s ∈ C ∧ _) ↔ (_ ∈ A ∧ _)
    rw [hc]
    rfl
  rw [Set.indicator_apply,rootedProjectedScore]
  rw [if_congr ht]
  · change F s = exitScore _ _ (g (((ports ++ reads).map (rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s)).drop ports.length) _) _ _
    rw [hd]
    rfl
  · rfl

set_option maxHeartbeats 420000 in
/-- Localize the real variational score to any finite graph event and any
bounded test on a possibly different finite graph-and-path stage. -/
theorem rootedProjectedScore_integral_on_prefix (hr : Function.Injective rank)
    (a other : State d) (hne : a ≠ other)
    (f : State d → ℂ) (k n : ℕ) (C : Set (RootedSignedSample b d))
    (hC : MeasurableSet[rootedGraphCoordinates (B := B)
      lineCap trailCap incompleteCap expansion rank k] C)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ q, ‖f q‖ ≤ R) (hg : ∀ c path, ‖g c path‖ ≤ R)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    let G := {s : RootedSignedSample b d |
      rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank other s}
    let F (s : RootedSignedSample b d) :=
      let r := rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s
      let z := rootedPrefixObservation (B := B) lineCap trailCap incompleteCap expansion rank a n s
      exitScore (rootedAssignedPayoff f a s) (rootedAssignedPayoff f other s) (g z.1 z.2)
        (reportedWalkMean a f r) (reportedWalkMean other f r)
    (∫ s in C ∩ G, F s ∂rootedSignedLaw b d p rate) ≤ 0 := by
  simpa using rootedProjectedScore_integral_on_digits_prefix (B := B) lineCap trailCap
    incompleteCap expansion rank hr Set.univ MeasurableSet.univ a other hne f k n C hC g
    hR hf hg hb p rate hpos

end LorentzMirror.Homogenization
