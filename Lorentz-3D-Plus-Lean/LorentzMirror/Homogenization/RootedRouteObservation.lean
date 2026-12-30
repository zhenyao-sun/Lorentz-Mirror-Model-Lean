import LorentzMirror.Homogenization.RootedGraphReconstruction
import LorentzMirror.Homogenization.RootedScoreProjection

open MeasureTheory
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b d B : ℕ} [NeZero b] [NeZero B]

local instance routeObsReadoutSpace : MeasurableSpace (RootedGraphReadout d) := ⊤
local instance routeObsDartSpace : MeasurableSpace (PhysicalDart d) := ⊤
local instance routeObsDartSingleton : MeasurableSingletonClass (PhysicalDart d) := ⟨fun _ => trivial⟩

variable (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)

/-- The elementary dart at each step of a labelled jump is read from
the exposed graph. The known matching is used only outside the core. -/
noncomputable def reportedRouteDart (g : RootedGraphReport d) (a : PhysicalDart d) (n : ℕ) :
    PhysicalDart d :=
  (namedStep (reportedMatching g) (reportedCuts g) (reportedCore g))^[n] a

theorem reportedRouteDart_eq_actual (z : RootedSignedSample b d) (a : PhysicalDart d) (n : ℕ) :
    reportedRouteDart (rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank z) a n =
      (namedStep (sampleMatching z.1) (sampleCut z.1)
        (rootedInfiniteCore (B := B) lineCap trailCap incompleteCap expansion z))^[n] a := by
  let g := rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank z
  let K := rootedInfiniteCore (B := B) lineCap trailCap incompleteCap expansion z
  have hp : Nonempty (Port d) := a.elim (fun q => ⟨q.2⟩) (fun q => ⟨q.2⟩)
  obtain ⟨p⟩ := hp
  have hk : reportedCore g = K :=
    reportedCore_eq_rootedInfiniteCore (B := B) lineCap trailCap incompleteCap expansion rank z p
  have ht : namedTurn (reportedMatching g) K = namedTurn (sampleMatching z.1) K := by
    funext q
    cases q with
    | inr t => rfl
    | inl e =>
      by_cases h : e.1 ∈ K
      · simp [namedTurn,h]
      · have he : reportedMatching g e.1 = sampleMatching z.1 e.1 :=
          reportedMatching_eq_outside_core (B := B) lineCap trailCap incompleteCap expansion rank z h
        simp [namedTurn,h,he]
  have hc : namedCross (reportedCuts g) = namedCross (sampleCut z.1) := by
    funext q
    cases q with
    | inr t => rfl
    | inl e =>
      have he : reportedCuts g (physicalBond e) = sampleCut z.1 (physicalBond e) :=
        reportedCuts_eq_physical (B := B) lineCap trailCap incompleteCap expansion rank z e
      simp only [namedCross,he]
  change (namedStep (reportedMatching g) (reportedCuts g) (reportedCore g))^[n] a =
    (namedStep (sampleMatching z.1) (sampleCut z.1) K)^[n] a
  rw [hk,namedStep,namedStep,ht,hc]

theorem measurable_reportedRouteDart (a : PhysicalDart d) (n : ℕ) :
    Measurable (fun g : RootedGraphReport d => reportedRouteDart g a n) :=
  measurable_namedIterate measurable_reportedMatching measurable_reportedCuts
    measurableSet_reportedCore measurable_const n

/-- Labelled route traces add no further observations to the exact
named port report. Their physical lengths are given by the named
first-return readout and their elementary darts are measurable here. -/
theorem measurable_rootedRouteDart (a : PhysicalDart d) (n : ℕ) :
    Measurable[rootedGraphSigma (B := B) (b := b) lineCap trailCap incompleteCap expansion rank]
      (fun s : RootedSignedSample b d => (namedStep (sampleMatching s.1) (sampleCut s.1)
        (rootedInfiniteCore (B := B) lineCap trailCap incompleteCap expansion s))^[n] a) := by
  have h := (measurable_reportedRouteDart a n).comp
    (Measurable.of_comap_le (f := rootedGraphReport (B := B) (b := b)
      lineCap trailCap incompleteCap expansion rank) le_rfl)
  have he : ((fun g => reportedRouteDart g a n) ∘
      rootedGraphReport (B := B) (b := b) lineCap trailCap incompleteCap expansion rank) =
      (fun s => (namedStep (sampleMatching s.1) (sampleCut s.1)
        (rootedInfiniteCore (B := B) lineCap trailCap incompleteCap expansion s))^[n] a) :=
    funext fun s => reportedRouteDart_eq_actual (B := B)
      lineCap trailCap incompleteCap expansion rank s a n
  rw [← he]
  exact h

end LorentzMirror.Homogenization
