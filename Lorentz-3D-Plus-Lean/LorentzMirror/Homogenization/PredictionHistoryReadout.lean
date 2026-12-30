import LorentzMirror.Homogenization.RootedHierarchySigma

open MeasureTheory Set
open scoped Classical

namespace LorentzMirror.Homogenization

open Moments Retention
noncomputable section
variable {d b B : ℕ} [NeZero b] [NeZero B]

local instance predictionHistoryDartMeasurableSpace : MeasurableSpace (PhysicalDart d) := ⊤
local instance predictionHistoryDartMeasurableSingleton : MeasurableSingletonClass (PhysicalDart d) := ⟨fun _ => trivial⟩
local instance predictionHistoryOptionalDartMeasurableSpace : MeasurableSpace (Option (PhysicalDart d)) := ⊤
local instance predictionHistoryOptionalDartMeasurableSingleton : MeasurableSingletonClass (Option (PhysicalDart d)) := ⟨fun _ => trivial⟩
local instance predictionHistoryReturnMeasurableSpace : MeasurableSpace (Option (ℕ × PhysicalDart d)) := ⊤
local instance predictionHistoryReturnMeasurableSingleton : MeasurableSingletonClass (Option (ℕ × PhysicalDart d)) := ⟨fun _ => trivial⟩
local instance predictionHistoryGraphReadoutMeasurableSpace : MeasurableSpace (RootedGraphReadout d) := ⊤
local instance predictionHistoryGraphReadoutMeasurableSingleton : MeasurableSingletonClass (RootedGraphReadout d) := ⟨fun _ => trivial⟩

variable (L M K slope : ℝ) (rank : State d → ℕ)

/-- The graph report recovers every microscopic step inside a jump,
up to the next retained port or the terminal. -/
theorem predictionNamedStep_eq_report (z : RootedSignedSample b d) (p : Port d) :
    let g := rootedGraphReport (B := B) L M K slope rank z
    namedStep (reportedMatching g) (reportedCuts g) (reportedCore g) =
      namedStep (sampleMatching z.1) (sampleCut z.1) (rootedInfiniteCore (B := B) L M K slope z) := by
  intro g
  have hK : reportedCore g = rootedInfiniteCore (B := B) L M K slope z :=
    reportedCore_eq_rootedInfiniteCore L M K slope rank z p
  unfold namedStep
  rw [hK]
  have ht : namedTurn (reportedMatching g) (rootedInfiniteCore (B := B) L M K slope z) =
      namedTurn (sampleMatching z.1) (rootedInfiniteCore (B := B) L M K slope z) := by
    funext e
    cases e with
    | inr q => rfl
    | inl q =>
      by_cases h : q.1 ∈ rootedInfiniteCore (B := B) L M K slope z
      · simp [namedTurn,h]
      · simp only [namedTurn, h, if_false]
        rw [show reportedMatching g q.1 = sampleMatching z.1 q.1 from
          reportedMatching_eq_outside_core L M K slope rank z h]
  have hc : namedCross (reportedCuts g) = namedCross (sampleCut z.1) := by
    funext e
    cases e with
    | inr q => rfl
    | inl q => simp only [namedCross, show reportedCuts g (physicalBond q) =
        sampleCut z.1 (physicalBond q) from reportedCuts_eq_physical L M K slope rank z q]
  rw [ht,hc]

/-- A microscopic coordinate inside the observed segment, using only
the complete graph and that segment's departure label. -/
def reportedHistorySegmentAt (j k : ℕ) (a : State d) (z : RootedSignedSample b d) :
    Option (PhysicalDart d) :=
  let g := rootedGraphReport (B := B) L M K slope rank z
  (rootedAssignedTrace (B := B) L M K slope z a j).map
    ((namedStep (reportedMatching g) (reportedCuts g) (reportedCore g))^[k])

theorem reportedHistorySegmentAt_eq_actual (j k : ℕ) (a : State d) (z : RootedSignedSample b d) :
    reportedHistorySegmentAt (B := B) L M K slope rank j k a z =
      (rootedAssignedTrace (B := B) L M K slope z a j).map
        ((namedStep (sampleMatching z.1) (sampleCut z.1)
          (rootedInfiniteCore (B := B) L M K slope z))^[k]) := by
  unfold reportedHistorySegmentAt
  have h := predictionNamedStep_eq_report (B := B) L M K slope rank z a.2
  dsimp only at h ⊢
  rw [h]

/-- The variance field measures every microscopic coordinate of every
observed segment, including coordinates within a graph jump. -/
theorem measurable_reportedHistorySegmentAt (j k : ℕ) (a : State d) :
    Measurable[rootedHierarchicalGraphSigma (B := B) (b := b) L M K slope rank ⊔
      rootedPathSigma (B := B) L M K slope a]
      (reportedHistorySegmentAt (B := B) (b := b) L M K slope rank j k a) := by
  let P := rootedHierarchicalGraphSigma (B := B) (b := b) L M K slope rank ⊔
    rootedPathSigma (B := B) L M K slope a
  let g := rootedGraphReport (B := B) (b := b) L M K slope rank
  let T (z : RootedSignedSample b d) := rootedAssignedTrace (B := B) L M K slope z a j
  have hg' : Measurable[rootedGraphSigma (B := B) (b := b) L M K slope rank] g :=
    Measurable.of_comap_le le_rfl
  have hg : Measurable[P] g := hg'.mono (show rootedGraphSigma (B := B) (b := b) L M K slope rank ≤ P
    from le_sup_right.trans le_sup_left) le_rfl
  have hT' : Measurable[rootedPathSigma (B := B) (b := b) L M K slope a] T :=
    (measurable_pi_apply j).comp (Measurable.of_comap_le le_rfl)
  have hT : Measurable[P] T := hT'.mono le_sup_right le_rfl
  let f (q : RootedGraphReport d × Option (PhysicalDart d)) :=
    q.2.map ((namedStep (reportedMatching q.1) (reportedCuts q.1) (reportedCore q.1))^[k])
  have hf : Measurable f := by
    apply measurable_from_prod_countable_left
    rintro (_ | e)
    · exact measurable_const
    · exact (measurable_of_countable some).comp
        (measurable_namedIterate measurable_reportedMatching measurable_reportedCuts
          measurableSet_reportedCore measurable_const k)
  exact hf.comp (hg.prodMk hT)

/-- Length and final dart of each past source segment, in the same
variance field as the microscopic segment coordinates. -/
def reportedHistorySegmentReturn (j : ℕ) (a : State d) (z : RootedSignedSample b d) :
    Option (ℕ × PhysicalDart d) :=
  let g := rootedGraphReport (B := B) L M K slope rank z
  (rootedAssignedTrace (B := B) L M K slope z a j).bind
    (namedReturn (reportedMatching g) (reportedCuts g) (reportedCore g))

theorem reportedHistorySegmentReturn_eq_actual (j : ℕ) (a : State d) (z : RootedSignedSample b d) :
    reportedHistorySegmentReturn (B := B) L M K slope rank j a z =
      (rootedAssignedTrace (B := B) L M K slope z a j).bind
        (namedReturn (sampleMatching z.1) (sampleCut z.1)
          (rootedInfiniteCore (B := B) L M K slope z)) := by
  unfold reportedHistorySegmentReturn
  dsimp only
  congr 1
  funext e
  exact namedReturn_eq_report (B := B) L M K slope rank z a.2 e

theorem measurable_reportedHistorySegmentReturn (j : ℕ) (a : State d) :
    Measurable[rootedHierarchicalGraphSigma (B := B) (b := b) L M K slope rank ⊔
      rootedPathSigma (B := B) L M K slope a]
      (reportedHistorySegmentReturn (B := B) (b := b) L M K slope rank j a) := by
  let P := rootedHierarchicalGraphSigma (B := B) (b := b) L M K slope rank ⊔
    rootedPathSigma (B := B) L M K slope a
  let g := rootedGraphReport (B := B) (b := b) L M K slope rank
  let T (z : RootedSignedSample b d) := rootedAssignedTrace (B := B) L M K slope z a j
  have hg' : Measurable[rootedGraphSigma (B := B) (b := b) L M K slope rank] g :=
    Measurable.of_comap_le le_rfl
  have hg : Measurable[P] g := hg'.mono (show rootedGraphSigma (B := B) (b := b) L M K slope rank ≤ P
    from le_sup_right.trans le_sup_left) le_rfl
  have hT' : Measurable[rootedPathSigma (B := B) (b := b) L M K slope a] T :=
    (measurable_pi_apply j).comp (Measurable.of_comap_le le_rfl)
  have hT : Measurable[P] T := hT'.mono le_sup_right le_rfl
  let f (q : RootedGraphReport d × Option (PhysicalDart d)) :=
    q.2.bind (namedReturn (reportedMatching q.1) (reportedCuts q.1) (reportedCore q.1))
  have hf : Measurable f := by
    apply measurable_from_prod_countable_left
    rintro (_ | e)
    · exact measurable_const
    · exact measurable_namedReturn measurable_reportedMatching measurable_reportedCuts
        measurableSet_reportedCore measurable_const
  exact hf.comp (hg.prodMk hT)

end
end LorentzMirror.Homogenization
