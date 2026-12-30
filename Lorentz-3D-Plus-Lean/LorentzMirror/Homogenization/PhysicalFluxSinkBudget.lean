import LorentzMirror.Homogenization.PhysicalFluxMomentBudget
import LorentzMirror.Homogenization.PositiveObservedTerminalCharge

open MeasureTheory Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The event of a specified departure hitting any sink. The head may
lie in any physical cell and is selected by the original chart. -/
def positiveObservedDepartureSink (L M K h : ℝ) (a : WalkCellPort d B)
    (z : RootedSignedSample b d) : Prop :=
  ∃ (r : Site d) (t : WalkCellPort d B),
    positiveObservedSinkJoin (B := B) L M K h (walkCellState 0 a) (walkCellState r t) z

theorem measurableSet_positiveObservedDepartureSink (L M K h : ℝ) (a : WalkCellPort d B) :
    MeasurableSet {z : RootedSignedSample b d | positiveObservedDepartureSink L M K h a z} := by
  rw [show {z : RootedSignedSample b d | positiveObservedDepartureSink L M K h a z} =
    ⋃ (r : Site d) (t : WalkCellPort d B),
      {z : RootedSignedSample b d |
        positiveObservedSinkJoin (B := B) L M K h (walkCellState 0 a) (walkCellState r t) z}
    by ext z; simp [positiveObservedDepartureSink]]
  exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun t =>
    measurableSet_positiveObservedSinkJoin L M K h _ _

/-- The physical sink charge under departure allocation costs the
true Bernoulli intensity. The random destination need not be
independent of the cut field or of the displacement. -/
theorem positiveObservedDepartureSink_mass_le (L M K h p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (port : Port d) (a : WalkCellPort d B) :
    (positiveObservedLaw b d p rate rank)
      {z | positiveObservedDepartureSink L M K h a z} ≤
      (Fintype.card (WalkCellPort d B) : ℝ≥0∞) * ENNReal.ofReal (rate : ℝ) := by
  let μ := positiveObservedLaw b d p rate rank
  let S := {z : RootedSignedSample b d | positiveObservedDepartureSink L M K h a z}
  have hm : MeasurableSet S := measurableSet_positiveObservedDepartureSink L M K h a
  have hI : (∫⁻ z, S.indicator (fun _ => (1 : ℝ≥0∞)) z ∂μ) = μ S := by
    rw [lintegral_indicator hm,lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,
      univ_inter]
  rw [← hI]
  refine (lintegral_mono fun z => ?_).trans
    (positiveObservedSinkCount_lintegral_le (B := B) L M K h p rate hpos rank hr hb port)
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem hz]
    obtain ⟨r,t,hj⟩ := hz
    have hone : (1 : ℝ≥0∞) ≤ positiveObservedSinkCount (B := B) L M K h 0 r z := by
      let g (v : WalkCellPort d B) (w : WalkCellPort d B) : ℝ≥0∞ :=
        if positiveObservedSinkJoin (B := B) L M K h (walkCellState 0 v) (walkCellState r w) z
        then 1 else 0
      change 1 ≤ ∑ v, ∑ w, g v w
      have hg : g a t = 1 := if_pos hj
      rw [← hg]
      exact (Finset.single_le_sum (f := g a) (fun _ _ => zero_le) (Finset.mem_univ t)).trans
        (Finset.single_le_sum (f := fun v => ∑ w, g v w) (fun _ _ => zero_le) (Finset.mem_univ a))
    exact hone.trans (ENNReal.le_tsum (f := fun q : Site d => positiveObservedSinkCount (B := B) L M K h 0 q z) r)
  · rw [Set.indicator_of_notMem hz]
    exact zero_le


/-- A selected physical sink head contributes at most the quarter
power of the departure-slot fourth moment times the physical sink
intensity to the three-quarters power. -/
theorem positiveObservedDepartureSink_displacement_le (L M K h p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (port : Port d) (a : WalkCellPort d B) (D : RootedSignedSample b d → ℝ≥0∞)
    (hD : AEMeasurable D (positiveObservedLaw b d p rate rank)) :
    let μ := positiveObservedLaw b d p rate rank
    let S := {z | positiveObservedDepartureSink L M K h a z}
    (∫⁻ z in S, D z ∂μ) ≤
      (∫⁻ z, D z ^ (4 : ℕ) ∂μ) ^ (1/4 : ℝ) *
        ((Fintype.card (WalkCellPort d B) : ℝ≥0∞) * ENNReal.ofReal (rate : ℝ)) ^ (3/4 : ℝ) := by
  intro μ S
  refine (flux_restricted_displacement_lintegral_le μ S
    (measurableSet_positiveObservedDepartureSink L M K h a) D hD).trans ?_
  gcongr
  exact positiveObservedDepartureSink_mass_le L M K h p rate hpos rank hr hb port a

end LorentzMirror.Homogenization
