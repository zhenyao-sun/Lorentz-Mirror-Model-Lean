import LorentzMirror.Homogenization.TerminalMassPalmTransfer
import LorentzMirror.Homogenization.RareRoot.RootedDecoratedLimit

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators InnerProductSpace NNReal Topology unitInterval

namespace LorentzMirror.Homogenization
open Moments Retention
noncomputable section
variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The original named source observable of (24) is the conditional
walk mean of the full signed graph used in the physical terminal sum. -/
theorem rootedObservedWalkValue_source_eq_reportedWalkMean
    (L M K h : ℝ) (rank : State d → ℕ) (f : State d → ℂ)
    (a t : State d) (ht : t = a ∨ t = reverseState a) (z : RootedSignedSample b d) :
    rootedObservedWalkValue (B := B) L M K h rank a f (.inr t) z =
      reportedWalkMean t f (rootedGraphReport (B := B) L M K h rank z) := by
  simp only [rootedObservedWalkValue,if_pos ht]
  unfold reportedWalkMean
  rw [reportedWalkChart_eq_rootedInfiniteChart (B := B) L M K h rank z t.2,
    reportedSourceHead_eq_rootedSourceHead (B := B) L M K h rank z t]
  rfl

end
end LorentzMirror.Homogenization
