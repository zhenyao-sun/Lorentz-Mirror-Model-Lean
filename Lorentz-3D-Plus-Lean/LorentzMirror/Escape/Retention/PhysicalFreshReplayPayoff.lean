import LorentzMirror.Escape.Retention.PhysicalProbeComparison
import LorentzMirror.Escape.Retention.PlaneProbeUnconditionalSurvival

namespace LorentzMirror.Retention

open ExteriorLinks
open scoped Classical BigOperators Matrix

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- The history-based fresh kernel and the forward clipped kernel
coincide after reversing the actual outward arrival half-port to
velocity coordinates. This equality includes all physical links. -/
theorem physicalProbeFreshPayoff_eq_forwardApply
    (L : ExteriorLinks ι d) (physical : ι → Site d) (p : ℝ)
    (start : Option (ι × Port d)) (reward : ι × Port d → ℝ) (n : ℕ) (h : List (Port d)) :
    let payoff h := (physicalProbeReplay L physical start h).2.elim 0 fun a =>
      reward (a.1,a.2.opposite)
    probePayoff (physicalProbeFreshKernel L physical p start) payoff n h =
      (physicalProbeReplay L physical start h).2.elim 0 fun a =>
        (L.forwardApply p)^[n] reward (a.1,a.2.opposite) := by
  intro payoff
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
      unfold probePayoff physicalProbeFreshKernel
      cases hs : (physicalProbeReplay L physical start h).2 with
      | none => simp [hs]
      | some a =>
          simp only [hs,Option.elim_some]
          rw [Function.iterate_succ_apply']
          unfold forwardApply scatterForward scatterApply
          refine Finset.sum_congr rfl fun b _ => ?_
          change freshScatter p a.2 b * probePayoff
            (physicalProbeFreshKernel L physical p start) payoff n (b::h) =
            freshScatter p a.2.opposite.opposite b *
              L.forwardPull ((L.forwardApply p)^[n] reward) (a.1,b)
          rw [Port.opposite_opposite,ih,forwardPull_eq_move]
          have hmove : (physicalProbeReplay L physical start (b::h)).2 = L.move (a.1,b) := by
            simp [physicalProbeReplay,hs]
          rw [hmove]

namespace ClippedUnionExterior

variable {I : Type*} [Fintype I] [Nonempty I] {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}

/-- Exact reading of actual fresh survival from the uniform
available labeled planes through the physical replay kernel. -/
theorem uniformFreshReplay_survival_eq
    (report : ClippedUnionExterior (width := width) lower positive) (p : ℝ) (B n : ℕ)
    (start : I → Fin B × Fin B → UnionVelocity width) :
    let physical := unionPhysicalSite (lower := lower) (positive := positive)
    (∑ j, (1/(Fintype.card I : ℝ)) * ∑ x : Fin B × Fin B, (1/(B : ℝ)^2) *
      probePayoff (physicalProbeFreshKernel report.exteriorLinks physical p
        (some ((start j x).1,(start j x).2.opposite)))
        (fun h => if (physicalProbeReplay report.exteriorLinks physical
          (some ((start j x).1,(start j x).2.opposite)) h).2 ≠ none then 1 else 0) n []) =
    ∑ j, (1/(Fintype.card I : ℝ)) * ∑ x : Fin B × Fin B, (1/(B : ℝ)^2) *
      (report.exteriorLinks.forwardApply p)^[n] (fun _ => 1) (start j x) := by
  intro physical
  refine Finset.sum_congr rfl fun j _ => congrArg ((1/(Fintype.card I : ℝ)) * ·) ?_
  refine Finset.sum_congr rfl fun x _ => congrArg ((1/(B : ℝ)^2) * ·) ?_
  let a := (some ((start j x).1,(start j x).2.opposite) : Option (UnionVelocity width))
  have he (h : List (Port d)) :
      (if (physicalProbeReplay report.exteriorLinks physical a h).2 ≠ none then (1 : ℝ) else 0) =
        (physicalProbeReplay report.exteriorLinks physical a h).2.elim 0 (fun _ => 1) := by
    cases hm : (physicalProbeReplay report.exteriorLinks physical a h).2 <;> simp
  have hreward :
      (fun h : List (Port d) => if (physicalProbeReplay report.exteriorLinks physical
          (some ((start j x).1,(start j x).2.opposite)) h).2 ≠ none then (1 : ℝ) else 0) =
      (fun h => (physicalProbeReplay report.exteriorLinks physical a h).2.elim 0 (fun _ => 1)) := by
    funext h
    exact he h
  rw [hreward]
  have hy := physicalProbeFreshPayoff_eq_forwardApply report.exteriorLinks physical p a (fun _ => 1) n []
  simpa [physicalProbeReplay,a] using hy

end ClippedUnionExterior
end LorentzMirror.Retention
