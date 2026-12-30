import LorentzMirror.Escape.Retention.ClippedPriorProbeRows
import LorentzMirror.Escape.Retention.PhysicalClippedExteriorReport

namespace LorentzMirror.Retention.ClippedUnionExterior

open scoped Classical

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- The actual matching answer at the clipped query, expressed in its
box coordinates. The physical incoming port is the opposite of the
stored forward velocity. -/
def clippedQueryDeparture (ω : Environment d) (a : FlightVelocity width) : Port d :=
  clippedPort (positive a.1.1)
    (ω (boundaryPhysicalState lower positive a).1
      (clippedPort (positive a.1.1) a.2.opposite))

private theorem clippedPort_involution (chart : Fin d → Bool) (v : Port d) :
    clippedPort chart (clippedPort chart v) = v := by
  obtain ⟨i,s⟩ := v
  cases s <;> cases h : chart i <;> simp [clippedPort,h]

theorem clippedQueryDeparture_of_straight (ω : Environment d) (a : FlightVelocity width)
    (h : ω (boundaryPhysicalState lower positive a).1 = Matching.straight d) :
    clippedQueryDeparture (lower := lower) (positive := positive) ω a = a.2 := by
  change clippedPort (positive a.1.1)
    (ω (boundaryPhysicalState lower positive a).1 (clippedPort (positive a.1.1) a.2.opposite)) = a.2
  rw [h]
  change clippedPort (positive a.1.1) (clippedPort (positive a.1.1) a.2.opposite).opposite = a.2
  rw [← clippedPort_opposite,Port.opposite_opposite,clippedPort_involution]

/-- Advance one actual matching decision through the fixed clipped
exterior. A killed probe stays killed. -/
noncomputable def clippedQueryStep (ω : Environment d) : Option (FlightVelocity width) →
    Option (FlightVelocity width) :=
  fun x => x.bind fun a => report.straightNext (a.1,clippedQueryDeparture (lower := lower) (positive := positive) ω a)

private theorem clippedQueryStep_iterate_none (ω : Environment d) (n : ℕ) :
    (report.clippedQueryStep ω)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih]; rfl

/-- The actual live arrivals through the last observed query produce
the prior-probe record; its last matching decision is allowed to kill.
Every row recorded here comes from a real query time. -/
theorem priorProbeRun_of_actual_queries (ω : Environment d)
    (marks : Finset (Σ j, ClippedGrid (width j)))
    (x : FlightVelocity width) (M : ℕ)
    (hoff : ∀ t < M, ∀ a : FlightVelocity width,
      (report.clippedQueryStep ω)^[t] (some x) = some a → a.1 ∉ marks →
      ω (boundaryPhysicalState lower positive a).1 = Matching.straight d)
    (hlive : (report.clippedQueryStep ω)^[M] (some x) ≠ none) :
    ∃ run : PriorProbeRun report marks M, ∀ t : Fin (M+1),
      (report.clippedQueryStep ω)^[t.val] (some x) = some (run.arrival t) := by
  have hall (t : Fin (M+1)) : (report.clippedQueryStep ω)^[t.val] (some x) ≠ none := by
    intro h
    have he : M = M-t.val+t.val := by omega
    apply hlive
    rw [he,Function.iterate_add_apply,h,clippedQueryStep_iterate_none]
  have hex (t : Fin (M+1)) : ∃ a, (report.clippedQueryStep ω)^[t.val] (some x) = some a := by
    cases h : (report.clippedQueryStep ω)^[t.val] (some x) with
    | none => exact (hall t h).elim
    | some a => exact ⟨a,rfl⟩
  let arr (t : Fin (M+1)) := (hex t).choose
  let dep (t : Fin M) := clippedQueryDeparture (lower := lower) (positive := positive) ω (arr t.castSucc)
  have harr (t : Fin (M+1)) : (report.clippedQueryStep ω)^[t.val] (some x) = some (arr t) :=
    (hex t).choose_spec
  refine ⟨⟨arr,dep,?_,?_⟩,harr⟩
  · intro t
    have hstep := harr t.succ
    change (report.clippedQueryStep ω)^[t.val+1] (some x) = _ at hstep
    rw [Function.iterate_succ_apply',← show t.castSucc.val = t.val from rfl,harr] at hstep
    exact hstep
  · intro t ht
    apply clippedQueryDeparture_of_straight
    exact hoff _ t.isLt _ (harr t.castSucc) ht

end LorentzMirror.Retention.ClippedUnionExterior
