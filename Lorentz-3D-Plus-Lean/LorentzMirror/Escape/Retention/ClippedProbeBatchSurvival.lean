import LorentzMirror.Escape.Retention.ClippedProbeBatchAvailability

namespace LorentzMirror.Retention.ClippedUnionExterior

open scoped Classical

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

private def flipArrival (a : FlightVelocity width) : FlightVelocity width :=
  (a.1,a.2.opposite)

theorem frozenProbeIterate_conj
    (hchart : ∀ j i, positive j i = true)
    (ω : Environment d) (x : FlightVelocity width) (M : ℕ) :
    ((frozenProbeStep report.exteriorLinks (batchPhysical (lower := lower) (positive := positive))
      ω)^[M] (some (x.1,x.2.opposite))).map flipArrival =
      (report.clippedQueryStep ω)^[M] (some x) := by
  let step := frozenProbeStep report.exteriorLinks
    (batchPhysical (width := width) (lower := lower) (positive := positive)) ω
  let f := flipArrival (width := width)
  have hflip (a : Option (FlightVelocity width)) : (a.map f).map f = a := by
    cases a
    · rfl
    · simp [f,flipArrival]
  have hstep (a : Option (FlightVelocity width)) :
      (step (a.map f)).map f = report.clippedQueryStep ω a :=
    report.frozenProbeStep_eq_clippedQueryStep hchart ω a
  have hiterate (n : ℕ) :
      (step^[n] (some (f x))).map f = (report.clippedQueryStep ω)^[n] (some x) := by
    induction n with
    | zero => simp [f,flipArrival]
    | succ n ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
        have h := hstep ((step^[n] (some (f x))).map f)
        rw [hflip,ih] at h
        exact h
  exact hiterate M

theorem frozenProbeSurvives_iff_query
    (hchart : ∀ j i, positive j i = true)
    (ω : Environment d) (x : FlightVelocity width) (M : ℕ) :
    frozenProbeSurvives report.exteriorLinks (batchPhysical (lower := lower) (positive := positive))
        ω M (x.1,x.2.opposite) ↔
      (report.clippedQueryStep ω)^[M] (some x) ≠ none := by
  unfold frozenProbeSurvives
  rw [← report.frozenProbeIterate_conj hchart ω x M]
  cases ((frozenProbeStep report.exteriorLinks
    (batchPhysical (width := width) (lower := lower) (positive := positive)) ω)^[M]
      (some (x.1,x.2.opposite))) <;> simp

theorem frozenProbeCircuit_iff_query
    (hchart : ∀ j i, positive j i = true) (ω : Environment d) (x : FlightVelocity width) :
    frozenProbeCircuit report.exteriorLinks (batchPhysical (lower := lower) (positive := positive))
        ω (x.1,x.2.opposite) ↔
      ∃ n : ℕ, 0 < n ∧ (report.clippedQueryStep ω)^[n] (some x) = some x := by
  unfold frozenProbeCircuit
  refine exists_congr fun n => and_congr_right fun _ => ?_
  rw [← report.frozenProbeIterate_conj hchart ω x n]
  let t := (frozenProbeStep report.exteriorLinks
    (batchPhysical (width := width) (lower := lower) (positive := positive)) ω)^[n]
      (some (x.1,x.2.opposite))
  change t = some (flipArrival x) ↔ t.map flipArrival = some x
  constructor
  · intro h
    rw [h]
    simp [flipArrival]
  · intro h
    have h' := congrArg (fun v => v.map (flipArrival (width := width))) h
    have hinv (v : Option (FlightVelocity width)) : (v.map flipArrival).map flipArrival = v := by
      cases v <;> simp [flipArrival]
    rw [hinv] at h'
    exact h'

end LorentzMirror.Retention.ClippedUnionExterior
