import LorentzMirror.Escape.Retention.ProbeQueryPlan
import LorentzMirror.Escape.Retention.ClippedProbeForwardBatch

namespace LorentzMirror.Retention.ClippedUnionExterior

open LorentzMirror.Escape.Coefficient
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

@[ext] structure RoundRecord (width : I → Fin d → ℕ) where
  seen : Finset (FlightVelocity width)
  marked : Finset (Σ j, ClippedGrid (width j))

structure RoundResult (width : I → Fin d → ℕ) where
  current : Option (FlightVelocity width)
  record : RoundRecord width

noncomputable def roundMarked (η : MarkedEnvironment d) (arrivals : Finset (FlightVelocity width)) :
    Finset (Σ j, ClippedGrid (width j)) :=
  (arrivals.image Prod.fst).filter fun a =>
    (η (batchPhysical (lower := lower) (positive := positive) a)).1

private noncomputable def observeResult (r : RoundResult width) (a : FlightVelocity width)
    (answer : MarkedSite d) : RoundResult width :=
  ⟨report.clippedQueryStep (fun _ => answer.2) (some a),
    ⟨insert a r.record.seen,if answer.1 then insert a.1 r.record.marked else r.record.marked⟩⟩

/-- Read precisely the remaining live decisions of a frozen round,
returning the actual accumulated marks and incoming states. -/
noncomputable def roundPlan : ℕ → RoundResult width → ProbeQueryPlan d (RoundResult width)
  | 0,r => .done r
  | n+1,r =>
      match r.current with
      | none => .done r
      | some a => .read (batchPhysical (lower := lower) (positive := positive) a.1)
          fun answer => roundPlan n (report.observeResult r a answer)

noncomputable def RoundResult.physicalMarks (r : RoundResult width) : Finset (Site d) :=
  r.record.marked.image (batchPhysical (lower := lower) (positive := positive))

theorem roundPlan_safe (n : ℕ) (r : RoundResult width) :
    ProbeQueryPlan.Safe (RoundResult.physicalMarks (lower := lower) (positive := positive))
      (r.physicalMarks (lower := lower) (positive := positive)) n (report.roundPlan n r) := by
  induction n generalizing r with
  | zero => exact .done Finset.Subset.rfl
  | succ n ih =>
      cases hc : r.current with
      | none =>
          rw [roundPlan,hc]
          exact .done Finset.Subset.rfl
      | some a =>
          rw [roundPlan,hc]
          apply ProbeQueryPlan.Safe.read
          intro answer
          convert ih (report.observeResult r a answer) using 1
          unfold ProbeQueryPlan.recordMark RoundResult.physicalMarks observeResult
          split <;> simp_all [Finset.image_insert]

noncomputable def observedArrivals (ω : Environment d) (n : ℕ)
    (x : Option (FlightVelocity width)) : Finset (FlightVelocity width) :=
  (Finset.range n).biUnion fun t => ((report.clippedQueryStep ω)^[t] x).elim ∅ fun r => {r}

theorem mem_observedArrivals (ω : Environment d) (n : ℕ)
    (x : Option (FlightVelocity width)) (a : FlightVelocity width) :
    a ∈ report.observedArrivals ω n x ↔
      ∃ t < n, (report.clippedQueryStep ω)^[t] x = some a := by
  unfold observedArrivals
  simp only [Finset.mem_biUnion,Finset.mem_range]
  refine exists_congr fun t => and_congr_right fun _ => ?_
  cases (report.clippedQueryStep ω)^[t] x <;> simp [eq_comm]

private theorem observed_succ (ω : Environment d) (n : ℕ)
    (x : Option (FlightVelocity width)) :
    report.observedArrivals ω (n+1) x =
      (x.elim ∅ fun a => {a}) ∪ report.observedArrivals ω n (report.clippedQueryStep ω x) := by
  ext a
  simp only [Finset.mem_union,report.mem_observedArrivals]
  have hx : a ∈ x.elim (∅ : Finset (FlightVelocity width)) (fun b => {b}) ↔ x = some a := by cases x <;> simp [eq_comm]
  rw [hx]
  constructor
  · rintro ⟨t,ht,he⟩
    cases t with
    | zero => exact Or.inl he
    | succ t =>
        exact Or.inr ⟨t,by omega,by simpa only [Function.iterate_succ_apply] using he⟩
  · rintro (h | ⟨t,ht,he⟩)
    · exact ⟨0,by omega,h⟩
    · exact ⟨t+1,by omega,by simpa only [Function.iterate_succ_apply] using he⟩

private theorem observed_none (ω : Environment d) (n : ℕ) :
    report.observedArrivals ω n none = ∅ := by
  induction n with
  | zero => simp [observedArrivals]
  | succ n ih => simpa [observed_succ,Option.elim,clippedQueryStep] using ih

theorem roundMarked_union (η : MarkedEnvironment d) (a b : Finset (FlightVelocity width)) :
    roundMarked (lower := lower) (positive := positive) η (a ∪ b) =
      roundMarked (lower := lower) (positive := positive) η a ∪
        roundMarked (lower := lower) (positive := positive) η b := by
  simp [roundMarked,Finset.image_union,Finset.filter_union]

theorem roundPlan_eval (η : MarkedEnvironment d) (n : ℕ) (r : RoundResult width) :
    let result := (report.roundPlan n r).eval η
    let step := report.clippedQueryStep (fun z => (η z).2)
    let seen := report.observedArrivals (fun z => (η z).2) n r.current
    result.current = step^[n] r.current ∧ result.record.seen = r.record.seen ∪ seen ∧
      result.record.marked = r.record.marked ∪ roundMarked (lower := lower) (positive := positive) η seen := by
  induction n generalizing r with
  | zero =>
      simp [roundPlan,ProbeQueryPlan.eval,observedArrivals,roundMarked]
  | succ n ih =>
      cases hc : r.current with
      | none =>
          have hn (m : ℕ) : (report.clippedQueryStep (fun z => (η z).2))^[m] none = none := by
            induction m with
            | zero => rfl
            | succ m ih' => rw [Function.iterate_succ_apply',ih']; rfl
          simp [roundPlan,ProbeQueryPlan.eval,hc,hn,report.observed_none,roundMarked]
      | some a =>
          rw [roundPlan,hc]
          simp only [ProbeQueryPlan.eval,Function.iterate_succ_apply,observed_succ]
          let x := batchPhysical (lower := lower) (positive := positive) a.1
          have he := ih (report.observeResult r a (η x))
          have hnext : (report.observeResult r a (η x)).current =
              report.clippedQueryStep (fun z => (η z).2) (some a) := rfl
          dsimp only at he ⊢
          rw [hnext] at he
          refine ⟨he.1,?_,?_⟩
          · rw [he.2.1]
            simp only [observeResult,Option.elim,Finset.singleton_union,Finset.union_insert,Finset.insert_union]
          · rw [he.2.2,roundMarked_union]
            unfold observeResult roundMarked
            simp only [Option.elim,Finset.image_singleton,Finset.filter_singleton]
            change (if (η x).1 then insert a.1 r.record.marked else r.record.marked) ∪ _ =
              r.record.marked ∪ ((if (η x).1 then {a.1} else ∅) ∪ _)
            split <;> simp [Finset.insert_union,Finset.union_insert,Finset.singleton_union]

theorem batchArrivals_insert (η : MarkedEnvironment d) (n : ℕ)
    (s : Finset (FlightVelocity width)) (x : FlightVelocity width) :
    report.batchArrivals η (insert x s) n =
      report.batchArrivals η s n ∪ report.observedArrivals (fun z => (η z).2) n (some x) := by
  unfold batchArrivals observedArrivals
  rw [Finset.biUnion_insert]
  exact Finset.union_comm _ _

end LorentzMirror.Retention.ClippedUnionExterior
