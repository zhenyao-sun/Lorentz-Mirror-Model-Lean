import LorentzMirror.Escape.Retention.ClippedFlightTape
import LorentzMirror.Escape.Retention.ClippedFlightIncidence

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- Actual visits before the prescribed decisions, in clock order.
The last observed decision can be a killing one. -/
noncomputable def wordVisits : List (Port d) → FlightVelocity width → List (FlightVelocity width)
  | [], _ => []
  | b::w, x => x :: (report.straightNext (x.1,b)).elim [] (wordVisits w)

@[simp] theorem wordVisits_singleton (x : FlightVelocity width) (b : Port d) :
    report.wordVisits [b] x = [x] := by
  unfold wordVisits
  cases report.straightNext (x.1,b) <;> rfl

theorem wordVisits_append (pfx suffix : List (Port d)) (x y : FlightVelocity width)
    (h : report.exteriorLinks.wordArrival pfx x = some y) :
    report.wordVisits (pfx++suffix) x =
      report.wordVisits pfx x ++ report.wordVisits suffix y := by
  induction pfx generalizing x with
  | nil => cases Option.some.inj h; rfl
  | cons a w ih =>
      cases hm : report.exteriorLinks.move (x.1,a) with
      | none => simp [wordArrival,hm] at h
      | some next =>
          simp only [wordArrival,hm,Option.bind_some] at h
          have hs : report.straightNext (x.1,a) = some (next.1,next.2.opposite) := by
            simp [straightNext,hm]
          simp only [List.cons_append,wordVisits,hs,Option.elim_some,ih _ h]

/-- Every visit in a live straight word, plus its last arrival,
is the actual deterministic straight trace at that clock. -/
theorem straightWord_visits (x y : FlightVelocity width) (n : ℕ) (w : List (Port d))
    (h : report.straightWord x n = some (w,y)) :
    ∃ q : Fin (n+1) → FlightVelocity width,
      (∀ t, report.flightTrace x t.val = some (q t)) ∧
      report.wordVisits w x ++ [y] = List.ofFn q := by
  induction n generalizing x w y with
  | zero =>
      have he := Option.some.inj h
      change ([],x) = (w,y) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨fun _ => x,fun t => by rw [show t.val = 0 by omega]; rfl,by simp [wordVisits]⟩
  | succ n ih =>
      simp only [straightWord] at h
      cases hs : report.straightNext x with
      | none => simp [hs] at h
      | some next =>
          cases hu : report.straightWord next n with
          | none => simp [hs,hu] at h
          | some rest =>
              rcases rest with ⟨u,z⟩
              simp only [hs,hu,Option.bind_some,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
              obtain ⟨rfl,rfl⟩ := h
              obtain ⟨q,hq,he⟩ := ih _ _ _ hu
              refine ⟨Fin.cases x q,?_ ,?_⟩
              · intro t
                refine Fin.cases ?_ (fun j => ?_) t
                · rfl
                · change report.flightTrace x (j.val+1) = some (Fin.cases x q j.succ)
                  rw [Fin.cases_succ,Nat.add_comm,report.flightTrace_add]
                  have hs' : report.flightTrace x 1 = some next := by
                    unfold flightTrace
                    simpa using hs
                  rw [hs',Option.bind_some,hq]
              · rw [List.ofFn_succ]
                simpa [wordVisits,hs] using congrArg (List.cons x) he

/-- Count exactly the queries to a previously visited site,
including visits from earlier probes. -/
noncomputable def repeatVisitCount (old : Finset (FlightVelocity width)) :
    List (FlightVelocity width) → ℕ
  | [] => 0
  | a::tail => (if ∃ u ∈ old, u.1 = a.1 then 1 else 0) +
      repeatVisitCount (insert a old) tail

theorem repeatVisitCount_append (old : Finset (FlightVelocity width))
    (xs ys : List (FlightVelocity width)) :
    repeatVisitCount old (xs++ys) = repeatVisitCount old xs +
      repeatVisitCount (xs.toFinset ∪ old) ys := by
  induction xs generalizing old with
  | nil => simp [repeatVisitCount]
  | cons a xs ih =>
      rw [List.cons_append,repeatVisitCount,ih,repeatVisitCount,List.toFinset_cons,Nat.add_assoc]
      have he : xs.toFinset ∪ insert a old = insert a xs.toFinset ∪ old := by
        ext x
        simp only [Finset.mem_union,Finset.mem_insert]
        tauto
      rw [he]

/-- The recursive chronological repeat count is the cardinality
of the actual time indices witnessing a previous occurrence. -/
theorem repeatVisitCount_ofFn (old : Finset (FlightVelocity width)) {T : ℕ}
    (q : Fin T → FlightVelocity width) :
    repeatVisitCount old (List.ofFn q) =
      (Finset.univ.filter fun t => (∃ u ∈ old, u.1 = (q t).1) ∨
        ∃ s : Fin T, s < t ∧ (q s).1 = (q t).1).card := by
  induction T generalizing old with
  | zero => simp [repeatVisitCount]
  | succ T ih =>
      rw [List.ofFn_succ,repeatVisitCount,ih]
      let test (t : Fin (T+1)) := (∃ u ∈ old, u.1 = (q t).1) ∨
        ∃ s : Fin (T+1), s < t ∧ (q s).1 = (q t).1
      have h0 : test 0 ↔ ∃ u ∈ old, u.1 = (q 0).1 := by simp [test]
      have hs (j : Fin T) : test j.succ ↔
          (∃ u ∈ insert (q 0) old, u.1 = (q j.succ).1) ∨
            ∃ k : Fin T, k < j ∧ (q k.succ).1 = (q j.succ).1 := by
        simp only [test,Finset.mem_insert]
        constructor
        · rintro (⟨u,hu,he⟩ | ⟨s,hs,he⟩)
          · exact Or.inl ⟨u,Or.inr hu,he⟩
          · revert hs he
            refine Fin.cases ?_ (fun k => ?_) s
            · intro _ he
              exact Or.inl ⟨q 0,Or.inl rfl,he⟩
            · intro hk he
              exact Or.inr ⟨k,by simpa using hk,he⟩
        · rintro (⟨u,hu,he⟩ | ⟨k,hk,he⟩)
          · rcases hu with rfl | hmem
            · exact Or.inr ⟨0,Fin.succ_pos _,he⟩
            · exact Or.inl ⟨u,hmem,he⟩
          · exact Or.inr ⟨k.succ,by simpa using hk,he⟩
      change _ = (Finset.univ.filter test).card
      conv_rhs => rw [Finset.card_filter,Fin.sum_univ_succ]
      rw [Finset.card_filter]
      change _ = (if test 0 then 1 else 0) +
        ∑ j : Fin T, (if test j.succ then 1 else 0)
      simp only [h0,hs]

end LorentzMirror.Retention.ClippedUnionExterior
