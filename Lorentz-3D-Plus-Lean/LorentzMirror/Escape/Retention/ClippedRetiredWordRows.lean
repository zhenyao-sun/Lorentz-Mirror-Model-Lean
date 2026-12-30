import LorentzMirror.Escape.Retention.ClippedPaidBlockedBound
import LorentzMirror.Escape.Retention.ClippedTurnSiteGuard

namespace LorentzMirror.Retention.ClippedUnionExterior

open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

noncomputable def pendingCanonicalRows (pending : Option (FlightVelocity width)) :
    Finset (ClippedProbeRow (d := d) width) :=
  pending.elim ∅ fun dep => markedCanonicalRows {dep.1}

private theorem pendingCanonicalRows_card_le (pending : Option (FlightVelocity width)) :
    (pendingCanonicalRows pending).card ≤ d := by
  cases pending with
  | none => simp [pendingCanonicalRows]
  | some a => simpa [pendingCanonicalRows] using markedCanonicalRows_card_le {a.1}

/-- Recompute the earlier stock from the real chronological
departures. Each completed live turn retires the flight that
ended there and the full rows of the turn that began it. The
list at the next flight includes its hypothetical rows and the
rows through the pending turn, for testing its next transverse
departure. -/
noncomputable def wordRetiredRows (C : ℕ) : ℕ → FlightVelocity width → List (Port d) →
    Option (FlightVelocity width) → Finset (ClippedProbeRow (d := d) width)
  | 0, x, _, pending => report.flightRowStock C x ∪ pendingCanonicalRows pending
  | F+1, x, w, pending =>
      let current := report.flightRowStock C x ∪ pendingCanonicalRows pending
      (report.parseFirstFlight x w).elim current fun r =>
        (report.exteriorLinks.move (r.arrival.1,r.departure)).elim current fun next =>
          current ∪
            wordRetiredRows C F (next.1,next.2.opposite) r.suffix (some (r.arrival.1,r.departure))

/-- Actual retired stock grows by at most two physical flight rows
and the rows through one turn at each completed flight. -/
theorem wordRetiredRows_card_le (C : ℕ) (hC : ∀ j i, C ≤ width j i)
    (F : ℕ) (x : FlightVelocity width) (w : List (Port d)) (pending : Option (FlightVelocity width)) :
    (report.wordRetiredRows C F x w pending).card ≤ (F+1)*(d+2) := by
  have currentBound (a : FlightVelocity width) (turn : Option (FlightVelocity width)) :
      (report.flightRowStock C a ∪ pendingCanonicalRows turn).card ≤ d+2 := by
    refine (Finset.card_union_le _ _).trans ?_
    exact (Nat.add_le_add (report.flightRowStock_card_le C hC a)
      (pendingCanonicalRows_card_le turn)).trans_eq (Nat.add_comm ..)
  induction F generalizing x w pending with
  | zero => simpa [wordRetiredRows] using currentBound x pending
  | succ F ih =>
      unfold wordRetiredRows
      have hsmall : d+2 ≤ (F+1+1)*(d+2) := by nlinarith
      cases hr : report.parseFirstFlight x w with
      | none => exact (currentBound x pending).trans hsmall
      | some r =>
          cases hm : report.exteriorLinks.move (r.arrival.1,r.departure) with
          | none => simpa only [Option.elim_some,hm,Option.elim_none] using
              (currentBound x pending).trans hsmall
          | some next =>
              simp only [Option.elim_some,hm]
              refine (Finset.card_union_le _ _).trans ?_
              exact (Nat.add_le_add (currentBound x pending) (ih (next.1,next.2.opposite) r.suffix
                (some (r.arrival.1,r.departure)))).trans_eq (by ring)


/-- The current start and its pending turn contribute only one
last row-stock term when the completed prefix has been consumed. -/
theorem wordRetiredRows_empty (C F : ℕ) (x : FlightVelocity width) (pending : Option (FlightVelocity width)) :
    report.wordRetiredRows C F x [] pending =
      report.flightRowStock C x ∪ pendingCanonicalRows pending := by
  cases F <;> simp [wordRetiredRows,parseFirstFlight]

/-- Unfold the physical retired list at the actual first completed
flight, keeping both the current hypothetical rows and the pending
turn rows as the exact part retired at that departure. -/
theorem wordRetiredRows_first_flight (C F : ℕ)
    (x : FlightVelocity width) (w : List (Port d)) (pending : Option (FlightVelocity width))
    (r : FirstFlightReport width) (next : FlightVelocity width)
    (hr : report.parseFirstFlight x w = some r)
    (hm : report.exteriorLinks.move (r.arrival.1,r.departure) = some next) :
    report.wordRetiredRows C (F+1) x w pending =
      report.flightRowStock C x ∪ pendingCanonicalRows pending ∪
        report.wordRetiredRows C F (next.1,next.2.opposite) r.suffix (some (r.arrival.1,r.departure)) := by
  simp [wordRetiredRows,hr,hm]

/-- Every family of actual physical blocked prefixes encoded with
the recomputed retired rows pays the finite flight budget. -/
theorem physicalBlockedWords_budget_le {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (C cap F : ℕ) (hC : ∀ j i, C ≤ width j i) (hcap : ∀ j i, cap ≤ width j i)
    (hrev : ∀ a b, report.link a = some b → report.link b = some a)
    (x : FlightVelocity width) (old : Finset (ClippedProbeRow (d := d) width))
    (words : ℕ → Finset (List (Port d)))
    (hwords : ∀ n ∈ Finset.range F, ∀ w ∈ words n, Nonempty
      (report.PhysicalBlockedWord C cap n x (fun h => old ∪ report.wordRetiredRows C F x h none) w)) :
    (∑ n ∈ Finset.range F, ∑ w ∈ words n,
      report.exteriorLinks.wordPayoff p (fun _ => 1) w x) ≤
      (F : ℝ)*(6*((old.card+(F+1)*(d+2) : ℕ) : ℝ)*freshTransverseProb d p) :=
  report.physicalBlockedWords_total_le hd hp C cap F (old.card+(F+1)*(d+2)) hC hcap hrev x
    (fun h => old ∪ report.wordRetiredRows C F x h none)
    (fun h => (Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (report.wordRetiredRows_card_le C hC F x h none) _))
    words hwords

end LorentzMirror.Retention.ClippedUnionExterior
