import LorentzMirror.Escape.RootLate.SeededStoppedComparison
import LorentzMirror.Escape.Retention.PlaneProbeFlights

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d B : ℕ}

namespace RootFlightTape

/-- The guards of the next consulted decision, evaluated in its
actual order. An exterior kill is tracked separately by L.move. -/
noncomputable def rejection (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (cap turns : ℕ)
    (s : RootFlightTape (gridRegion low forward B)) (b : Port d) : Prop :=
    (s.arrival.1.val,s.arrival.2) ∈ s.used ∨
    s.lastTurn = some s.arrival.1.val ∨
    (b = s.arrival.2.opposite ∧ cap ≤ s.elapsed) ∨
    (b ≠ s.arrival.2.opposite ∧
      (turns ≤ s.turns ∨ incidenceLine (s.arrival.1,b) ∈
        incomingBlockedRows low forward B L (s.rows ∪ straightRowsAhead L s.flightStart cap)))

theorem advance_none_iff_rejection_or_kill (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (cap turns : ℕ)
    (s : RootFlightTape (gridRegion low forward B)) (b : Port d) :
    s.advance low forward L cap turns b = none ↔
      rejection low forward L cap turns s b ∨ L.move (s.arrival.1,b) = none := by
  unfold RootFlightTape.advance rejection
  by_cases h0 : (s.arrival.1.val,s.arrival.2) ∈ s.used
  · simp [h0]
  by_cases h1 : s.lastTurn = some s.arrival.1.val
  · simp [h0,h1]
  by_cases h2 : b = s.arrival.2.opposite
  · by_cases hc : s.elapsed < cap
    · simp [h0,h1,h2,hc,not_le.mpr hc]
    · simp [h0,h1,h2,hc,le_of_not_gt hc]
  · by_cases ht : s.turns < turns
    · by_cases hb : incidenceLine (s.arrival.1,b) ∈
          incomingBlockedRows low forward B L (s.rows ∪ straightRowsAhead L s.flightStart cap)
      · simp [h0,h1,h2,ht,hb]
      · simp [h0,h1,h2,ht,hb,not_le.mpr ht]
    · simp [h0,h1,h2,ht,le_of_not_gt ht]

theorem run_append_decision (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (cap turns : ℕ)
    (s : RootFlightTape (gridRegion low forward B)) (w : List (Port d)) (b : Port d) :
    s.run low forward L cap turns (w++[b]) =
      (s.run low forward L cap turns w).bind (advance low forward L cap turns b) := by
  rw [run,List.foldl_append]
  rfl

/-- A positive fresh departure is either straight or transverse.
In particular a rejected reflection carries zero fresh mass. -/
theorem freshScatter_positive_straight_or_transverse {p : ℝ} (a b : Port d)
    (h : 0 < freshScatter p a b) :
    b = a.opposite ∨ b.1 ≠ a.1 := by
  by_cases he : b.1 = a.1
  · rcases port_same_axis_eq_or_opposite b a he with he' | he'
    · subst b
      have hh : freshScatter p a a = 0 := by
        simp [freshScatter,(Port.opposite_ne a).symm]
      exact False.elim (hh ▸ h).false
    · exact Or.inl he'
  · exact Or.inr he

/-- The first rejected live step of the stopped tape can only be
one of its physical guard classes. This statement uses the next
arrival of the actual fixed exterior and the current live tape,
before any new local report is read. -/
theorem firstRejectedLive_step (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (cap turns : ℕ)
    (s t : RootFlightTape (gridRegion low forward B))
    (w : List (Port d)) (b : Port d) (y : GridState (gridRegion low forward B))
    {p : ℝ} (hp : 0 < freshScatter p t.arrival.2 b)
    (ht : s.run low forward L cap turns w = some t)
    (hy : L.move (t.arrival.1,b) = some y)
    (hu : s.run low forward L cap turns (w++[b]) = none) :
    (t.arrival.1.val,t.arrival.2) ∈ t.used ∨
    t.lastTurn = some t.arrival.1.val ∨
    (b = t.arrival.2.opposite ∧ cap ≤ t.elapsed) ∨
    (b.1 ≠ t.arrival.2.1 ∧
      (turns ≤ t.turns ∨ incidenceLine (t.arrival.1,b) ∈
        incomingBlockedRows low forward B L (t.rows ∪ straightRowsAhead L t.flightStart cap))) := by
  rw [run_append_decision,ht,Option.bind_some,advance_none_iff_rejection_or_kill] at hu
  have h := hu.resolve_right (by simp [hy])
  rcases h with h | h | h | ⟨hn,h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr
      ⟨(freshScatter_positive_straight_or_transverse _ _ hp).resolve_left hn,h⟩))

end RootFlightTape

end LorentzMirror.Escape.RootLate
