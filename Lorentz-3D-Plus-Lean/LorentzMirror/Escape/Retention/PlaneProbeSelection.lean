import LorentzMirror.Escape.Retention.PlaneProbeClock

namespace LorentzMirror.Retention

open scoped Classical BigOperators

/-- The initial incoming flight is omitted. Each slot indexes a
transverse departure, along with the ensuing positive flight length.
The extra decision at the end is needed to observe the next turn. -/
structure ProbeTurnPrefix (d N : ℕ) where
  firstStraight : ℕ
  departure : Fin N → Port d
  extraStraight : Fin N → ℕ

namespace ProbeTurnPrefix

variable {d N k : ℕ}

def timeThroughFollowingTurn (history : ProbeTurnPrefix d N) : ℕ :=
  history.firstStraight + (∑ i, (history.extraStraight i+1)) + 1

def hasAllAxes (history : ProbeTurnPrefix d N) (desired : Fin (k+1) ↪ Fin d) : Prop :=
  ∀ i, ∃ j, (history.departure j).1 = desired i

def selectedBy (history : ProbeTurnPrefix d N) (desired : Fin (k+1) ↪ Fin d)
    (R : ℕ) : Prop :=
  history.timeThroughFollowingTurn ≤ R ∧ history.hasAllAxes desired

/-- First occurrence of each desired axis after the first turn.
It depends only on directions and returns distinct flights. -/
noncomputable def selectedFlight (history : ProbeTurnPrefix d N)
    (desired : Fin (k+1) ↪ Fin d) (h : history.hasAllAxes desired) : Fin (k+1) ↪ Fin N := by
  let candidates (i : Fin (k+1)) :=
    Finset.univ.filter fun j => (history.departure j).1 = desired i
  have hn (i : Fin (k+1)) : (candidates i).Nonempty := by
    obtain ⟨j,hj⟩ := h i
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let choose (i : Fin (k+1)) := (candidates i).min' (hn i)
  have hc (i : Fin (k+1)) : (history.departure (choose i)).1 = desired i :=
    (Finset.mem_filter.mp (Finset.min'_mem _ (hn i))).2
  exact ⟨choose,fun i j he => desired.injective ((hc i).symm.trans ((congrArg (fun z => (history.departure z).1) he).trans (hc j)))⟩

theorem selectedFlight_axis (history : ProbeTurnPrefix d N)
    (desired : Fin (k+1) ↪ Fin d) (h : history.hasAllAxes desired) (i : Fin (k+1)) :
    (history.departure (history.selectedFlight desired h i)).1 = desired i := by
  let S := Finset.univ.filter (fun j : Fin N => (history.departure j).1 = desired i)
  have hS : S.Nonempty := by
    obtain ⟨j,hj⟩ := h i
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  change (history.departure (S.min' hS)).1 = desired i
  exact (Finset.mem_filter.mp (Finset.min'_mem S hS)).2

theorem selectedFlight_first (history : ProbeTurnPrefix d N)
    (desired : Fin (k+1) ↪ Fin d) (h : history.hasAllAxes desired)
    (i : Fin (k+1)) (j : Fin N) (hj : (history.departure j).1 = desired i) :
    history.selectedFlight desired h i ≤ j := by
  let S := Finset.univ.filter (fun j : Fin N => (history.departure j).1 = desired i)
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
  change S.min' ⟨j,hjS⟩ ≤ j
  exact Finset.min'_le S j hjS

/-- A passing clock test is determined by the first `R` decisions:
the final turn certifies the last complete flight length. -/
theorem selectedBy_prefix_finished (history : ProbeTurnPrefix d N)
    (desired : Fin (k+1) ↪ Fin d) (R : ℕ)
    (h : history.selectedBy desired R) :
    history.firstStraight + (∑ i, (history.extraStraight i+1)) < R := by
  have ht := h.1
  unfold timeThroughFollowingTurn at ht
  omega

/-- Changing only the run lengths keeps every selected index
unchanged. This allows the clock test to discard tuples at their
original geometric weights. -/
theorem selectedFlight_congr_departures {first second : ProbeTurnPrefix d N}
    (hEq : first.departure = second.departure)
    (desired : Fin (k+1) ↪ Fin d) (h₁ : first.hasAllAxes desired)
    (h₂ : second.hasAllAxes desired) :
    first.selectedFlight desired h₁ = second.selectedFlight desired h₂ := by
  ext i
  apply le_antisymm
  · apply first.selectedFlight_first desired h₁
    rw [hEq,second.selectedFlight_axis]
  · apply second.selectedFlight_first desired h₂
    rw [← hEq,first.selectedFlight_axis]

end ProbeTurnPrefix

end LorentzMirror.Retention
