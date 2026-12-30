import LorentzMirror.Escape.RootLate.TapeIncidenceInvariant

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d B : ℕ}

/-- The most recent turn remembers an actual preceding arrival
and the transverse departure from it that started this flight. -/
def TapeTurnOrigin {R : Finset (Site d)} (L : ExteriorLinks ↥R d) (s : RootFlightTape R) : Prop :=
  ∀ z, s.lastTurn = some z → ∃ (a : GridState R) (b : Port d),
    a.1.val = z ∧ b.1 ≠ a.2.1 ∧ L.move (a.1,b) = some s.flightStart

theorem tapeTurnOrigin_initial {R : Finset (Site d)} (L : ExteriorLinks ↥R d)
    (s : GridState R) (rows : Finset (ProbeLine d)) (used : Finset (Site d × Port d)) :
    TapeTurnOrigin L (RootFlightTape.initial s rows used) := by
  intro z hz
  cases hz

theorem tapeTurnOrigin_advance (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (cap turns : ℕ)
    (s t : RootFlightTape (gridRegion low forward B)) (b : Port d) {p : ℝ}
    (hp : 0 < freshScatter p s.arrival.2 b)
    (hs : TapeTurnOrigin L s)
    (ht : s.advance low forward L cap turns b = some t) :
    TapeTurnOrigin L t := by
  unfold RootFlightTape.advance at ht
  split at ht
  · cases ht
  · dsimp only at ht
    split at ht
    · split at ht
      · cases hm : L.move (s.arrival.1,b) with
        | none => simp [hm] at ht
        | some y =>
          rw [hm] at ht
          cases ht
          exact hs
      · cases ht
    next hb =>
      split at ht
      · cases hm : L.move (s.arrival.1,b) with
        | none => simp [hm] at ht
        | some y =>
          rw [hm] at ht
          cases ht
          intro z hz
          exact ⟨s.arrival,b,Option.some.inj hz,
            (RootFlightTape.freshScatter_positive_straight_or_transverse _ _ hp).resolve_left hb,hm⟩
      · cases ht

/-- A live return to the last turn on the same short flight is
charged at the earlier transverse decision, in the previously
verified fixed-exterior hazard set. -/
theorem tapeLastTurn_charged (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d)) (cap : ℕ) (hc : cap+1 < B)
    (s : RootFlightTape (gridRegion low forward B)) (C : DepartureCylinder d) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    TapeReportInvariant L cap s C → TapeTurnOrigin L s →
    s.lastTurn = some s.arrival.1.val →
    ∃ a b, a.1.val = s.arrival.1.val ∧ b.1 ≠ a.2.1 ∧
      L.move (a.1,b) = some s.flightStart ∧ a ∈ shortSelfReturnArrivals low forward ω keep := by
  intro L hs ht hm
  obtain ⟨a,b,ha,haxis,hmove⟩ := ht _ hm
  have hpath : straightArrival L (a.1,b.opposite) (1+s.elapsed) = some s.arrival := by
    rw [straightArrival_add]
    change (L.move (a.1,b.opposite.opposite)).bind _ = _
    rw [Port.opposite_opposite,hmove]
    exact hs.clock
  refine ⟨a,b,ha,haxis,hmove,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  exact ⟨b,haxis,1+s.elapsed,by omega,by have := hs.elapsed; omega,s.arrival,hpath,ha.symm⟩

end LorentzMirror.Escape.RootLate
