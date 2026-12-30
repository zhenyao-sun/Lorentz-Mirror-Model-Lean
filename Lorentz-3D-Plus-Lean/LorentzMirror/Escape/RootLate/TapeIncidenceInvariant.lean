import LorentzMirror.Escape.RootLate.TapeUnsafeStep
import LorentzMirror.Escape.RootLate.FlightNoParallelRepeat

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d B : ℕ}

/-- Every used incidence is on a retired row, belongs to the last
turn, or belongs to a straight query already made in this flight.
The retired rows are avoided by all reachable short-flight arrivals.
The last turn is excluded separately. -/
structure TapeIncidenceInvariant {R : Finset (Site d)} (L : ExteriorLinks ↥R d)
    (cap : ℕ) (s : RootFlightTape R) (retired : Finset (ProbeLine d)) : Prop where
  retired_subset : retired ⊆ s.rows
  clear : ∀ n ≤ cap, ∀ a, straightArrival L s.flightStart n = some a →
    incidenceLine a ∉ retired
  used : ∀ z b, (z,b) ∈ s.used →
    tapePortLine z b.1 ∈ retired ∨ s.lastTurn = some z ∨
    ∃ n < s.elapsed, ∃ a, straightArrival L s.flightStart n = some a ∧
      (z,b) ∈ ({(a.1.val,a.2),(a.1.val,a.2.opposite)} : Finset (Site d × Port d))

theorem tapeIncidence_initial {R : Finset (Site d)} (L : ExteriorLinks ↥R d)
    (cap : ℕ) (s : GridState R) (rows : Finset (ProbeLine d)) (used : Finset (Site d × Port d))
    (hclear : ∀ n ≤ cap, ∀ a, straightArrival L s n = some a → incidenceLine a ∉ rows)
    (hused : ∀ z b, (z,b) ∈ used → tapePortLine z b.1 ∈ rows) :
    TapeIncidenceInvariant L cap (RootFlightTape.initial s rows used) rows :=
  ⟨Finset.Subset.rfl,hclear,fun z b h => Or.inl (hused z b h)⟩

theorem tapeIncidence_advance (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ gridRegion low forward B, z ∈ keep)
    (cap turnCap : ℕ) (hcap : cap+1 < B)
    (s t : RootFlightTape (gridRegion low forward B)) (retired : Finset (ProbeLine d))
    (b : Port d) (C : DepartureCylinder d) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    TapeReportInvariant L cap s C → TapeIncidenceInvariant L cap s retired →
    s.advance low forward L cap turnCap b = some t →
    ∃ nextRetired, TapeIncidenceInvariant L cap t nextRetired := by
  intro L hs hi ht
  unfold RootFlightTape.advance at ht
  split at ht
  · cases ht
  · dsimp only at ht
    split at ht
    next hb =>
      split at ht
      · cases hm : L.move (s.arrival.1,b) with
        | none => simp [hm] at ht
        | some y =>
          rw [hm] at ht
          cases ht
          refine ⟨retired,hi.retired_subset,hi.clear,?_⟩
          intro z c hzc
          change (z,c) ∈ insert (s.arrival.1.val,s.arrival.2) (insert (s.arrival.1.val,b) s.used) at hzc
          rcases Finset.mem_insert.mp hzc with he | hzc
          · exact Or.inr (Or.inr ⟨s.elapsed,Nat.lt_succ_self _,s.arrival,hs.clock,
              Finset.mem_insert.mpr (Or.inl he)⟩)
          · rcases Finset.mem_insert.mp hzc with he | hzc
            · rw [hb] at he
              exact Or.inr (Or.inr ⟨s.elapsed,Nat.lt_succ_self _,s.arrival,hs.clock,
                Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr he))⟩)
            · rcases hi.used z c hzc with he | he | ⟨n,hn,a,ha,hpair⟩
              · exact Or.inl he
              · exact Or.inr (Or.inl he)
              · exact Or.inr (Or.inr ⟨n,hn.step,a,ha,hpair⟩)
      · cases ht
    next hb =>
      split at ht
      next hallowed =>
        cases hm : L.move (s.arrival.1,b) with
        | none => simp [hm] at ht
        | some y =>
          rw [hm] at ht
          cases ht
          let block := s.rows ∪ straightRowsAhead L s.flightStart cap
          refine ⟨block,Finset.subset_union_left,?_,?_⟩
          · intro n hn a ha haold
            have hpath : straightArrival L (s.arrival.1,b.opposite) (1+n) = some a := by
              rw [straightArrival_add]
              change (L.move (s.arrival.1,b.opposite.opposite)).bind _ = _
              rw [Port.opposite_opposite,hm]
              exact ha
            have hblock : incidenceLine (s.arrival.1,b.opposite) ∉
                incomingBlockedRows low forward B L block := hallowed.2
            exact shortPhysicalFlight_avoids_listed low forward ω keep hkeep block
              (s.arrival.1,b.opposite) a (1+n) (by omega) hblock hpath haold
          · intro z c hzc
            change (z,c) ∈ insert (s.arrival.1.val,s.arrival.2) (insert (s.arrival.1.val,b) s.used) at hzc
            rcases Finset.mem_insert.mp hzc with he | hzc
            · exact Or.inr (Or.inl (congrArg some (congrArg Prod.fst he).symm))
            · rcases Finset.mem_insert.mp hzc with he | hzc
              · exact Or.inr (Or.inl (congrArg some (congrArg Prod.fst he).symm))
              · rcases hi.used z c hzc with he | he | ⟨n,hn,a,ha,hpair⟩
                · exact Or.inl (Finset.mem_union_left _ (hi.retired_subset he))
                · exact Or.inl (Finset.mem_union_left _ (hs.lastCovered _ he _))
                · have hrow : tapePortLine z c.1 = incidenceLine a := by
                    rcases Finset.mem_insert.mp hpair with hq | hq
                    · rcases Prod.mk.inj hq with ⟨rfl,rfl⟩
                      rfl
                    · rcases Prod.mk.inj (Finset.mem_singleton.mp hq) with ⟨rfl,rfl⟩
                      rfl
                  rw [hrow]
                  exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                    ⟨n,Finset.mem_range.mpr (by have := hs.elapsed; omega),by simp [ha]⟩))
      next _ => cases ht

/-- The arrived incidence is fresh unless the current site is the
most recent turn. This rules out a separate fresh repeated-bond
hazard along a certified short flight. -/
theorem tapeIncidence_collision_lastTurn (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ gridRegion low forward B, z ∈ keep)
    (cap : ℕ) (hcap : cap < B) (s : RootFlightTape (gridRegion low forward B))
    (retired : Finset (ProbeLine d)) (C : DepartureCylinder d) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    TapeReportInvariant L cap s C → TapeIncidenceInvariant L cap s retired →
    (s.arrival.1.val,s.arrival.2) ∈ s.used → s.lastTurn = some s.arrival.1.val := by
  intro L hs hi hused
  rcases hi.used _ _ hused with h | h | ⟨n,hn,a,ha,hpair⟩
  · exact False.elim (hi.clear _ hs.elapsed _ hs.clock h)
  · exact h
  · exact False.elim (shortPhysicalFlight_unused_straight_incidence low forward ω keep hkeep
      s.flightStart a s.arrival n s.elapsed hn (hs.elapsed.trans_lt hcap) ha hs.clock hpair)

end LorentzMirror.Escape.RootLate
