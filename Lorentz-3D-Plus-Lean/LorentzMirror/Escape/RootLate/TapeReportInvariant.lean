import LorentzMirror.Escape.RootLate.RootFlightTape
import LorentzMirror.Escape.RootLate.LinkedRecord

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d B : ℕ}

noncomputable def tapePortLine (z : Site d) (i : Fin d) : ProbeLine d :=
  ⟨i,Function.update z i 0⟩

theorem tapePortLine_mem (z : Site d) (i : Fin d) : tapePortLine z i ∈ linesThrough z :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem tapePortLine_eq_incidence {R : Finset (Site d)} (a : GridState R) :
    tapePortLine a.1.val a.2.1 = incidenceLine a := rfl

/-- The rows register every constrained nonblank site, except that
the most recent turn can be tracked directly. -/
def TapeReportCovered {R : Finset (Site d)} (s : RootFlightTape R)
    (C : DepartureCylinder d) : Prop :=
  ∀ z, (false,Matching.straight d) ∉ C.localReport z →
    s.lastTurn = some z ∨ ∀ i, tapePortLine z i ∈ s.rows

/-- All reachable arrivals of this flight avoid every protected
reported site except the last turn. That point has its own test. -/
def TapeFlightClear {R : Finset (Site d)} (L : ExteriorLinks ↥R d)
    (cap : ℕ) (s : RootFlightTape R) (C : DepartureCylinder d) : Prop :=
  ∀ n ≤ cap, ∀ a, straightArrival L s.flightStart n = some a →
    (false,Matching.straight d) ∈ C.localReport a.1.val ∨ s.lastTurn = some a.1.val

theorem tapeReport_preQuery {R : Finset (Site d)} (L : ExteriorLinks ↥R d)
    (cap : ℕ) (s : RootFlightTape R) (C : DepartureCylinder d)
    (hclear : TapeFlightClear L cap s C) (hn : s.elapsed ≤ cap)
    (hr : straightArrival L s.flightStart s.elapsed = some s.arrival)
    (hturn : s.lastTurn ≠ some s.arrival.1.val) :
    (false,Matching.straight d) ∈ C.localReport s.arrival.1.val :=
  (hclear s.elapsed hn s.arrival hr).resolve_right hturn

/-- A straight read changes neither the compatibility of the queried
site with a blank nor that of any other site. -/
theorem blankReport_straight_read {d : ℕ} (C : DepartureCylinder d)
    (z w : Site d) (a : Port d) :
    (false,Matching.straight d) ∈ (C.observe w (departureReport a a.opposite)).localReport z ↔
      (false,Matching.straight d) ∈ C.localReport z := by
  by_cases he : z = w
  · subst z
    rw [DepartureCylinder.localReport_observe_same]
    exact ⟨fun hh => hh.1,fun hh => ⟨hh,rfl⟩⟩
  · rw [DepartureCylinder.localReport_observe_other C w z _ he]

theorem tapeReportCovered_advance (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d)
    (flightCap turnCap : ℕ) (b : Port d) (s t : RootFlightTape (gridRegion low forward B))
    (C : DepartureCylinder d) (hC : TapeReportCovered s C)
    (hlast : ∀ z, s.lastTurn = some z → ∀ i, tapePortLine z i ∈ s.rows)
    (ht : s.advance low forward L flightCap turnCap b = some t) :
    TapeReportCovered t (C.observe s.arrival.1.val (departureReport s.arrival.2 b)) ∧
      (∀ z, t.lastTurn = some z → ∀ i, tapePortLine z i ∈ t.rows) := by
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
          subst b
          refine ⟨fun z hz => hC z ?_,hlast⟩
          exact fun h => hz ((blankReport_straight_read C z _ _).mpr h)
      · cases ht
    next hb =>
      split at ht
      · cases hm : L.move (s.arrival.1,b) with
        | none => simp [hm] at ht
        | some y =>
          rw [hm] at ht
          cases ht
          constructor
          · intro z hz
            by_cases hq : z = s.arrival.1.val
            · exact Or.inl (congrArg some hq.symm)
            · right
              have hbad : (false,Matching.straight d) ∉ C.localReport z := by
                rwa [DepartureCylinder.localReport_observe_other _ _ _ _ hq] at hz
              intro i
              have hh := (hC z hbad).elim (fun h => hlast z h i) (fun h => h i)
              exact Finset.mem_union_left _ (Finset.mem_union_left _ hh)
          · intro z hz i
            have he : s.arrival.1.val = z := Option.some.inj hz
            exact Finset.mem_union_right _ (he ▸ tapePortLine_mem s.arrival.1.val i)
      · cases ht

theorem tapeFlightClear_after_turn (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ gridRegion low forward B, z ∈ keep)
    (flightCap : ℕ) (hcap : flightCap+1 < B)
    (s : RootFlightTape (gridRegion low forward B)) (b : Port d) (C : DepartureCylinder d)
    (hC : TapeReportCovered s C)
    (hlast : ∀ z, s.lastTurn = some z → ∀ i, tapePortLine z i ∈ s.rows)
    (y : GridState (gridRegion low forward B)) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    let block := s.rows ∪ straightRowsAhead L s.flightStart flightCap
    (incidenceLine (s.arrival.1,b) ∉ incomingBlockedRows low forward B L block) →
    (L.move (s.arrival.1,b) = some y) →
    TapeFlightClear L flightCap
      (⟨y,y,block ∪ linesThrough s.arrival.1.val,s.used,s.turns+1,0,some s.arrival.1.val⟩ :
        RootFlightTape (gridRegion low forward B))
      (C.observe s.arrival.1.val (departureReport s.arrival.2 b)) := by
  intro L block hforbid hmove n hn a ha
  by_cases he : a.1.val = s.arrival.1.val
  · exact Or.inr (congrArg some he.symm)
  · left
    rw [DepartureCylinder.localReport_observe_other _ _ _ _ he]
    by_contra hn'
    have hm : incidenceLine a ∈ block := by
      rw [← tapePortLine_eq_incidence]
      exact Finset.mem_union_left _ ((hC _ hn').elim (fun hh => hlast _ hh _) (fun hh => hh _))
    have hpath : straightArrival L (s.arrival.1,b.opposite) (1+n) = some a := by
      rw [straightArrival_add]
      change (L.move (s.arrival.1,b.opposite.opposite)).bind _ = _
      rw [Port.opposite_opposite,hmove]
      exact ha
    have hh : incidenceLine (s.arrival.1,b.opposite) ∉ incomingBlockedRows low forward B L block := by
      rw [show incidenceLine (s.arrival.1,b.opposite) = incidenceLine (s.arrival.1,b) from rfl]
      exact hforbid
    exact shortPhysicalFlight_avoids_listed low forward ω keep hkeep block _
      a (1+n) (by omega) hh hpath hm


/-- The comparison state pairs the exact updated frozen report with
the physical safe tape and its clock inside the current flight. -/
structure TapeReportInvariant {R : Finset (Site d)} (L : ExteriorLinks ↥R d)
    (cap : ℕ) (s : RootFlightTape R) (C : DepartureCylinder d) : Prop where
  covered : TapeReportCovered s C
  lastCovered : ∀ z, s.lastTurn = some z → ∀ i, tapePortLine z i ∈ s.rows
  clear : TapeFlightClear L cap s C
  elapsed : s.elapsed ≤ cap
  clock : straightArrival L s.flightStart s.elapsed = some s.arrival

theorem tapeReportInvariant_advance (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ gridRegion low forward B, z ∈ keep)
    (cap turnCap : ℕ) (hcap : cap+1 < B)
    (s t : RootFlightTape (gridRegion low forward B)) (b : Port d) (C : DepartureCylinder d) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    TapeReportInvariant L cap s C →
    s.advance low forward L cap turnCap b = some t →
    TapeReportInvariant L cap t (C.observe s.arrival.1.val (departureReport s.arrival.2 b)) := by
  intro L hs ht
  obtain ⟨hcovered,hlast⟩ := tapeReportCovered_advance low forward L cap turnCap b s t C
    hs.covered hs.lastCovered ht
  unfold RootFlightTape.advance at ht
  split at ht
  · cases ht
  · dsimp only at ht
    split at ht
    next hstraight =>
      split at ht
      next hshort =>
        cases hm : L.move (s.arrival.1,b) with
        | none => simp [hm] at ht
        | some y =>
          rw [hm] at ht
          cases ht
          subst b
          refine ⟨hcovered,hlast,?_,Nat.succ_le_of_lt hshort,?_⟩
          · intro n hn a ha
            exact (hs.clear n hn a ha).imp ((blankReport_straight_read C _ _ _).mpr) id
          · change straightArrival L s.flightStart (s.elapsed+1) = some y
            rw [straightArrival,hs.clock,Option.bind_some]
            exact hm
      next _ => cases ht
    next _ =>
      split at ht
      next hallowed =>
        cases hm : L.move (s.arrival.1,b) with
        | none => simp [hm] at ht
        | some y =>
          rw [hm] at ht
          cases ht
          exact ⟨hcovered,hlast,
            tapeFlightClear_after_turn low forward ω keep hkeep cap hcap s b C hs.covered
              hs.lastCovered _ hallowed.2 hm,Nat.zero_le _,rfl⟩
      next _ => cases ht


/-- The same actual record and all its blank-compatibility invariants
are preserved after any common live routed prefix. -/
theorem tapeReportInvariant_run (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ gridRegion low forward B, z ∈ keep)
    (cap turnCap : ℕ) (hcap : cap+1 < B)
    (s t : RootFlightTape (gridRegion low forward B)) (word : List (Port d))
    (C : DepartureCylinder d) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    TapeReportInvariant L cap s C →
    s.run low forward L cap turnCap word = some t →
    ∃ R, routedHistory Subtype.val L s.arrival C word = some (t.arrival,R) ∧
      TapeReportInvariant L cap t R := by
  intro L hs ht
  induction word generalizing s C with
  | nil =>
    change some s = some t at ht
    cases ht
    exact ⟨C,rfl,hs⟩
  | cons b word ih =>
    change word.foldl (fun tape b => tape.bind (RootFlightTape.advance low forward L cap turnCap b))
      (s.advance low forward L cap turnCap b) = some t at ht
    cases he : s.advance low forward L cap turnCap b with
    | none =>
      have hnil : ∀ w : List (Port d), w.foldl
          (fun tape b => tape.bind (RootFlightTape.advance low forward L cap turnCap b)) none =
            none := by
        intro w
        induction w with
        | nil => rfl
        | cons _ w ih => exact ih
      rw [he,hnil] at ht
      cases ht
    | some next =>
      rw [he] at ht
      have hn := RootFlightTape.advance_route low forward L cap turnCap b s next he
      have hi := tapeReportInvariant_advance low forward ω keep hkeep cap turnCap hcap s next b C hs he
      obtain ⟨R,hR,hI⟩ := ih next _ hi ht
      exact ⟨R,by simpa [routedHistory,List.foldl_cons,routeRecord,hn] using hR,hI⟩

end LorentzMirror.Escape.RootLate
