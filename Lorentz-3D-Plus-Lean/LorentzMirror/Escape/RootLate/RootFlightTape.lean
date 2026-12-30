import LorentzMirror.Escape.RootLate.BlockedFlightCharge
import LorentzMirror.Escape.RootLate.StoppedRootComparison

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d B : ℕ}

/-- Include all coordinate lines through a protected point in the
turn exclusions. For the current flight only its starting turn is
protected this way. -/
noncomputable def linesThrough (z : Site d) : Finset (ProbeLine d) :=
  Finset.univ.image (fun i : Fin d => (⟨i,Function.update z i 0⟩ : ProbeLine d))

noncomputable def straightRowsAhead {R : Finset (Site d)} (L : ExteriorLinks ↥R d)
    (a : GridState R) (cutoff : ℕ) : Finset (ProbeLine d) :=
  (Finset.range (cutoff+1)).biUnion fun t => ((straightArrival L a t).map incidenceLine).toFinset

/-- The live safe-flight record tracks exact incoming ports, elapsed
straight decisions, actual used incidences, and the rows that the
next flight must avoid. -/
structure RootFlightTape (R : Finset (Site d)) where
  arrival : GridState R
  flightStart : GridState R
  rows : Finset (ProbeLine d)
  used : Finset (Site d × Port d)
  turns : ℕ
  elapsed : ℕ
  lastTurn : Option (Site d)

namespace RootFlightTape

noncomputable def initial {R : Finset (Site d)} (start : GridState R)
    (oldRows : Finset (ProbeLine d)) (used : Finset (Site d × Port d)) :
    RootFlightTape R :=
  ⟨start,start,oldRows,used,0,0,none⟩

/-- A live step stops upon excessive turns, long straight runs,
a return to the starting turn, a repeated physical incidence,
or a turn onto a prohibited line. Killing is handled by the same
fixed exterior used in the fresh and frozen routed laws. -/
noncomputable def advance (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d)
    (flightCap turnCap : ℕ) (b : Port d) (s : RootFlightTape (gridRegion low forward B)) :
    Option (RootFlightTape (gridRegion low forward B)) :=
  if (s.arrival.1.val,s.arrival.2) ∈ s.used ∨ s.lastTurn = some s.arrival.1.val then none
  else
    let used := insert (s.arrival.1.val,s.arrival.2) (insert (s.arrival.1.val,b) s.used)
    if b = s.arrival.2.opposite then
      if s.elapsed < flightCap then
        (L.move (s.arrival.1,b)).map fun y =>
          {s with arrival := y, elapsed := s.elapsed+1, used := used}
      else none
    else
      let block := s.rows ∪ straightRowsAhead L s.flightStart flightCap
      if s.turns < turnCap ∧
          incidenceLine (s.arrival.1,b) ∉ incomingBlockedRows low forward B L block then
        (L.move (s.arrival.1,b)).map fun y =>
          ⟨y,y,block ∪ linesThrough s.arrival.1.val,used,s.turns+1,0,some s.arrival.1.val⟩
      else none

noncomputable def run (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d)
    (flightCap turnCap : ℕ) (s : RootFlightTape (gridRegion low forward B))
    (word : List (Port d)) : Option (RootFlightTape (gridRegion low forward B)) :=
  word.foldl (fun state b => state.bind (advance low forward L flightCap turnCap b)) (some s)

theorem advance_route (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d)
    (flightCap turnCap : ℕ) (b : Port d) (s t : RootFlightTape (gridRegion low forward B))
    (h : advance low forward L flightCap turnCap b s = some t) :
    L.move (s.arrival.1,b) = some t.arrival := by
  unfold advance at h
  split at h
  · cases h
  · dsimp only at h
    split at h <;> split at h <;> try cases h
    all_goals
      cases hm : L.move (s.arrival.1,b) with
      | none => simp [hm] at h
      | some y =>
        rw [hm] at h
        exact congrArg (fun z : RootFlightTape (gridRegion low forward B) => some z.arrival) (Option.some.inj h)

end RootFlightTape


/-- The full hypothetical straight route up to a short cutoff records
at most two actual rows, also when the route is killed before cutoff. -/
theorem straightRowsAhead_card (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ x ∈ gridRegion low forward B, x ∈ keep)
    (a : GridState (gridRegion low forward B)) (cutoff : ℕ) (hc : cutoff < B) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    (straightRowsAhead L a cutoff).card ≤ 2 := by
  intro L
  let live := fun t : ℕ => (straightArrival L a t).isSome = true
  let alive := (Finset.range (cutoff+1)).filter live
  have h0 : 0 ∈ alive := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),rfl⟩
  let n := alive.max' ⟨0,h0⟩
  have hn := Finset.max'_mem alive ⟨0,h0⟩
  have hn' : n ≤ cutoff := by
    have hh := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    omega
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hn).2
  have hmem {line : ProbeLine d} (hline : line ∈ straightRowsAhead L a cutoff) :
      ∃ t ≤ n, ∃ q, straightArrival L a t = some q ∧ incidenceLine q = line := by
    obtain ⟨t,ht,hl⟩ := Finset.mem_biUnion.mp hline
    obtain ⟨q,hq,hqline⟩ := Option.mem_map.mp (Option.mem_toFinset.mp hl)
    have hqa : straightArrival L a t = some q := hq
    have ht' : t ∈ alive := Finset.mem_filter.mpr ⟨ht,by simp [live,hqa]⟩
    exact ⟨t,Finset.le_max' _ _ ht',q,hqa,hqline⟩
  rcases shortPhysicalFlight_fragments low forward ω keep hkeep a b n (by omega) hb with h |
    ⟨k,j,before,after,hkj,hbefore,hout,hlink,hin,hafter⟩
  · refine (Finset.card_le_card (t := {incidenceLine a}) ?_).trans (by simp)
    intro line hline
    obtain ⟨t,ht,q,hq,rfl⟩ := hmem hline
    obtain ⟨r,hr⟩ := straightFragment_prefix h ht
    have he := liveStraightArrival_of_fragment ω keep hkeep hr
    have hrq := Option.some.inj (he.symm.trans hq)
    subst r
    exact Finset.mem_singleton.mpr (straightFragment_line hr).symm
  · refine (Finset.card_le_card (t := {incidenceLine a,incidenceLine after}) ?_).trans
      (Finset.card_insert_le _ _ |>.trans (by simp))
    intro line hline
    obtain ⟨t,ht,q,hq,rfl⟩ := hmem hline
    by_cases ht' : t ≤ k
    · obtain ⟨r,hr⟩ := straightFragment_prefix hbefore ht'
      have he := liveStraightArrival_of_fragment ω keep hkeep hr
      have hrq := Option.some.inj (he.symm.trans hq)
      subst r
      exact Finset.mem_insert.mpr (Or.inl (straightFragment_line hr).symm)
    · have ha : straightArrival L a (k+1) = some after := by
        rw [straightArrival,liveStraightArrival_of_fragment ω keep hkeep hbefore]
        exact hlink
      let l := t-(k+1)
      have hl : k+1+l = t := by dsimp [l]; omega
      have hq' : straightArrival L after l = some q := by
        rw [← hl,straightArrival_add,ha] at hq
        exact hq
      obtain ⟨r,hr⟩ := straightFragment_prefix hafter (show l ≤ j by omega)
      have he := liveStraightArrival_of_fragment ω keep hkeep hr
      have hrq := Option.some.inj (he.symm.trans hq')
      subst r
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (straightFragment_line hr).symm))


theorem linesThrough_card (z : Site d) : (linesThrough z).card ≤ d := by
  exact Finset.card_image_le.trans (by simp)

theorem RootFlightTape.advance_row_growth (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ x ∈ gridRegion low forward B, x ∈ keep)
    (flightCap turnCap : ℕ) (hc : flightCap < B) (b : Port d)
    (s t : RootFlightTape (gridRegion low forward B))
    (h : RootFlightTape.advance low forward
      (physicalExteriorLinksWithin (gridRegion low forward B) ω keep) flightCap turnCap b s = some t) :
    t.rows.card ≤ s.rows.card+(2+d)*(t.turns-s.turns) ∧
      s.turns ≤ t.turns ∧ t.turns ≤ max turnCap s.turns := by
  unfold RootFlightTape.advance at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · split at h
      · cases hm : (physicalExteriorLinksWithin (gridRegion low forward B) ω keep).move
          (s.arrival.1,b) with
        | none => simp [hm] at h
        | some y =>
          rw [hm] at h
          cases h
          simp
      · cases h
    · split at h
      next hgood =>
        cases hm : (physicalExteriorLinksWithin (gridRegion low forward B) ω keep).move
          (s.arrival.1,b) with
        | none => simp [hm] at h
        | some y =>
          rw [hm] at h
          cases h
          have hrows := straightRowsAhead_card low forward ω keep hkeep s.flightStart flightCap hc
          have hl := linesThrough_card s.arrival.1.val
          refine ⟨?_,by simp,?_⟩
          · refine (Finset.card_union_le _ _).trans ?_
            have hh := Finset.card_union_le s.rows
              (straightRowsAhead (physicalExteriorLinksWithin (gridRegion low forward B) ω keep)
                s.flightStart flightCap)
            dsimp
            simp only [Nat.add_sub_cancel_left,Nat.mul_one]
            omega
          · exact (Nat.succ_le_of_lt hgood.1).trans (le_max_left _ _)
      next _ => cases h


/-- The safe tape, when still live, has the same physical arrival as
the authoritative routed record. The departure constraints remain
those of the exact frozen cylinder. -/
theorem RootFlightTape.run_route (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (flightCap turnCap : ℕ)
    (h : List (Port d)) (s t : RootFlightTape (gridRegion low forward B))
    (C : DepartureCylinder d)
    (ht : RootFlightTape.run low forward L flightCap turnCap s h = some t) :
    ∃ R, routedHistory Subtype.val L s.arrival C h = some (t.arrival,R) := by
  induction h generalizing s C with
  | nil =>
    change some s = some t at ht
    cases ht
    exact ⟨C,rfl⟩
  | cons b h ih =>
    change h.foldl (fun tape b => tape.bind (RootFlightTape.advance low forward L flightCap turnCap b))
      (RootFlightTape.advance low forward L flightCap turnCap b s) = some t at ht
    cases he : RootFlightTape.advance low forward L flightCap turnCap b s with
    | none =>
      have hnil : ∀ w : List (Port d), w.foldl
          (fun tape b => tape.bind (RootFlightTape.advance low forward L flightCap turnCap b)) none =
            none := by
        intro w
        induction w with
        | nil => rfl
        | cons b w ih => exact ih
      rw [he,hnil] at ht
      cases ht
    | some next =>
      rw [he] at ht
      have hn := RootFlightTape.advance_route low forward L flightCap turnCap b s next he
      obtain ⟨R,hR⟩ := ih next
        (C.observe s.arrival.1.val (departureReport s.arrival.2 b)) ht
      exact ⟨R,by simpa [routedHistory,List.foldl_cons,routeRecord,hn] using hR⟩


/-- Conditional cost of turning onto the current finite exclusion
list. The certificate includes the predecessors of all listed
reentry rows and counts the physical deterministic flight. -/
theorem rootFlightTape_blocked_turn_le (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ x ∈ gridRegion low forward B, x ∈ keep)
    (s : RootFlightTape (gridRegion low forward B)) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (flightCap : ℕ) (hc : flightCap < B) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    let listed := s.rows ∪ straightRowsAhead L s.flightStart flightCap
    let blocked := incomingBlockedRows low forward B L listed
    (∑ t ∈ blockedTimes L s.flightStart blocked (Finset.range (flightCap+1)),
      firstTurnMass L s.flightStart p t) ≤ 6*(s.rows.card+2)*p := by
  intro L listed blocked
  have hrows : (straightRowsAhead L s.flightStart flightCap).card ≤ 2 :=
    straightRowsAhead_card low forward ω keep hkeep s.flightStart flightCap hc
  have hl : listed.card ≤ s.rows.card+2 := (Finset.card_union_le _ _).trans (Nat.add_le_add_left hrows _)
  have hb : blocked.card ≤ 3*(s.rows.card+2) :=
    (incomingBlockedRows_card low forward B L listed).trans (Nat.mul_le_mul_left _ hl)
  have hreal : (blocked.card : ℝ) ≤ 3*((s.rows.card : ℝ)+2) := by exact_mod_cast hb
  refine le_trans
    (actualShortFlight_blockedTurn_charge low forward ω keep hkeep s.flightStart blocked hp flightCap hc) ?_
  exact mul_le_mul_of_nonneg_right (by linarith) hp.1

end LorentzMirror.Escape.RootLate
