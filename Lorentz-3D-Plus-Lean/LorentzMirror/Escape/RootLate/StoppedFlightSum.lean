import LorentzMirror.Escape.RootLate.FlightMassSum

open scoped BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Retention

variable {d B : ℕ}

namespace RootFlightTape

/-- A whole straight fragment followed by its first proposed turn.
A blocked turn or a killing arm gives no continuing flight. -/
noncomputable def nextFlight (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (cap : ℕ)
    (s : RootFlightTape (gridRegion low forward B)) (k : ℕ) (b : Port d) :
    Option (RootFlightTape (gridRegion low forward B)) := do
  let a ← straightArrival L s.flightStart k
  let block := s.rows ∪ straightRowsAhead L s.flightStart cap
  if incidenceLine (a.1,b) ∈ incomingBlockedRows low forward B L block then none
  else do
    let y ← L.move (a.1,b)
    pure ⟨y,y,block ∪ linesThrough a.1.val,s.used,s.turns+1,0,some a.1.val⟩

noncomputable def blockedDeparture (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (cap : ℕ)
    (s : RootFlightTape (gridRegion low forward B)) (k : ℕ) (b : Port d) : Prop :=
  ∃ a, straightArrival L s.flightStart k = some a ∧
    b.1 ≠ a.2.1 ∧ incidenceLine (a.1,b) ∈
      incomingBlockedRows low forward B L (s.rows ∪ straightRowsAhead L s.flightStart cap)

noncomputable def blockedFlightMass (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (cap : ℕ) (p : ℝ)
    (s : RootFlightTape (gridRegion low forward B)) : ℝ :=
  ∑ k ∈ Finset.range (cap+1), ∑ b,
    if blockedDeparture low forward L cap s k b then turnWordMass L s.flightStart p k b else 0

theorem blockedFlightMass_le (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ x ∈ gridRegion low forward B, x ∈ keep)
    (s : RootFlightTape (gridRegion low forward B)) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (cap : ℕ) (hc : cap < B) :
    blockedFlightMass low forward (physicalExteriorLinksWithin (gridRegion low forward B) ω keep)
      cap p s ≤ 6*(s.rows.card+2)*p := by
  let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
  let block := incomingBlockedRows low forward B L (s.rows ∪ straightRowsAhead L s.flightStart cap)
  have hh := rootFlightTape_blocked_turn_le low forward ω keep hkeep s hp cap hc
  refine le_trans ?_ hh
  change (∑ k ∈ Finset.range (cap+1), ∑ b,
    if blockedDeparture low forward L cap s k b then turnWordMass L s.flightStart p k b else 0) ≤
      ∑ k ∈ blockedTimes L s.flightStart block (Finset.range (cap+1)), firstTurnMass L s.flightStart p k
  rw [blockedTimes,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro k _
  by_cases hblocked : ∃ a, straightArrival L s.flightStart k = some a ∧
      ∃ out : Port d, out.1 ≠ a.2.1 ∧ incidenceLine (a.1,out) ∈ block
  · rw [ite_eq_left hblocked,← firstTurnMass_scatter L s.flightStart hp]
    exact Finset.sum_le_sum fun b _ => by
      split
      · exact le_rfl
      · exact turnWordMass_nonneg L s.flightStart hp k b
  · rw [ite_eq_right hblocked]
    apply Finset.sum_nonpos
    intro b _
    rw [ite_eq_right]
    intro hb
    obtain ⟨a,ha,htrans,hlisted⟩ := hb
    exact hblocked ⟨a,ha,b,htrans,hlisted⟩

theorem nextFlight_rows (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ x ∈ gridRegion low forward B, x ∈ keep)
    (cap : ℕ) (hc : cap < B) (s t : RootFlightTape (gridRegion low forward B))
    (k : ℕ) (b : Port d)
    (h : nextFlight low forward (physicalExteriorLinksWithin (gridRegion low forward B) ω keep)
        cap s k b = some t) :
    t.rows.card ≤ s.rows.card+2+d := by
  unfold nextFlight at h
  cases he : straightArrival (physicalExteriorLinksWithin (gridRegion low forward B) ω keep)
    s.flightStart k with
  | none => simp [he] at h
  | some a =>
    simp only [he] at h
    change (if _ then _ else _) = _ at h
    split at h
    · cases h
    · cases hm : (physicalExteriorLinksWithin (gridRegion low forward B) ω keep).move (a.1,b) with
      | none => simp [hm] at h
      | some y =>
        simp only [hm,Option.bind_some] at h
        have he := Option.some.inj h
        subst t
        have hrows := straightRowsAhead_card low forward ω keep hkeep s.flightStart cap hc
        have hmark := linesThrough_card a.1.val
        exact (Finset.card_union_le _ _).trans
          (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hrows _)) hmark)

/-- The first prohibited turn along a sequence of fresh flights.
The continuation integrates the whole next-turn history with its
original mass, including the time and port of the turn. -/
noncomputable def blockedBeforeFlights (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (cap : ℕ) (p : ℝ) :
    ℕ → RootFlightTape (gridRegion low forward B) → ℝ
  | 0, _ => 0
  | n+1, s =>
    blockedFlightMass low forward L cap p s +
      ∑ k ∈ Finset.range (cap+1), ∑ b,
        turnWordMass L s.flightStart p k b *
          ((nextFlight low forward L cap s k b).elim 0
            (blockedBeforeFlights low forward L cap p n))

/-- The entire stopped, first-blocked-turn mass is bounded by summing
over the number of flights, without conditioning on successful test
outcomes or on survival. -/
theorem blockedBeforeFlights_le (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ x ∈ gridRegion low forward B, x ∈ keep)
    (cap : ℕ) (hc : cap < B) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (n : ℕ) (s : RootFlightTape (gridRegion low forward B)) :
    blockedBeforeFlights low forward (physicalExteriorLinksWithin (gridRegion low forward B) ω keep)
      cap p n s ≤ 6*n*(s.rows.card+2+(2+d)*n)*p := by
  let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
  have hp0 := hp.1
  induction n generalizing s with
  | zero => simp [blockedBeforeFlights]
  | succ n ih =>
    let C : ℝ := 6*n*(s.rows.card+2+(2+(d : ℝ))*(n+1))*p
    have hC : 0 ≤ C := by dsimp [C]; positivity
    rw [blockedBeforeFlights]
    calc
      _ ≤ (6*(s.rows.card+2)*p) +
          ∑ k ∈ Finset.range (cap+1), ∑ b, turnWordMass L s.flightStart p k b*C := by
        refine add_le_add (blockedFlightMass_le low forward ω keep hkeep s hp cap hc) ?_
        apply Finset.sum_le_sum
        intro k _
        apply Finset.sum_le_sum
        intro b _
        apply mul_le_mul_of_nonneg_left _ (turnWordMass_nonneg L s.flightStart hp k b)
        change ((nextFlight low forward L cap s k b).elim 0 _) ≤ C
        cases ht : nextFlight low forward L cap s k b with
        | none => exact hC
        | some t =>
          refine (ih t).trans ?_
          have hr := nextFlight_rows low forward ω keep hkeep cap hc s t k b ht
          have hf : (t.rows.card : ℝ) ≤ (s.rows.card : ℝ)+2+d := by exact_mod_cast hr
          dsimp [C]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hp0
          nlinarith
      _ ≤ (6*(s.rows.card+2)*p) + C := by
        simp_rw [← Finset.sum_mul]
        exact add_le_add_right
          (mul_le_of_le_one_left hC (turnWordMass_sum L s.flightStart hp (cap+1))) _
      _ ≤ _ := by
        dsimp [C]
        push_cast
        nlinarith [mul_nonneg hp0 (mul_nonneg (show 0 ≤ (2+(d : ℝ)) by positivity)
          (show 0 ≤ (n : ℝ)+1 by positivity))]

end RootFlightTape

end LorentzMirror.Escape.RootLate
