import LorentzMirror.Escape.RootLate.FirstFaultEarlierCharge
import LorentzMirror.Escape.RootLate.FreshTurnTail

open scoped Classical BigOperators

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d B : ℕ} {ι : Type*}

theorem freshTurnHit_nonneg (L : ExteriorLinks ι d) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (n k : ℕ) (x : ι × Port d) : 0 ≤ freshTurnHit L p n k x := by
  induction n generalizing k x with
  | zero => cases k <;> simp [freshTurnHit]
  | succ n ih =>
    cases k with
    | zero => exact zero_le_one
    | succ k =>
      rw [freshTurnHit]
      apply Finset.sum_nonneg
      intro b _
      cases hm : L.move (x.1,b) with
      | none => simp [hm]
      | some y =>
        simp only [hm]
        exact mul_nonneg (freshScatter_nonneg hp _ _) (ih _ _)

private theorem advance_turns_eq (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (cap turnCap : ℕ)
    (s t : RootFlightTape (gridRegion low forward B)) (b : Port d)
    (ht : s.advance low forward L cap turnCap b = some t) :
    t.turns = s.turns + if b = s.arrival.2.opposite then 0 else 1 := by
  unfold RootFlightTape.advance at ht
  split at ht
  · cases ht
  · dsimp only at ht
    split at ht <;> rename_i hb
    · split at ht
      · cases he : L.move (s.arrival.1,b) with
        | none => simp [he] at ht
        | some y =>
          rw [he] at ht
          cases ht
          simp [hb]
      · cases ht
    · split at ht
      · cases he : L.move (s.arrival.1,b) with
        | none => simp [he] at ht
        | some y =>
          rw [he] at ht
          cases ht
          simp [hb]
      · cases ht

/-- The exact excess-turn first-unsafe mass of the routed safe tape is
dominated by the killed fresh probability of reaching the turn count.
No extra coins are read after the stopped tape first becomes unsafe. -/
theorem actualExcessTurnPayoff_le
    (low : Site d) (forward : Fin d → Bool) (ω : Environment d) (keep : Set (Site d))
    (cap turnCap : ℕ) (s : RootFlightTape (gridRegion low forward B))
    (C : DepartureCylinder d) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : ℕ)
    (w : List (Port d)) (t : RootFlightTape (gridRegion low forward B)) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    s.run low forward L cap turnCap w = some t →
    prefixFirstFault (iidDeparture Subtype.val L s.arrival C p)
      (livePreQuery low forward L cap turnCap s)
      (tapePhysicalFault low forward ω keep cap turnCap s 1) n w ≤
      freshTurnHit L p n (turnCap+1-t.turns) t.arrival := by
  intro L ht
  let Q := iidDeparture Subtype.val L s.arrival C p
  let safe := livePreQuery low forward L cap turnCap s
  let fault := tapePhysicalFault low forward ω keep cap turnCap s 1
  have hQ (v : List (Port d)) (b : Port d) := (routed_rows Subtype.val L s.arrival C hp v).2.2.1 b
  have hrow (v : List (Port d)) := (routed_rows Subtype.val L s.arrival C hp v).2.2.2
  change prefixFirstFault Q safe fault n w ≤ _
  induction n generalizing w t with
  | zero => exact freshTurnHit_nonneg L hp _ _ _
  | succ n ih =>
    cases hk : turnCap+1-t.turns with
    | zero => exact prefixFirstFault_le_one Q safe fault hQ hrow _ _
    | succ k =>
      rw [prefixFirstFault]
      split
      next hs =>
        obtain ⟨R,hR⟩ := RootFlightTape.run_route low forward L cap turnCap w s t C ht
        rw [freshTurnHit]
        apply Finset.sum_le_sum
        intro b _
        unfold Q iidDeparture
        rw [hR]
        cases hy : L.move (t.arrival.1,b) with
        | none => simp [hy]
        | some y =>
          simp only [hy,Option.some_ne_none,if_false]
          apply mul_le_mul_of_nonneg_left _ (freshScatter_nonneg hp _ _)
          by_cases hnext : safe (w++[b])
          · rw [if_pos hnext]
            obtain ⟨u,hu,_,_⟩ := hnext
            have huRun := hu
            rw [RootFlightTape.run_append_decision,ht,Option.bind_some] at hu
            have hy' := RootFlightTape.advance_route low forward L cap turnCap b t u hu
            rw [hy,Option.some.injEq] at hy'
            have hnew := advance_turns_eq low forward L cap turnCap t u b hu
            have he : turnCap+1-u.turns = if b = t.arrival.2.opposite then k+1 else k := by
              rw [hnew]
              split <;> omega
            rw [hy',← he]
            exact ih _ _ huRun
          · rw [if_neg hnext]
            by_cases hf : fault w b
            · rw [if_pos hf]
              obtain ⟨t',ht',haxis,hf'⟩ := hf
              rw [ht,Option.some.injEq] at ht'
              subst t'
              have hne : b ≠ t.arrival.2.opposite := fun he => haxis (show b.1 = t.arrival.2.opposite.1 from congrArg (fun q : Port d => q.1) he)
              have he : k = 0 := by omega
              rw [if_neg hne,he]
              cases n <;> exact le_rfl
            · rw [if_neg hf]
              exact freshTurnHit_nonneg L hp _ _ _
      next _ => exact freshTurnHit_nonneg L hp _ _ _

/-- The concentration estimate applies to each actual seed record
before multiplying by its unnormalized success mass. -/
theorem actualExcessTurnPayoff_initial_le
    (low : Site d) (forward : Fin d → Bool) (ω : Environment d) (keep : Set (Site d))
    (cap turnCap : ℕ) (s : RootFlightTape (gridRegion low forward B))
    (C : DepartureCylinder d) {p ζ : ℝ} (hp : p ∈ Set.Icc 0 1) (hζ : 1 ≤ ζ)
    (hzero : s.turns = 0) (n : ℕ) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    prefixFirstFault (iidDeparture Subtype.val L s.arrival C p)
      (livePreQuery low forward L cap turnCap s)
      (tapePhysicalFault low forward ω keep cap turnCap s 1) n [] ≤
      (1+p*(ζ-1))^n/ζ^(turnCap+1) := by
  intro L
  have h := actualExcessTurnPayoff_le low forward ω keep cap turnCap s C hp n [] s rfl
  exact h.trans (by rw [hzero,Nat.sub_zero]; exact freshTurnHit_le L hp hζ _ _ _)

end LorentzMirror.Escape.RootLate
