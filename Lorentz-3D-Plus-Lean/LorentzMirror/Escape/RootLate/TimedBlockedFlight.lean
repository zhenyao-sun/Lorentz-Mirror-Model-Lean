import LorentzMirror.Escape.RootLate.StoppedFlightSum

open scoped BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Retention

variable {d B : ℕ}

namespace RootFlightTape

/-- First prohibited turn before the deterministic decision horizon
and flight count. The clock pays k+1 decisions for k preceding
straight decisions and the turn, including any exterior hop. -/
noncomputable def blockedAtClock (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (cap : ℕ) (p : ℝ) :
    ℕ → ℕ → RootFlightTape (gridRegion low forward B) → ℝ
  | 0, _, _ => 0
  | flights+1, time, s =>
      ∑ k ∈ Finset.range (min (cap+1) time), ∑ b,
        turnWordMass L s.flightStart p k b *
          (if blockedDeparture low forward L cap s k b then 1 else
            ((nextFlight low forward L cap s k b).elim 0
              (blockedAtClock low forward L cap p flights (time-(k+1)))))

theorem blockedBeforeFlights_nonneg (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (cap : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (n : ℕ) (s : RootFlightTape (gridRegion low forward B)) :
    0 ≤ blockedBeforeFlights low forward L cap p n s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    rw [blockedBeforeFlights]
    apply add_nonneg
    · exact Finset.sum_nonneg (fun k _ => Finset.sum_nonneg fun b _ => by
        split
        · exact turnWordMass_nonneg L s.flightStart hp k b
        · exact le_rfl)
    · exact Finset.sum_nonneg (fun k _ => Finset.sum_nonneg fun b _ => by
        apply mul_nonneg (turnWordMass_nonneg L s.flightStart hp k b)
        cases nextFlight low forward L cap s k b with
        | none => exact le_rfl
        | some t => exact ih t)

theorem blockedAtClock_le_untimed (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (cap : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (flights time : ℕ) (s : RootFlightTape (gridRegion low forward B)) :
    blockedAtClock low forward L cap p flights time s ≤ blockedBeforeFlights low forward L cap p flights s := by
  induction flights generalizing time s with
  | zero => exact le_rfl
  | succ n ih =>
    rw [blockedAtClock,blockedBeforeFlights,blockedFlightMass,← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    refine le_trans (b := ∑ k ∈ Finset.range (min (cap+1) time), ∑ b,
      ((if blockedDeparture low forward L cap s k b then turnWordMass L s.flightStart p k b else 0) +
        turnWordMass L s.flightStart p k b *
          ((nextFlight low forward L cap s k b).elim 0 (blockedBeforeFlights low forward L cap p n))))
      (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun b _ => ?_) ?_
    · by_cases he : blockedDeparture low forward L cap s k b
      · rw [ite_eq_left he,ite_eq_left he,mul_one]
        exact le_add_of_nonneg_right (mul_nonneg (turnWordMass_nonneg L s.flightStart hp _ _)
          (by
            cases nextFlight low forward L cap s k b with
            | none => exact le_rfl
            | some t => exact blockedBeforeFlights_nonneg low forward L cap hp n t))
      · rw [ite_eq_right he,ite_eq_right he,zero_add]
        apply mul_le_mul_of_nonneg_left _ (turnWordMass_nonneg L s.flightStart hp _ _)
        cases nextFlight low forward L cap s k b with
        | none => exact le_rfl
        | some t => exact ih _ _
    · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_left _ _))
      intro k _ _
      apply Finset.sum_nonneg
      intro b _
      apply add_nonneg
      · split
        · exact turnWordMass_nonneg L s.flightStart hp _ _
        · exact le_rfl
      · apply mul_nonneg (turnWordMass_nonneg L s.flightStart hp _ _)
        cases nextFlight low forward L cap s k b with
        | none => exact le_rfl
        | some t => exact blockedBeforeFlights_nonneg low forward L cap hp n t

/-- The root-clock bound after averaging the actual successful seed
vectors with their original weights. -/
theorem weighted_blockedAtClock_le {J : Type*} (seeds : Finset J)
    (low : Site d) (forward : Fin d → Bool) (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ gridRegion low forward B, z ∈ keep)
    (cap : ℕ) (hc : cap < B) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (weight : J → ℝ) (tape : J → RootFlightTape (gridRegion low forward B))
    (hw : ∀ j ∈ seeds, 0 ≤ weight j) (rows flights time : ℕ)
    (hrows : ∀ j ∈ seeds, (tape j).rows.card ≤ rows) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    (∑ j ∈ seeds, weight j * blockedAtClock low forward L cap p flights time (tape j)) ≤
      (∑ j ∈ seeds, weight j) * (6*flights*(rows+2+(2+d)*flights)*p) := by
  intro L
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hw j hj)
  refine (blockedAtClock_le_untimed low forward L cap hp flights time (tape j)).trans ?_
  refine (blockedBeforeFlights_le low forward ω keep hkeep cap hc hp flights (tape j)).trans ?_
  have hp0 := hp.1
  have hr : ((tape j).rows.card : ℝ) ≤ rows := by exact_mod_cast hrows j hj
  gcongr

end RootFlightTape

end LorentzMirror.Escape.RootLate
