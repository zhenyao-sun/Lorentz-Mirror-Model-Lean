import LorentzMirror.Escape.RootLate.LinkHits

open scoped BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Retention

variable {d : ℕ} {ι : Type*}

/-- The deterministic route of a fresh flight if each decision remains
straight, stopped by the cemetery arm. -/
def straightArrival (L : ExteriorLinks ι d) (s : ι × Port d) : ℕ → Option (ι × Port d)
  | 0 => some s
  | k+1 => (straightArrival L s k).bind (fun a => L.move (a.1,a.2.opposite))

/-- Probability of the preceding straight decisions with no killing.
Arrival weights remain unnormalized after a link to the cemetery. -/
noncomputable def straightFlightMass (L : ExteriorLinks ι d) (s : ι × Port d)
    (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 =>
    match straightArrival L s k, straightArrival L s (k+1) with
    | some a, some _ => straightFlightMass L s p k * freshScatter p a.2 a.2.opposite
    | _, _ => 0

theorem straightFlightMass_bounds (L : ExteriorLinks ι d) (s : ι × Port d)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (k : ℕ) :
    straightFlightMass L s p k ∈ Set.Icc 0 1 := by
  induction k with
  | zero => exact ⟨zero_le_one,le_rfl⟩
  | succ k ih =>
    rw [straightFlightMass]
    split
    next a _ _ _ =>
      have hq := freshScatter_nonneg hp a.2 a.2.opposite
      have hq1 : freshScatter p a.2 a.2.opposite ≤ 1 := by
        rw [← freshScatter_row_sum p a.2]
        exact Finset.single_le_sum (fun b _ => freshScatter_nonneg hp a.2 b) (Finset.mem_univ _)
      exact ⟨mul_nonneg ih.1 hq,(mul_le_of_le_one_right ih.1 hq1).trans ih.2⟩
    all_goals exact ⟨le_rfl,zero_le_one⟩

/-- Any subset of the deterministic straight route can be charged under
the actual fresh law for the first nonstraight decision. The candidate
positions may depend on the entire preceding common prefix. -/
theorem freshFlight_candidate_charge (L : ExteriorLinks ι d) (s : ι × Port d)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (candidate : Finset ℕ) :
    (∑ k ∈ candidate, match straightArrival L s k with
      | none => 0
      | some a => straightFlightMass L s p k * freshTurn p a.2) ≤ candidate.card*p := by
  calc
    _ ≤ ∑ _ ∈ candidate, p := by
      apply Finset.sum_le_sum
      intro k _
      cases straightArrival L s k with
      | none => exact hp.1
      | some a =>
        exact (mul_le_of_le_one_left ENNReal.toReal_nonneg
          (straightFlightMass_bounds L s hp k).2).trans (fresh_turn_le hp a.2)
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]

end LorentzMirror.Escape.RootLate
