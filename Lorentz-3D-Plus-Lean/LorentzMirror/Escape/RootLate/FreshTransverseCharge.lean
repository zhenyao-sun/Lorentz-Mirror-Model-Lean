import LorentzMirror.Escape.RootLate.FreshFlightCharge
import LorentzMirror.Escape.Retention.ProbeLineExclusions

open scoped BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Retention

variable {d : ℕ} {ι : Type*}

/-- Unnormalized fresh mass of arriving at the queried time with no
preceding turn and scattering nonstraight on that decision. -/
noncomputable def firstTurnMass (L : ExteriorLinks ι d) (s : ι × Port d) (p : ℝ) (k : ℕ) : ℝ :=
  match straightArrival L s k with
  | none => 0
  | some a => straightFlightMass L s p k * freshTurn p a.2

theorem firstTurnMass_le (L : ExteriorLinks ι d) (s : ι × Port d)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (k : ℕ) :
    firstTurnMass L s p k ≤ p := by
  have h := freshFlight_candidate_charge L s hp {k}
  cases he : straightArrival L s k <;> simpa [firstTurnMass,he] using h

/-- Apply the shared transverse geometry directly to the killed fresh
root flight. The two fragments carry their original query times so that
a forbidden turn is weighted by its fresh prefix probability. -/
theorem freshRoot_twoFragment_transverse_charge {I J : Type*} [Fintype I] [Fintype J]
    (L : ExteriorLinks ι d) (s : ι × Port d) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (first second : ProbeLine d) (f : I ↪ Site d) (g : J ↪ Site d)
    (hf : ∀ i, first.Contains (f i)) (hg : ∀ j, second.Contains (g j))
    (time₁ : I → ℕ) (time₂ : J → ℕ) (listed : Finset (ProbeLine d)) :
    (∑ i ∈ Finset.univ.filter (fun i => ∃ v ∈ listed,
        first.axis ≠ v.axis ∧ v.Contains (f i)), firstTurnMass L s p (time₁ i)) +
    (∑ j ∈ Finset.univ.filter (fun j => ∃ v ∈ listed,
        second.axis ≠ v.axis ∧ v.Contains (g j)), firstTurnMass L s p (time₂ j)) ≤
      2*listed.card*p := by
  let U := Finset.univ.filter (fun i => ∃ v ∈ listed, first.axis ≠ v.axis ∧ v.Contains (f i))
  let V := Finset.univ.filter (fun j => ∃ v ∈ listed, second.axis ≠ v.axis ∧ v.Contains (g j))
  have hc : U.card + V.card ≤ 2*listed.card :=
    probeTwoFragments_forbidden_count first second f g hf hg listed
  calc
    _ ≤ (∑ _ ∈ U, p) + ∑ _ ∈ V, p :=
      add_le_add (Finset.sum_le_sum fun i _ => firstTurnMass_le L s hp (time₁ i))
        (Finset.sum_le_sum fun j _ => firstTurnMass_le L s hp (time₂ j))
    _ = ((U.card : ℝ) + V.card)*p := by simp [Finset.sum_const,nsmul_eq_mul,add_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hp.1

end LorentzMirror.Escape.RootLate
