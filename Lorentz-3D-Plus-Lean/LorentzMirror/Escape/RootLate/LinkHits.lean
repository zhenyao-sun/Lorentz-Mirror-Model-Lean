import LorentzMirror.Escape.RootLate.EligibleSeed

open MeasureTheory
open scoped BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Retention

theorem fresh_turn_le {d : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (u : Port d) :
    (siteLaw d p {m : Matching d | m u ≠ u.opposite}).toReal ≤ p := by
  let A := {m : Matching d | m u ≠ u.opposite}
  have hms : MeasurableSet A := trivial
  change (siteLaw d p A).toReal ≤ p
  rw [siteLaw_of_mem d hp,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    Measure.dirac_apply' _ hms]
  have ha : Matching.straight d ∉ A := fun h => h rfl
  simp only [Set.indicator_of_notMem ha,smul_eq_mul,mul_zero,zero_add,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp.1]
  have h : (uniformMatching d A).toReal ≤ 1 := by
    have h' : uniformMatching d A ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans (by rw [measure_univ])
    simpa using ENNReal.toReal_mono (by simp) h'
  exact mul_le_of_le_one_right hp.1 h

/-- Forward mass through a fresh transition from any given incoming
port, with the additional restriction that the departure turns. -/
noncomputable def freshTurn {d : ℕ} (p : ℝ) (u : Port d) : ℝ :=
  (siteLaw d p {m : Matching d | m u ≠ u.opposite}).toReal

/-- A deterministic set of at most K candidate linked arrivals at any
time costs at most M K times the propagated maximal atom, with a further
factor p when the visit requires a fresh turn. The mass is never
renormalized after a killing transition. -/
theorem fresh_link_turn_mass_le {ι : Type*} [Fintype ι] {d : ℕ}
    (L : ExteriorLinks ι d) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (mass : ι × Port d → ℝ) (C : ℝ) (hC : 0 ≤ C) (hM : ∀ y, mass y ≤ C)
    (M K : ℕ) (targets : ℕ → Finset (ι × Port d)) (hK : ∀ n < M, (targets n).card ≤ K) :
    (∑ n ∈ Finset.range M, ∑ y ∈ targets n,
      ((propagateMass (L.kernel p))^[n] mass y) * freshTurn p y.2) ≤ M*K*C*p := by
  calc
    _ ≤ ∑ n ∈ Finset.range M, ∑ _ ∈ targets n, C*p := by
      refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun y _ => ?_
      exact mul_le_mul (L.propagateMass_kernel_iterate hp mass C hC hM n y) (fresh_turn_le hp y.2)
        ENNReal.toReal_nonneg hC
    _ ≤ ∑ _ ∈ Finset.range M, (K:ℝ)*(C*p) := by
      refine Finset.sum_le_sum fun n hn => ?_
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK n (Finset.mem_range.mp hn))
        (mul_nonneg hC hp.1)
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul,mul_assoc]

/-- The aggregate conditional error from a bounded list of preceding
straight queries scales linearly with that list, before conditioning on
the success or failure of any later comparison. -/
theorem straight_disagreement_budget {I : Type*} [Fintype I] (Q : Finset I)
    (p : ℝ) (hp : 0 ≤ p) (mass error : I → ℝ) (hM : ∀ i ∈ Q, mass i ≤ 1)
    (hE : ∀ i ∈ Q, 0 ≤ error i ∧ error i ≤ 2*p) :
    (∑ i ∈ Q, mass i * error i) ≤ 2*p*Q.card := by
  calc
    _ ≤ ∑ _ ∈ Q, 2*p := Finset.sum_le_sum fun i hi => by
      simpa only [one_mul] using mul_le_mul (hM i hi) (hE i hi).2 (hE i hi).1 zero_le_one
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul,mul_comm]

end LorentzMirror.Escape.RootLate
