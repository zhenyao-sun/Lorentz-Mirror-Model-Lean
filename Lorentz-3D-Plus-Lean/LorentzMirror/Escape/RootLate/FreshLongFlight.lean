import LorentzMirror.Escape.RootLate.FreshFlightCharge
import LorentzMirror.Escape.Retention.PlaneProbeFlights

open scoped BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Retention

variable {d : ℕ} {ι : Type*}

theorem freshStraight_upper {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1) (a : Port d) :
    freshScatter p a a.opposite ≤ 1 - p/2 := by
  have hh := freshScatter_forward_eq_flight p a.opposite a.opposite
  rw [Port.opposite_opposite,ite_eq_left rfl] at hh
  rw [hh,freshTransverseProb]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp' := hp.1
  have hden : 0 < 2*(d : ℝ)-1 := by linarith
  suffices p/2 ≤ p*(2*(d : ℝ)-2)/(2*(d : ℝ)-1) by linarith
  apply (le_div_iff₀ hden).mpr
  nlinarith [mul_nonneg hp' (sub_nonneg.mpr hd')]

/-- A killed fresh flight surviving k straight decisions has the
geometric upper bound, uniform over the exterior and the arrival. -/
theorem straightFlightMass_geometric (L : ExteriorLinks ι d) (s : ι × Port d)
    {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1) (k : ℕ) :
    straightFlightMass L s p k ≤ (1-p/2)^k := by
  have hq : 0 ≤ 1-p/2 := by linarith [hp.2]
  induction k with
  | zero => simp [straightFlightMass]
  | succ k ih =>
    rw [straightFlightMass,pow_succ]
    split
    next a _ _ _ =>
      exact mul_le_mul ih (freshStraight_upper hd hp a.2) (freshScatter_nonneg hp _ _)
        (pow_nonneg hq k)
    all_goals exact mul_nonneg (pow_nonneg hq k) hq

variable [Fintype ι]

theorem linkedKernel_row_le (L : ExteriorLinks ι d) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (x : ι × Port d) : ∑ y, L.kernel p x y ≤ 1 := by
  unfold ExteriorLinks.kernel
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum (g := freshScatter p x.2) fun b _ => ?_)
    (freshScatter_row_sum p x.2).le
  cases hm : L.move (x.1,b) with
  | none => simpa [hm] using freshScatter_nonneg hp x.2 b
  | some y => simp [hm]

theorem linkedFresh_total_le (L : ExteriorLinks ι d) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (mass : ι × Port d → ℝ) (hmass : ∀ x, 0 ≤ mass x) (n : ℕ) :
    (∀ x, 0 ≤ (propagateMass (L.kernel p))^[n] mass x) ∧
      (∑ x, (propagateMass (L.kernel p))^[n] mass x) ≤ ∑ x, mass x := by
  induction n with
  | zero => exact ⟨hmass,le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨fun x => Finset.sum_nonneg (fun y _ =>
      mul_nonneg (ih.1 y) (L.kernel_nonneg hp _ _)),?_⟩
    simp only [propagateMass]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact (Finset.sum_le_sum fun x _ =>
      mul_le_of_le_one_right (ih.1 x) (linkedKernel_row_le L hp x)).trans ih.2

/-- Charge all potential beginnings of a long straight flight using
the unnormalized fresh arrival law averaged over successful seeds. -/
theorem fresh_longFlight_charge (L : ExteriorLinks ι d)
    {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (mass : ι × Port d → ℝ) (hmass : ∀ x, 0 ≤ mass x) (M k : ℕ) :
    (∑ n ∈ Finset.range M, ∑ x,
      (propagateMass (L.kernel p))^[n] mass x * straightFlightMass L x p k) ≤
      M*(∑ x, mass x)*(1-p/2)^k := by
  have hq : 0 ≤ (1-p/2)^k := pow_nonneg (by linarith [hp.2]) _
  calc
    _ ≤ ∑ _ ∈ Finset.range M, (∑ x, mass x)*(1-p/2)^k := by
      apply Finset.sum_le_sum
      intro n _
      have h := linkedFresh_total_le L hp mass hmass n
      calc
        _ ≤ ∑ x, (propagateMass (L.kernel p))^[n] mass x * (1-p/2)^k :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (straightFlightMass_geometric L x hd hp k) (h.1 x)
        _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right h.2 hq
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul,mul_assoc]

end LorentzMirror.Escape.RootLate
