import LorentzMirror.Escape.Retention.PlaneProbeFlights
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace LorentzMirror.Retention

open scoped Classical BigOperators

private theorem geom_prob_partial_sum_le_one (M : ℕ) {t : ℝ} (ht : t ∈ Set.Ioc 0 1) :
    (∑ i : Fin M, t*(1-t)^i.val) ≤ 1 := by
  rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range,mul_comm]
  have he := geom_sum_mul_of_le_one (show 1-t ≤ (1 : ℝ) by linarith [ht.1]) M
  rw [show 1-(1-t)=t by ring] at he
  exact he.le.trans (sub_le_self _ (pow_nonneg (sub_nonneg.mpr ht.2) _))

/-- The positive geometric clock for the first `a` flights, truncated
only to make the tuple sum finite. If the sum of the extra lengths
is at least `R`, its unnormalized mass is at most
`2^a * exp(-t R/2)`. -/
theorem freshFlight_clock_tail (a M R : ℕ) {t : ℝ} (ht : t ∈ Set.Ioc 0 1) :
    (∑ len ∈ Finset.univ.filter (fun len : Fin a → Fin M => R ≤ ∑ i, (len i).val),
      t^a*(1-t)^(∑ i, (len i).val)) ≤ (2 : ℝ)^a*Real.exp (-(t*R)/2) := by
  let C := (2 : ℝ)^a*Real.exp (-(t*R)/2)
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hhalf : 0 ≤ 1-t/2 := by linarith
  have ht2 : t/2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by positivity,by linarith⟩
  have hbase : 1-t ≤ (1-t/2)*Real.exp (-t/2) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t/2))
      (show 0 ≤ 1-t/2 by linarith)
    nlinarith only [h,sq_nonneg t]
  have hdom (len : Fin a → Fin M) (hR : R ≤ ∑ i, (len i).val) :
      t^a*(1-t)^(∑ i, (len i).val) ≤ C * ∏ i, (t/2)*(1-t/2)^(len i).val := by
    let n := ∑ i, (len i).val
    have he : (Real.exp (-t/2))^n ≤ Real.exp (-(t*R)/2) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_monotone
      have h : (R : ℝ) ≤ n := by exact_mod_cast hR
      nlinarith only [mul_le_mul_of_nonneg_left h ht0.le]
    have hpow := pow_le_pow_left₀ (sub_nonneg.mpr ht1) hbase n
    calc
      _ ≤ t^a*((1-t/2)*Real.exp (-t/2))^n :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ t^a*((1-t/2)^n*Real.exp (-(t*R)/2)) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
      _ = _ := by
        rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_pow_eq_pow_sum]
        unfold C
        change _ = (2:ℝ)^a * Real.exp (-(t*R)/2) * ((t/2)^a * (1-t/2)^n)
        rw [show t^a = (2:ℝ)^a*(t/2)^a by rw [← mul_pow]; ring]
        ring
  have hweights : (∑ len : Fin a → Fin M, ∏ i, (t/2)*(1-t/2)^(len i).val) ≤ 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin a) (j : Fin M) => (t/2)*(1-t/2)^j.val)]
    refine (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun j _ => by positivity)
      (fun _ _ => geom_prob_partial_sum_le_one M ht2)).trans_eq (by simp)
  calc
    _ ≤ ∑ len ∈ Finset.univ.filter (fun len : Fin a → Fin M => R ≤ ∑ i, (len i).val),
        C * ∏ i, (t/2)*(1-t/2)^(len i).val :=
      Finset.sum_le_sum fun len h => hdom len (Finset.mem_filter.mp h).2
    _ ≤ ∑ len : Fin a → Fin M, C * ∏ i, (t/2)*(1-t/2)^(len i).val :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by
        unfold C
        positivity
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      simpa using mul_le_mul_of_nonneg_left hweights (show 0 ≤ C by unfold C; positivity)

end LorentzMirror.Retention
