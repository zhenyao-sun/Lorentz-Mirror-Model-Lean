import LorentzMirror.Escape.Retention.PlaneProbeStraightBudget

namespace LorentzMirror.Retention

open ExteriorLinks PlaneProbeSchedule
open scoped Classical BigOperators

variable {d : ℕ}

private theorem pow_one_sub_le_exp {a : ℝ} (ha : a ≤ 1) (m : ℕ) :
    (1-a)^m ≤ Real.exp (-(a*(m : ℝ))) := by
  have h : 1-a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
  rw [show -(a*(m : ℝ)) = (m : ℝ)*(-a) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr ha) h _

/-- Exponential clock and axis failure for the actual selected free
word at the intended choice of number of complete flights. -/
theorem selectedProbeWord_failure_exp_le {p : ℝ}
    (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1) {k : ℕ} (desired : Fin (k+1) ↪ Fin d)
    (n R : ℕ) (a : Port d) (hclock : ((n+1 : ℕ) : ℝ) ≤ freshTransverseProb d p*(R : ℝ)/4) :
    (∑ w : ProbeWords d R, if ¬ selectedProbeWord a w.ports (n+1) desired
      then freeWordWeight p w.ports a else 0) ≤
      Real.exp (-(freshTransverseProb d p*(R : ℝ))/4) +
        ((k+1 : ℕ) : ℝ)*Real.exp (-((n : ℝ)/((d : ℝ)-1))) := by
  refine (selectedProbeWord_failure_mass_le hd hp desired n R a).trans (add_le_add ?_ ?_)
  · have htwo : (2 : ℝ) ≤ Real.exp 1 := by
      simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ)) htwo (n+1)
    refine (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_nat_mul,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [hclock]
  · have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h₀ : (1 : ℝ) ≤ d-1 := by linarith
    have h₁ : 1/((d : ℝ)-1) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by simpa using h₀)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    convert pow_one_sub_le_exp h₁ n using 2
    ring

/-- The actual summed overlong straight-run charge in exponential
form. -/
theorem ExteriorLinks.wordPayoff_long_straight_prefix_exp_le
    {ι : Type*} [Fintype ι] (L : ExteriorLinks ι d) {p : ℝ} (hd : 2 ≤ d)
    (hp : p ∈ Set.Icc 0 1) (len R : ℕ) (x : ι × Port d) :
    (∑ start ∈ Finset.range R, ∑ w : ProbeWords d (start+len),
      if L.wordStraightRun start len w.ports x then L.wordPayoff p (fun _ => 1) w.ports x else 0) ≤
      (R : ℝ)*Real.exp (-(freshTransverseProb d p*(len : ℝ))) :=
  (L.wordPayoff_long_straight_prefix_sum_le hd hp len R x).trans
    (mul_le_mul_of_nonneg_left (pow_one_sub_le_exp (transverseProb_mem hd hp).2 len) (by positivity))

/-- If the turn budget is at least four times the mean, the actual
summed excessive-turn prefix charge decays exponentially. -/
theorem ExteriorLinks.wordPayoff_excessive_turn_prefix_exp_le
    {ι : Type*} [Fintype ι] (L : ExteriorLinks ι d) {p : ℝ} (hd : 2 ≤ d)
    (hp : p ∈ Set.Icc 0 1) (F R : ℕ) (x : ι × Port d)
    (hF : 4*freshTransverseProb d p*(R : ℝ) ≤ F) :
    (∑ n ∈ Finset.range R, ∑ w : ProbeWords d n, if F ≤ L.wordTurnCount w.ports x then
      L.wordPayoff p (fun _ => 1) w.ports x else 0) ≤
      (R : ℝ)*Real.exp (-(freshTransverseProb d p*(R : ℝ))) := by
  refine (L.wordPayoff_excessive_turn_prefix_sum_le hd hp F R x).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hlog : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    linarith
  rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num),← Real.exp_nat_mul]
  rw [← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have H := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) F)
  nlinarith only [hF,H]

end LorentzMirror.Retention
