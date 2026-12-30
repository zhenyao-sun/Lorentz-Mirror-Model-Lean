import LorentzMirror.Escape.Retention.PlaneProbeScheduleNormalize

namespace LorentzMirror.Retention

open ExteriorLinks
open scoped Classical BigOperators

variable {d : ℕ}

private theorem freshTurnFactor_sum (hd : 2 ≤ d) (p : ℝ) (a : Port d) :
    (∑ b : Port d, freshScatter p a.opposite b * (if a = b then 1 else (1/2 : ℝ))) =
      1 - freshTransverseProb d p/2 := by
  have he (b : Port d) :
      freshScatter p a.opposite b * (if a = b then 1 else (1/2 : ℝ)) =
        (1/2 : ℝ) * freshScatter p a.opposite b +
          (if b = a then (1/2 : ℝ) * (1-freshTransverseProb d p) else 0) := by
    by_cases h : a = b
    · subst b
      simp [freshScatter_forward_eq_flight]
      ring
    · simp [h,Ne.symm h,mul_comm]
  simp_rw [he]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,freshScatter_row_sum]
  simp
  ring

private theorem turnMoment (hd : 2 ≤ d) (p : ℝ) (R : ℕ) (a : Port d) :
    (∑ w : ProbeWords d R, freeWordWeight p w.ports a *
      (1/2 : ℝ)^(parseProbeFlights a w.ports).2.length) =
      (1-freshTransverseProb d p/2)^R := by
  induction R generalizing a with
  | zero =>
      simp only [ProbeWords.ports,freeWordWeight,parseProbeFlights,List.length_nil,pow_zero,mul_one]
      change (∑ _ : Unit, (1 : ℝ)) = 1
      simp
  | succ R ih =>
      change (∑ s : Port d × ProbeWords d R,
        freeWordWeight p (s.1 :: s.2.ports) a *
          (1/2 : ℝ)^(parseProbeFlights a (s.1 :: s.2.ports)).2.length) = _
      rw [Fintype.sum_prod_type]
      have he (b : Port d) (w : ProbeWords d R) :
          freeWordWeight p (b :: w.ports) a *
            (1/2 : ℝ)^(parseProbeFlights a (b :: w.ports)).2.length =
          (freshScatter p a.opposite b * (if a = b then 1 else (1/2 : ℝ))) *
            (freeWordWeight p w.ports b * (1/2 : ℝ)^(parseProbeFlights b w.ports).2.length) := by
        by_cases h : a = b <;> simp [parseProbeFlights,freeWordWeight,h,pow_succ] <;> ring
      simp_rw [he,← Finset.mul_sum,ih,← Finset.sum_mul,freshTurnFactor_sum hd]
      rw [pow_succ']

/-- Actual unrestricted words that have yet to observe the final
required turn carry exponentially small mass at the fixed clock. -/
theorem decodeCompleteTurnPrefix_failure_mass_le {p : ℝ}
    (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1) (N R : ℕ) (a : Port d) :
    (∑ w : ProbeWords d R, if decodeCompleteTurnPrefix a w.ports N = none
      then freeWordWeight p w.ports a else 0) ≤
      (2 : ℝ)^N * Real.exp (-(freshTransverseProb d p*(R : ℝ))/2) := by
  let t := freshTransverseProb d p
  have ht := PlaneProbeSchedule.transverseProb_mem hd hp
  have hnonneg (w : List (Port d)) (b : Port d) : 0 ≤ freeWordWeight p w b := by
    induction w generalizing b with
    | nil => exact zero_le_one
    | cons v w ih => exact mul_nonneg (freshScatter_nonneg hp _ _) (ih _)
  let f := fun w : ProbeWords d R => freeWordWeight p w.ports a *
    (1/2 : ℝ)^(parseProbeFlights a w.ports).2.length
  have hw (w : ProbeWords d R) :
      (if decodeCompleteTurnPrefix a w.ports N = none then freeWordWeight p w.ports a else 0) ≤
        (2 : ℝ)^N * f w := by
    split
    · rename_i h
      have hlen : (parseProbeFlights a w.ports).2.length ≤ N := by
        unfold decodeCompleteTurnPrefix at h
        dsimp only at h
        split at h
        · contradiction
        · omega
      have hd : (1/2 : ℝ)^N ≤ (1/2 : ℝ)^(parseProbeFlights a w.ports).2.length :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hlen
      have hmul := mul_le_mul_of_nonneg_left hd (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N)
      rw [← mul_pow,show (2 : ℝ)*(1/2) = 1 by norm_num,one_pow] at hmul
      calc
        _ ≤ ((2 : ℝ)^N * (1/2 : ℝ)^(parseProbeFlights a w.ports).2.length) *
            freeWordWeight p w.ports a := by
              simpa only [one_mul] using mul_le_mul_of_nonneg_right hmul (hnonneg _ _)
        _ = _ := by unfold f; ring
    · exact mul_nonneg (by positivity) (mul_nonneg (hnonneg _ _) (by positivity))
  refine (Finset.sum_le_sum fun w _ => hw w).trans ?_
  rw [← Finset.mul_sum]
  have he : (∑ w, f w) = (1-t/2)^R := turnMoment hd p R a
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hbase : 0 ≤ 1-t/2 := by linarith [ht.2]
  have hdom : 1-t/2 ≤ Real.exp (-t/2) := by linarith [Real.add_one_le_exp (-t/2)]
  rw [show -(freshTransverseProb d p*(R : ℝ))/2 = (R : ℝ)*(-t/2) by unfold t; ring,
    Real.exp_nat_mul]
  exact pow_le_pow_left₀ hbase hdom R

end LorentzMirror.Retention
