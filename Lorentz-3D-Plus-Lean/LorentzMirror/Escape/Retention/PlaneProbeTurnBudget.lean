import LorentzMirror.Escape.Retention.PlaneProbeKilledSelectionTail
import LorentzMirror.Escape.Retention.PlaneProbeSelectedMass

namespace LorentzMirror.Retention.ExteriorLinks

open scoped Classical BigOperators

variable {ι : Type*} [Fintype ι] {d : ℕ}
variable (L : ExteriorLinks ι d)

/-- Count transverse decisions in the actual word, relative to the
arrival velocity after each physical or exterior transition. -/
def wordTurnCount : List (Port d) → (ι × Port d) → ℕ
  | [], _ => 0
  | b :: w, x => (if b.1 ≠ x.2.1 then 1 else 0) +
    (L.move (x.1,b)).elim 0 (fun y => wordTurnCount w (y.1,y.2.opposite))

private theorem freshTurnGrowth_sum (p : ℝ) (a : Port d) :
    (∑ b : Port d, freshScatter p a.opposite b * (if b.1 ≠ a.1 then 2 else (1 : ℝ))) =
      1+freshTransverseProb d p := by
  have he (b : Port d) :
      freshScatter p a.opposite b * (if b.1 ≠ a.1 then 2 else (1 : ℝ)) =
        2*freshScatter p a.opposite b -
          (if b = a then 1-freshTransverseProb d p else 0) := by
    by_cases hab : b = a
    · subst b
      simp [freshScatter_forward_eq_flight]
      ring
    · by_cases haxis : b.1 = a.1
      · simp [freshScatter_forward_eq_flight,hab,haxis]
      · simp [hab,haxis,mul_comm]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,freshScatter_row_sum]
  simp
  ring

private theorem wordPayoff_turn_moment_le {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (R : ℕ) (x : ι × Port d) :
    (∑ w : ProbeWords d R, L.wordPayoff p (fun _ => 1) w.ports x *
      (2 : ℝ)^(L.wordTurnCount w.ports x)) ≤ (1+freshTransverseProb d p)^R := by
  let t := freshTransverseProb d p
  have ht : 0 ≤ t := (PlaneProbeSchedule.transverseProb_mem hd hp).1
  induction R generalizing x with
  | zero =>
      simp only [ProbeWords.ports,wordPayoff,wordTurnCount,pow_zero,mul_one]
      change (∑ _ : Unit, (1 : ℝ)) ≤ 1
      simp
  | succ R ih =>
      change (∑ s : Port d × ProbeWords d R, L.wordPayoff p (fun _ => 1)
        (s.1 :: s.2.ports) x * (2 : ℝ)^(L.wordTurnCount (s.1 :: s.2.ports) x)) ≤ _
      rw [Fintype.sum_prod_type]
      have hrow (b : Port d) :
          (∑ w : ProbeWords d R, L.wordPayoff p (fun _ => 1) (b :: w.ports) x *
              (2 : ℝ)^(L.wordTurnCount (b :: w.ports) x)) ≤
            (freshScatter p x.2.opposite b * (if b.1 ≠ x.2.1 then 2 else (1 : ℝ))) *
              (1+t)^R := by
        have hnonneg : 0 ≤ freshScatter p x.2.opposite b * (if b.1 ≠ x.2.1 then 2 else (1 : ℝ)) :=
          mul_nonneg (freshScatter_nonneg hp _ _) (by split <;> norm_num)
        cases hm : L.move (x.1,b) with
        | none =>
            simp only [wordPayoff,hm,Option.elim_none,mul_zero,zero_mul,Finset.sum_const_zero]
            exact mul_nonneg hnonneg (pow_nonneg (by linarith) _)
        | some y =>
            have he (w : ProbeWords d R) :
                L.wordPayoff p (fun _ => 1) (b :: w.ports) x *
                  (2 : ℝ)^(L.wordTurnCount (b :: w.ports) x) =
                (freshScatter p x.2.opposite b * (if b.1 ≠ x.2.1 then 2 else (1 : ℝ))) *
                  (L.wordPayoff p (fun _ => 1) w.ports (y.1,y.2.opposite) *
                    (2 : ℝ)^(L.wordTurnCount w.ports (y.1,y.2.opposite))) := by
              by_cases h : b.1 ≠ x.2.1 <;>
                simp [wordPayoff,wordTurnCount,hm,h,pow_add] <;> ring
            simp_rw [he,← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (ih (y.1,y.2.opposite)) hnonneg
      refine (Finset.sum_le_sum fun b _ => hrow b).trans_eq ?_
      rw [← Finset.sum_mul,freshTurnGrowth_sum,pow_succ']

/-- Excessive transverse turns in surviving killed paths have
exponentially small mass even with links that change the arrival
velocity. The estimate has no conditioning on survival. -/
theorem wordPayoff_excessive_turns_le {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (F R : ℕ) (x : ι × Port d) :
    (∑ w : ProbeWords d R, if F ≤ L.wordTurnCount w.ports x then
      L.wordPayoff p (fun _ => 1) w.ports x else 0) ≤
      Real.exp (freshTransverseProb d p*(R : ℝ))/(2 : ℝ)^F := by
  have htwo : 0 < (2 : ℝ)^F := by positivity
  apply (le_div_iff₀ htwo).mpr
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum
    (g := fun w : ProbeWords d R => L.wordPayoff p (fun _ => 1) w.ports x *
      (2 : ℝ)^(L.wordTurnCount w.ports x)) fun w _ => ?_).trans
    ((L.wordPayoff_turn_moment_le hd hp R x).trans ?_)
  · have h0 := L.wordPayoff_nonneg hp (fun _ => 1) (fun _ => zero_le_one) w.ports x
    by_cases h : F ≤ L.wordTurnCount w.ports x
    · rw [ite_eq_left h]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) h0
    · rw [ite_eq_right h,zero_mul]
      exact mul_nonneg h0 (by positivity)
  · let t := freshTransverseProb d p
    have ht : 0 ≤ t := (PlaneProbeSchedule.transverseProb_mem hd hp).1
    rw [mul_comm,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith : 0 ≤ 1+t) (by simpa only [add_comm] using Real.add_one_le_exp t) R

/-- Bound all deterministic prefix masses for an excessive transverse
turn count by the same terminal exponential estimate. -/
theorem wordPayoff_excessive_turn_prefix_sum_le {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (F R : ℕ) (x : ι × Port d) :
    (∑ n ∈ Finset.range R, ∑ w : ProbeWords d n, if F ≤ L.wordTurnCount w.ports x then
      L.wordPayoff p (fun _ => 1) w.ports x else 0) ≤
      (R : ℝ)*(Real.exp (freshTransverseProb d p*(R : ℝ))/(2 : ℝ)^F) := by
  have ht : 0 ≤ freshTransverseProb d p := (PlaneProbeSchedule.transverseProb_mem hd hp).1
  calc
    _ ≤ ∑ _ ∈ Finset.range R, Real.exp (freshTransverseProb d p*(R : ℝ))/(2 : ℝ)^F := by
      refine Finset.sum_le_sum fun n hn => (L.wordPayoff_excessive_turns_le hd hp F n x).trans ?_
      have hc : (n : ℝ) ≤ R := by exact_mod_cast (Finset.mem_range.mp hn).le
      exact div_le_div_of_nonneg_right (Real.exp_monotone (mul_le_mul_of_nonneg_left hc ht)) (by positivity)
    _ = _ := by simp [nsmul_eq_mul]

end LorentzMirror.Retention.ExteriorLinks
