import LorentzMirror.Homogenization.RareRoot.TerminalSignIndependence
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory ProbabilityTheory Set
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ}

/-- On a frozen matching and cut sample, the centered true-exit
replacement in (33) has second moment at most a constant times the
number of observed physical cuts. The projection can be either real
or imaginary part. -/
theorem trueExitDoubleSourceResidual_window_sq_le
    (ω : Environment d) (cut : PhysicalBond d → Bool) (rank : State d → ℕ)
    (W : Finset (PhysicalBond d)) (a c e : PhysicalBond d → State d) (n m : PhysicalBond d → ℕ)
    (ha : ∀ r ∈ W, physicalBond (a r) = r)
    (hc : ∀ r ∈ W, terminalReadout ω (infiniteKept cut) (a r) = some (n r,c r))
    (he : ∀ r ∈ W, terminalReadout ω (infiniteKept cut) (reverseState (a r)) = some (m r,e r))
    (payoff : PhysicalBond d → PhysicalBond d → ℂ) (hf : ∀ r b, ‖payoff r b‖ ≤ 1)
    (ℓ : ℂ →L[ℝ] ℝ) (hℓ : ∀ v, ‖ℓ v‖ ≤ ‖v‖) :
    (∫ bits, (∑ r ∈ W, ℓ (trueExitDoubleSourceResidual rank (a r) (c r) (e r) (payoff r) bits))^2
      ∂commonSignLaw d) ≤ 576 * (W.card : ℝ) := by
  let μ := commonSignLaw d
  let _ : IsProbabilityMeasure μ := by unfold μ commonSignLaw; infer_instance
  let R (r : PhysicalBond d) := trueExitDoubleSourceResidual rank (a r) (c r) (e r) (payoff r)
  let X (r : PhysicalBond d) (bits : State d → Bool) := ℓ (R r bits)
  let keys (r : PhysicalBond d) := trueExitSignKeys rank (a r) (c r) (e r)
  have hR (r : PhysicalBond d) : Measurable (R r) :=
    trueExitDoubleSourceResidual_measurable rank (a r) (c r) (e r) (payoff r)
  have hRN (r) (bits) : ‖R r bits‖ ≤ 12 :=
    trueExitDoubleSourceResidual_norm_le rank (a r) (c r) (e r) (payoff r) (hf r) bits
  have hXN (r) (bits) : ‖X r bits‖ ≤ 12 := (hℓ _).trans (hRN r bits)
  have hLp (r) : MemLp (X r) 2 μ :=
    MemLp.of_bound (ℓ.continuous.measurable.comp (hR r)).aestronglyMeasurable
      12 (ae_of_all _ (hXN r))
  have hmean (r) (hr : r ∈ W) : (∫ bits, X r bits ∂μ) = 0 := by
    change (∫ bits, ℓ (R r bits) ∂μ) = 0
    rw [ℓ.integral_comp_comm (Integrable.of_bound (hR r).aestronglyMeasurable 12 (ae_of_all _ (hRN r)))]
    rw [show (∫ bits, R r bits ∂μ) = 0 from
      trueExitDoubleSourceResidual_integral ω cut rank (hc r hr) (he r hr) (payoff r),map_zero]
  have hcBound (r t : PhysicalBond d) (hr : r ∈ W) (ht : t ∈ W) :
      cov[X r, X t; μ] ≤ if Disjoint (keys r) (keys t) then (0 : ℝ) else 144 := by
    split
    · rename_i hdis
      have h := (trueExitDoubleSourceResidual_indepFun rank (a r) (c r) (e r)
        (a t) (c t) (e t) (payoff r) (payoff t) hdis).comp
        ℓ.continuous.measurable ℓ.continuous.measurable
      exact (h.covariance_eq_zero (hLp r) (hLp t)).le
    · rw [covariance_eq_sub (hLp r) (hLp t),hmean r hr,hmean t ht,zero_mul,sub_zero]
      calc
        _ ≤ ∫ _ : State d → Bool, (144 : ℝ) ∂μ := by
          apply integral_mono ((hLp r).integrable_mul (hLp t)) (integrable_const _)
          intro bits
          change X r bits * X t bits ≤ 144
          exact (le_abs_self _).trans (by
            rw [abs_mul]
            have he := mul_le_mul (hXN r bits) (hXN t bits) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 12)
            simpa only [Real.norm_eq_abs,show (12 : ℝ) * 12 = 144 by norm_num] using he)
        _ = 144 := by simp
  have hs (r : PhysicalBond d) (hr : r ∈ W) :
      (W.filter fun t => ¬ Disjoint (keys r) (keys t)).card ≤ 4 := by
    refine (Finset.card_le_card (t := W.filter fun b => ∃ k,
      cutUsesTerminalBit ω cut rank k (physicalBond (a r)) ∧ cutUsesTerminalBit ω cut rank k b)
      ?_).trans (cutUsesTerminalBit_dependency_card_le_four _ _ _ (hc r hr) (he r hr) W)
    intro t ht
    obtain ⟨ht,hmeet⟩ := Finset.mem_filter.mp ht
    obtain ⟨k,hkr,hkt⟩ := Finset.not_disjoint_iff.mp hmeet
    have h₁ := (cutUsesTerminalBit_eq_two_keys ω cut rank (hc r hr) (he r hr) k).mpr
      (by simpa [keys,trueExitSignKeys] using hkr)
    have h₂ := (cutUsesTerminalBit_eq_two_keys ω cut rank (hc t ht) (he t ht) k).mpr
      (by simpa [keys,trueExitSignKeys] using hkt)
    exact Finset.mem_filter.mpr ⟨ht,k,h₁,ha t ht ▸ h₂⟩
  have hsum : MemLp (fun bits => ∑ r ∈ W, X r bits) 2 μ :=
    memLp_finsetSum _ fun r _ => hLp r
  have hm : (∫ bits, ∑ r ∈ W, X r bits ∂μ) = 0 := by
    rw [integral_finsetSum _ fun r _ => (hLp r).integrable (by norm_num)]
    exact Finset.sum_eq_zero hmean
  change (∫ bits, (∑ r ∈ W, X r bits)^2 ∂μ) ≤ _
  rw [← show Var[fun bits => ∑ r ∈ W, X r bits; μ] =
      (∫ bits, (∑ r ∈ W, X r bits)^2 ∂μ) by
      rw [variance_eq_integral hsum.aemeasurable,hm]; simp only [sub_zero],
    variance_fun_sum' (fun r _ => hLp r)]
  calc
    _ ≤ ∑ r ∈ W, ∑ t ∈ W, if Disjoint (keys r) (keys t) then (0 : ℝ) else 144 :=
      Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun t ht => hcBound r t hr ht
    _ ≤ ∑ _ ∈ W, (576 : ℝ) := by
      apply Finset.sum_le_sum
      intro r hr
      have hfilter : (∑ t ∈ W, if Disjoint (keys r) (keys t) then (0 : ℝ) else 144) =
          ∑ t ∈ W.filter (fun t => ¬ Disjoint (keys r) (keys t)), (144 : ℝ) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun t _ => by split <;> simp_all
      rw [hfilter,Finset.sum_const,nsmul_eq_mul]
      have hh : ((W.filter fun t => ¬ Disjoint (keys r) (keys t)).card : ℝ) ≤ 4 := by
        exact_mod_cast hs r hr
      linarith
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

end LorentzMirror.Homogenization
