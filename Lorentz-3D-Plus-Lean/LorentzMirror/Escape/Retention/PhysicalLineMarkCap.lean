import LorentzMirror.Escape.Coefficient.Marks
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory LorentzMirror.Escape.Coefficient
open scoped Classical BigOperators ENNReal

private theorem log_two_lower : (7/12:ℝ) ≤ Real.log 2 := by
  have h₁ := Real.one_sub_inv_le_log_of_pos (show 0 < (4/3:ℝ) by norm_num)
  have h₂ := Real.one_sub_inv_le_log_of_pos (show 0 < (3/2:ℝ) by norm_num)
  have h₃ : Real.log (4/3:ℝ) + Real.log (3/2:ℝ) = Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  norm_num at h₁ h₂
  linarith

/-- Under the original marked law a row of length at most B has more
than twice the full-row mean with probability at most exp(-pB/6).
The statement applies to every finite set of sites on the row. -/
theorem measure_physicalLineMarkCap_failure_le {d : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (sites : Finset (Site d)) (B : ℕ) (hs : sites.card ≤ B) :
    markedEnvironmentLaw d p {η | 2*p*B < ((sites.filter fun x => (η x).1).card:ℝ)} ≤
      ENNReal.ofReal (Real.exp (-p*B/6)) := by
  have hp0 : 0 ≤ p := hp.1
  let μ := markedEnvironmentLaw d p
  let E := {η : MarkedEnvironment d | 2*p*B < ((sites.filter fun x => (η x).1).card:ℝ)}
  let w (q : MarkedSite d) : ℝ≥0∞ := if q.1 then 2 else 1
  let F (η : MarkedEnvironment d) : ℝ≥0∞ := ∏ x ∈ sites, w (η x)
  have hw : Measurable w := Measurable.of_discrete
  have hf : Measurable F := Finset.measurable_prod _ (fun x _ => hw.comp (measurable_pi_apply x))
  have hW (η : MarkedEnvironment d) : F η =
      ENNReal.ofReal (Real.exp (((sites.filter fun x => (η x).1).card:ℝ)*Real.log 2)) := by
    simp only [F,w]
    rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const_one,mul_one,
      Real.exp_nat_mul,Real.exp_log (by norm_num),ENNReal.ofReal_pow (by norm_num)]
    norm_num
  have hI : (∫⁻ η, F η ∂μ) ≤ ENNReal.ofReal (Real.exp (p*(B:ℝ))) := by
    let Y (x : Site d) (η : MarkedEnvironment d) := w (η x)
    have hY : iIndepFun Y μ :=
      iIndepFun_infinitePi (P := fun _ : Site d => markedSiteLaw d p)
        (X := fun _ => w) (fun _ => hw)
    have hmeas (x : Site d) : Measurable (Y x) := hw.comp (measurable_pi_apply x)
    change (∫⁻ η, ∏ x ∈ sites, Y x η ∂μ) ≤ _
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun sites Y hY hmeas]
    have hx (x : Site d) : (∫⁻ η, Y x η ∂μ) = ENNReal.ofReal (1+p) := by
      change (∫⁻ η, w (η x) ∂μ) = _
      rw [← lintegral_map hw (measurable_pi_apply x),show μ.map (Function.eval x) = markedSiteLaw d p from
        Measure.infinitePi_map_eval (fun _ : Site d => markedSiteLaw d p) x]
      let T : Set (MarkedSite d) := {a | a.1 = true}
      have hT : MeasurableSet T := measurable_fst (measurableSet_singleton _)
      have he : w = fun a => 1 + T.indicator (fun _ => 1) a := by
        funext a
        rcases a with ⟨b,m⟩
        cases b <;> simp [w,T]
        norm_num
      rw [he,lintegral_add_left measurable_const,lintegral_indicator hT,lintegral_const,
        lintegral_const,Measure.restrict_apply_univ,measure_univ,mul_one,one_mul]
      rw [markedSiteLaw_mark d hp,ENNReal.ofReal_add zero_le_one hp.1,ENNReal.ofReal_one]
    simp_rw [hx]
    rw [Finset.prod_const,← ENNReal.ofReal_pow (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      (1+p)^sites.card ≤ (Real.exp p)^sites.card :=
        pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp p) _
      _ = Real.exp ((sites.card:ℝ)*p) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hc : (sites.card:ℝ) ≤ B := by exact_mod_cast hs
        simpa [mul_comm] using mul_le_mul_of_nonneg_right hc hp.1
  let c := ENNReal.ofReal (Real.exp (-(2*p*B)*Real.log 2))
  have hE : MeasurableSet E := by
    have hcount (η : MarkedEnvironment d) :
        ((sites.filter fun x => (η x).1).card:ℝ) =
          ∑ x ∈ sites, if (η x).1 then (1:ℝ) else 0 := by
      rw [Finset.sum_ite,Finset.sum_const_zero,add_zero]
      simp [Finset.sum_const]
    have hc : Measurable (fun η : MarkedEnvironment d => ((sites.filter fun x => (η x).1).card:ℝ)) := by
      simp_rw [hcount]
      refine Finset.measurable_sum _ fun x _ => ?_
      exact (Measurable.of_discrete : Measurable (fun m : MarkedSite d => if m.1 then (1:ℝ) else 0)).comp
        (measurable_pi_apply x)
    exact measurableSet_lt measurable_const hc
  have hm : μ E ≤ c * ∫⁻ η, F η ∂μ := by
    rw [← lintegral_const_mul _ hf,← Measure.restrict_apply_univ,
      ← mul_one (μ.restrict E Set.univ),mul_comm,← lintegral_const,← lintegral_indicator hE]
    refine lintegral_mono fun η => ?_
    by_cases hη : η ∈ E
    · rw [Set.indicator_of_mem hη,hW,← ENNReal.ofReal_one]
      unfold c
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.one_le_exp_iff.mpr
      change 2*p*B < ((sites.filter fun x => (η x).1).card:ℝ) at hη
      have h := mul_le_mul_of_nonneg_right hη.le (show 0 ≤ Real.log 2 by linarith [log_two_lower])
      linarith
    · simp [hη]
  have hi : c*(∫⁻ η, F η ∂μ) ≤ c*ENNReal.ofReal (Real.exp (p*(B:ℝ))) := by gcongr
  refine hm.trans (hi.trans ?_)
  unfold c
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have he := mul_le_mul_of_nonneg_right log_two_lower (show 0 ≤ p*(B:ℝ) by positivity)
  nlinarith only [he]

end LorentzMirror.Retention
