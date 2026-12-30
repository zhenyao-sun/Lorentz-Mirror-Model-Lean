import LorentzMirror.Homogenization.FullHarmonicWalk

open MeasureTheory Filter
open scoped Classical

namespace LorentzMirror.Homogenization

variable {d : ℕ}

def chartAbsorbs (A : PortWalkChart d) (a : PhysicalDart d) : Prop :=
  ∀ᵐ coins ∂walkCoinLaw d, ∃ (m : ℕ) (t : State d), A.headAt a coins m = .inr t

private theorem unitChartExitPayoff (A : PortWalkChart d) (a : PhysicalDart d)
    (coins : ℕ → PortCoin d) :
    chartExitPayoff A a (fun _ => 1) coins =
      if ∃ m t, A.headAt a coins m = .inr t then 1 else 0 := by
  split_ifs with h
  · obtain ⟨m,t,he⟩ := h
    have hh := chartExitPrefix_eq_of_absorbed A a (fun _ => 1) m coins (by rw [he]; rfl)
    rw [← hh,chartExitPrefix,he]
    rfl
  · rw [chartExitPayoff,dite_eq_right h]

private theorem unitChartWalkMean_re_eq_one_iff (A : PortWalkChart d) (a : PhysicalDart d) :
    (chartWalkMean A a (fun _ => 1)).re = 1 ↔ chartAbsorbs A a := by
  let μ := walkCoinLaw d
  let _ : IsProbabilityMeasure μ := walkCoinLaw_probability d
  let g (coins : ℕ → PortCoin d) := chartExitPayoff A a (fun _ => 1) coins
  have hm : Measurable g := measurable_chartExitPayoff A a _
  have hi : Integrable g μ := Integrable.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ (chartExitPayoff_norm_le A a _ (by norm_num) (fun _ => by simp)))
  have hnonneg (coins : ℕ → PortCoin d) : 0 ≤ 1 - (g coins).re := by
    dsimp [g]
    rw [unitChartExitPayoff]
    split <;> norm_num
  have hl (coins : ℕ → PortCoin d) :
      1 - (g coins).re = 0 ↔ ∃ m t, A.headAt a coins m = .inr t := by
    dsimp [g]
    rw [unitChartExitPayoff]
    split <;> simp_all
  change (∫ coins, g coins ∂μ).re = 1 ↔ _
  have hir : (∫ coins, (g coins).re ∂μ) = (∫ coins, g coins ∂μ).re := integral_re hi
  rw [← hir]
  have he : (∫ coins, 1 - (g coins).re ∂μ) = 1 - ∫ coins, (g coins).re ∂μ := by
    have hg : Integrable (fun coins => (g coins).re) μ := hi.re
    rw [integral_sub (integrable_const (1 : ℝ)) hg]
    simp
  rw [eq_comm,← sub_eq_zero,← he,integral_eq_zero_iff_of_nonneg hnonneg ((integrable_const _).sub hi.re)]
  exact ⟨fun hp => hp.mono fun coins hc => (hl coins).mp hc,
    fun hp => hp.mono fun coins hc => (hl coins).mpr hc⟩

/-- Absorption propagates through each allowed next named head.
A single chronological coin choice has positive mass, and averaging
the unit-payoff solution forbids positive nonabsorption there. -/
theorem chartAbsorbs_nextHead (A : PortWalkChart d) (a : PhysicalDart d)
    (ha : chartAbsorbs A a) (c : PortCoin d) : chartAbsorbs A (A.nextHead a c) := by
  let v (q : PhysicalDart d) : ℝ := (chartWalkMean A q (fun _ => 1)).re
  have hv (q : PhysicalDart d) : v q ≤ 1 :=
    (Complex.re_le_norm _).trans (norm_chartWalkMean_le _ _ _ (by norm_num) (fun _ => by simp))
  have hstep := congrArg Complex.re (chartWalkMean_first_step A a (fun _ => 1) (R := 1)
    (by norm_num) (fun _ => by simp))
  simp only [Complex.div_natCast_re,Complex.re_sum] at hstep
  change v a = (∑ j : PortCoin d, v (A.nextHead a j)) / _ at hstep
  have h₁ : v a = 1 := (unitChartWalkMean_re_eq_one_iff A a).mpr ha
  have hcard : (Fintype.card (PortCoin d) : ℝ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    change Fintype.card (Fin ((2*d).factorial)) ≠ 0
    rw [Fintype.card_fin]
    exact Nat.factorial_ne_zero _
  have hsum : (∑ j : PortCoin d, (1 - v (A.nextHead a j))) = 0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    rw [h₁,eq_div_iff hcard,one_mul] at hstep
    exact sub_eq_zero.mpr hstep
  have hc : 1 - v (A.nextHead a c) = 0 := by
    apply le_antisymm _ (sub_nonneg.mpr (hv _))
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => sub_nonneg.mpr (hv _)) (Finset.mem_univ c)
  exact (unitChartWalkMean_re_eq_one_iff A (A.nextHead a c)).mp (sub_eq_zero.mp hc).symm

theorem chartAbsorbs_headAt (A : PortWalkChart d) (a : PhysicalDart d)
    (ha : chartAbsorbs A a) (coins : ℕ → PortCoin d) (m : ℕ) :
    chartAbsorbs A (A.headAt a coins m) := by
  induction m with
  | zero => exact ha
  | succ m ih => exact chartAbsorbs_nextHead A _ ih _

/-- At a live site the incoming port has no effect on absorption
of the outgoing walk. -/
theorem chartAbsorbs_congr_incoming (A : PortWalkChart d) (x : Site d) (p q : Port d)
    (h : (A.outgoing x).Nonempty) :
    chartAbsorbs A (.inl (x,p)) ↔ chartAbsorbs A (.inl (x,q)) := by
  rw [← unitChartWalkMean_re_eq_one_iff,← unitChartWalkMean_re_eq_one_iff,
    chartWalkMean_congr_incoming A x p q (fun _ => 1) (R := 1) (by norm_num) (fun _ => by simp) h]

end LorentzMirror.Homogenization
