module

public import Lorentz.ExposureClockFirst
import Mathlib.Probability.Independence.Integration

@[expose] public section

namespace Lorentz.Exposure

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- All potential centers are counted, including empty and rejected
nominations. Only the lifetime clocks matter for this count. -/
noncomputable def potentialCenterCount {ι : Type*} (window : Finset ι)
    (s : ℝ) (clocks : ι ⊕ ι → ℝ) : ℕ :=
  open Classical in (window.filter fun i ↦ Potential (fun j ↦ clocks (.inl j)) s i).card

theorem measurable_potentialCenterCount {ι : Type*} (window : Finset ι) (s : ℝ) :
    Measurable (potentialCenterCount window s) := by
  classical
  have he : potentialCenterCount window s = fun clocks : ι ⊕ ι → ℝ ↦
      ∑ i ∈ window, if s < clocks (Sum.inl i) then (1 : ℕ) else 0 := by
    funext clocks
    simp [potentialCenterCount, Potential]
    apply congrArg Finset.card
    exact Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [he]
  refine window.measurable_sum fun i _ ↦ ?_
  exact Measurable.ite (measurableSet_lt measurable_const
    (measurable_pi_apply (Sum.inl i : ι ⊕ ι))) measurable_const measurable_const

/-- A binomial exponential-moment bound under the actual clock law. This
applies to any finite window of centers without consulting physical
pairings or nominations. -/
theorem potentialCenterCount_tail {ι : Type*} [Fintype ι]
    (window : Finset ι) {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    clockLaw ι {clocks | k ≤ potentialCenterCount window s clocks} ≤
      (1 + ENNReal.ofReal (Real.exp (-s))) ^ window.card / (2 : ℝ≥0∞) ^ k := by
  classical
  let G (x : ℝ) : ℝ≥0∞ := 1 + (Set.Ioi s).indicator (fun _ ↦ 1) x
  have hG : Measurable G := by
    have h1 : Measurable (fun _ : ℝ ↦ (1 : ℝ≥0∞)) := measurable_const
    exact h1.add (h1.indicator (measurableSet_Ioi (a := s)))
  let X (i : ι) (v : ι ⊕ ι → ℝ) := G (v (.inl i))
  have hX (i : ι) : Measurable (X i) := hG.comp (measurable_pi_apply (Sum.inl i : ι ⊕ ι))
  let _ : ∀ j : ι ⊕ ι, IsProbabilityMeasure (expMeasure (exposureClockRate j)) :=
    fun j ↦ isProbabilityMeasure_expMeasure (by cases j <;> norm_num [exposureClockRate])
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hindep : iIndepFun X (clockLaw ι) :=
    (iIndepFun_pi (X := fun _ : ι ⊕ ι ↦ G) (fun _ ↦ hG.aemeasurable)).precomp Sum.inl_injective
  have htail : expMeasure 1 (Set.Ioi s) = ENNReal.ofReal (Real.exp (-s)) := by
    have h := expMeasure_tail (by norm_num : (0 : ℝ) < 1) hs
    rw [one_mul] at h
    rw [← h, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hint (i : ι) : (∫⁻ v, X i v ∂clockLaw ι) = 1 + ENNReal.ofReal (Real.exp (-s)) := by
    have hm : (clockLaw ι).map (Function.eval (.inl i)) = expMeasure 1 := by
      exact (measurePreserving_eval (fun j : ι ⊕ ι ↦ expMeasure (exposureClockRate j))
        (Sum.inl i : ι ⊕ ι)).map_eq
    change (∫⁻ v, G ((Function.eval (.inl i)) v) ∂clockLaw ι) = _
    rw [← lintegral_map hG (measurable_pi_apply (Sum.inl i : ι ⊕ ι)), hm]
    simp [G, lintegral_add_left, htail]
  have heq (v : ι ⊕ ι → ℝ) : (∏ i ∈ window, X i v) =
      (2 : ℝ≥0∞) ^ potentialCenterCount window s v := by
    have hval (i : ι) : X i v = if Potential (fun j ↦ v (.inl j)) s i then 2 else 1 := by
      by_cases h : s < v (.inl i) <;> simp [X, G, Potential, h, ← one_add_one_eq_two]
    simp_rw [hval]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rfl
  have hmeas : Measurable (fun v ↦ ∏ i ∈ window, X i v) :=
    window.measurable_prod fun i _ ↦ hX i
  have hdom : {v | k ≤ potentialCenterCount window s v} ⊆
      {v | (2 : ℝ≥0∞) ^ k ≤ ∏ i ∈ window, X i v} := by
    intro v hv
    rw [Set.mem_ofPred_eq, heq]
    exact pow_le_pow_right' (by norm_num : (1 : ℝ≥0∞) ≤ 2) hv
  refine (measure_mono hdom).trans ?_
  refine (meas_ge_le_lintegral_div hmeas.aemeasurable (by simp) (by simp)).trans_eq ?_
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun window X hindep hX]
  simp only [hint, Finset.prod_const]

theorem finiteExposureLaw_potentialCenterCount_tail {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1)
    (window : Finset ι) {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    finiteExposureLaw sites exterior tile q hq c hcap
      {outcome | k ≤ potentialCenterCount window s outcome.2.2} ≤
      (1 + ENNReal.ofReal (Real.exp (-s))) ^ window.card / (2 : ℝ≥0∞) ^ k := by
  let E := {v : ι ⊕ ι → ℝ | k ≤ potentialCenterCount window s v}
  have hE : MeasurableSet E :=
    measurableSet_le measurable_const (measurable_potentialCenterCount window s)
  have hmap : Measurable (fun a : ExposureOutcome ι sites ↦ a.2.2) :=
    measurable_snd.comp measurable_snd
  change finiteExposureLaw sites exterior tile q hq c hcap
    ((fun a : ExposureOutcome ι sites ↦ a.2.2) ⁻¹' E) ≤ _
  rw [← Measure.map_apply hmap hE, finiteExposureLaw_clock_marginal]
  exact potentialCenterCount_tail window hs k

/-- Translate the binomial bound into exponential form in terms of the
expected number of surviving centers. -/
theorem potentialCenterCount_tail_bound (n k : ℕ) (s : ℝ) :
    (1 + ENNReal.ofReal (Real.exp (-s))) ^ n / (2 : ℝ≥0∞) ^ k ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * Real.exp (-s) - (k : ℝ) * Real.log 2)) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hp : 0 ≤ (1 : ℝ) + Real.exp (-s) := by positivity
  calc
    _ = ENNReal.ofReal ((1 + Real.exp (-s)) ^ n / (2 : ℝ) ^ k) := by
      rw [ENNReal.ofReal_div_of_pos (pow_pos h2 _), ENNReal.ofReal_pow hp,
        ENNReal.ofReal_pow h2.le, ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le,
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal (Real.exp (Real.exp (-s)) ^ n / (2 : ℝ) ^ k) := by
      apply ENNReal.ofReal_le_ofReal
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hp
        (by simpa only [add_comm] using Real.add_one_le_exp (Real.exp (-s))) _) (pow_nonneg h2.le _)
    _ = _ := by rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log h2]

end Lorentz.Exposure
