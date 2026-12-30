import LorentzMirror.Homogenization.PalmTrace
import Mathlib.MeasureTheory.Function.L2Space

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology unitInterval ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

noncomputable def circuitExtraRate (p : ℝ) (a : State d) (r : ℝ) : ℝ :=
  ∫ ω, 1 - (1 - r) ^ (circuitLength a ω - 1)
    ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω a})

theorem circuitExtraRate_tendsto_zero (p : ℝ) (a : State d) :
    Tendsto (circuitExtraRate p a) (𝓝[>] 0) (𝓝 0) :=
  physical_circuit_contamination_tendsto_zero p a

private theorem spatialPortEnergy_memLp_two (p : ℝ) (rate : I)
    (hr : 0 < (rate : ℝ)) (i : Fin d) (v : Port d) :
    MemLp (infiniteCoordinateAt i 0 v) 2 (cutSampleLaw d p rate) := by
  let a : State d := reverseState (0, v)
  refine (memLp_two_iff_integrable_sq (measurable_infiniteCoordinateAt i 0 v).aestronglyMeasurable).mpr ?_
  refine (infiniteTerminalTime_integrable_pow p rate hr a 4).mono'
    ((measurable_infiniteCoordinateAt i 0 v).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  have hb := norm_readoutCoordinateEnergy_le i z.1 (infiniteKept z.2) a
  change ‖infiniteCoordinateAt i 0 v z ^ 2‖ ≤ _
  rw [norm_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) hb _

/-- The finite-circuit exponent in (17) follows from the 41/20 displacement
moment: after squaring, Hölder uses 41/40 and 41. The factor from the
positive cut rate cancels exactly against its negative moment power. -/
theorem physical_circuit_energy_holder (p : ℝ) (rate : I) (hr : 0 < (rate : ℝ))
    (i : Fin d) (v : Port d) {C : ℝ} (hC : 0 ≤ C)
    (hmoment : (∫ z, (infiniteCoordinateAt i 0 v z) ^ (41 / 40 : ℝ) ∂cutSampleLaw d p rate) ≤
      C * (rate : ℝ) ^ (-(1 / 40) : ℝ)) :
    (∫ z in separatedRootEvent (reverseState (0, v)) ∩
      {z | ¬ Nonreturning z.1 (reverseState (0, v))}, infiniteCoordinateAt i 0 v z
          ∂cutSampleLaw d p rate) ≤
      C ^ (40 / 41 : ℝ) * (circuitExtraRate p (reverseState (0, v)) (rate : ℝ)) ^ (1 / 41 : ℝ) := by
  let a := reverseState (0, v)
  let μ := cutSampleLaw d p rate
  let f := infiniteCoordinateAt i 0 v
  let S := separatedRootEvent a ∩ {z | ¬ Nonreturning z.1 a}
  let g := S.indicator (fun _ : CutSampleSpace d => (1 : ℝ))
  let ρ := circuitExtraRate p a (rate : ℝ)
  have hmS : MeasurableSet S := (measurableSet_separatedRootEvent a).inter
    (measurable_fst (measurableSet_nonreturning a).compl)
  have hpq : (41 / 40 : ℝ).HolderConjugate 41 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hf := (spatialPortEnergy_memLp_two p rate hr i v).mono_exponent
    (show ENNReal.ofReal (41 / 40 : ℝ) ≤ 2 from by norm_num)
  have hg : MemLp g (ENNReal.ofReal 41) μ :=
    memLp_indicator_const _ hmS.nullMeasurableSet _ (Or.inr (measure_ne_top _ _))
  have hfg := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all μ fun z => readoutCoordinateEnergy_nonneg _ _ _)
    (ae_of_all μ fun z => by by_cases h : z ∈ S <;> simp [g, h]) hf hg
  have hfgInt : (∫ z, f z * g z ∂μ) = ∫ z in S, f z ∂μ := by
    rw [← integral_indicator hmS]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    by_cases h : z ∈ S <;> simp [g, h]
  have hgInt : (∫ z, (g z) ^ (41 : ℝ) ∂μ) = (rate : ℝ) * ρ := by
    have he (z : CutSampleSpace d) : g z ^ (41 : ℝ) = g z := by
      by_cases h : z ∈ S <;> simp [g, h, Real.zero_rpow (by norm_num : (41 : ℝ) ≠ 0)]
    simp_rw [he]
    dsimp only [g]
    rw [integral_indicator hmS, setIntegral_const]
    simp only [smul_eq_mul, mul_one]
    exact (returning_separatedRoot_real p a rate : μ.real S = (rate : ℝ) * ρ)
  change (∫ z in S, f z ∂μ) ≤ C ^ (40 / 41 : ℝ) * ρ ^ (1 / 41 : ℝ)
  change (∫ z, f z * g z ∂μ) ≤
    (∫ z, f z ^ (41 / 40 : ℝ) ∂μ) ^ (1 / (41 / 40 : ℝ)) *
      (∫ z, g z ^ (41 : ℝ) ∂μ) ^ (1 / 41 : ℝ) at hfg
  rw [hfgInt, hgInt] at hfg
  norm_num at hfg ⊢
  have hρ : 0 ≤ ρ := by
    have ht : 0 ≤ μ.real S := ENNReal.toReal_nonneg
    rw [show μ.real S = (rate : ℝ) * ρ from returning_separatedRoot_real p a rate] at ht
    exact nonneg_of_mul_nonneg_right ht hr
  have hFn : 0 ≤ ∫ z, f z ^ (41 / 40 : ℝ) ∂μ :=
    integral_nonneg fun z => Real.rpow_nonneg (readoutCoordinateEnergy_nonneg _ _ _) _
  refine hfg.trans ?_
  calc
    _ ≤ (C * (rate : ℝ) ^ (-(1 / 40) : ℝ)) ^ (40 / 41 : ℝ) *
        ((rate : ℝ) * ρ) ^ (1 / 41 : ℝ) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hFn hmoment (by norm_num))
        (Real.rpow_nonneg (mul_nonneg hr.le hρ) _)
    _ = _ := by
      rw [Real.mul_rpow hC (Real.rpow_nonneg hr.le _), Real.mul_rpow hr.le hρ,
        ← Real.rpow_mul hr.le]
      have hcancel : (rate : ℝ) ^ (-(1 / 40 : ℝ) * (40 / 41 : ℝ)) *
          (rate : ℝ) ^ (1 / 41 : ℝ) = 1 := by
        rw [← Real.rpow_add hr]
        norm_num
      calc
        _ = C ^ (40 / 41 : ℝ) *
            (((rate : ℝ) ^ (-(1 / 40 : ℝ) * (40 / 41 : ℝ)) * (rate : ℝ) ^ (1 / 41 : ℝ)) *
              ρ ^ (1 / 41 : ℝ)) := by ac_rfl
        _ = _ := by rw [hcancel, one_mul]

/-- The actual finite-circuit Palm energy tends to zero once (M) provides
its uniform annealed displacement moment. The premise is on the true
infinite terminal energy, with the exponent inherited from (M). -/
theorem spatialPalmCircuitEnergy_tendsto_zero_of_moment {p C : ℝ}
    (hp : 0 ≤ p) (hC : 0 ≤ C) (i : Fin d)
    (hM : ∀ (rate : I), 0 < (rate : ℝ) → (rate : ℝ) ≤ p → ∀ v : Port d,
      (∫ z, (infiniteCoordinateAt i 0 v z) ^ (41 / 40 : ℝ) ∂cutSampleLaw d p rate) ≤
        C * (rate : ℝ) ^ (-(1 / 40) : ℝ))
    (hp₀ : 0 < p) :
    Tendsto (fun rate : ℝ =>
      spatialPalmCircuitEnergy p (Set.projIcc 0 1 zero_le_one rate) i)
      (𝓝[>] 0) (𝓝 0) := by
  let ρ (v : Port d) := circuitExtraRate p (reverseState (0, v))
  let U (r : ℝ) := (p / 2) * ∑ v : Port d, C ^ (40 / 41 : ℝ) * (ρ v r) ^ (1 / 41 : ℝ)
  have hρ (v : Port d) :
      Tendsto (fun r => (ρ v r) ^ (1 / 41 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuous_rpow_const (show 0 ≤ (1 / 41 : ℝ) by norm_num)).continuousAt (x := (0 : ℝ))
    have he := hc.tendsto.comp (circuitExtraRate_tendsto_zero p (reverseState (0, v)))
    rw [Real.zero_rpow (by norm_num : (1 / 41 : ℝ) ≠ 0)] at he
    exact he
  have hU : Tendsto U (𝓝[>] 0) (𝓝 0) := by
    simpa only [U, mul_zero, Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun v _ => (hρ v).const_mul (C ^ (40 / 41 : ℝ))).const_mul (p / 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · exact Eventually.of_forall fun r => mul_nonneg (div_nonneg hp (by norm_num))
      (Finset.sum_nonneg fun v _ => integral_nonneg fun z => readoutCoordinateEnergy_nonneg _ _ _)
  · have hp' : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ≤ p :=
      (eventually_le_nhds hp₀).filter_mono nhdsWithin_le_nhds
    have h1 : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ≤ 1 :=
      (eventually_le_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
    have h0 : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    filter_upwards [hp', h1, h0] with r hrp hr1 hr0
    let q : I := ⟨r, hr0.le, hr1⟩
    rw [Set.projIcc_of_mem (h := zero_le_one) (show r ∈ I from q.property)]
    rw [spatialPalmCircuitEnergy_on_separated]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hp (by norm_num))
    apply Finset.sum_le_sum
    intro v _
    exact physical_circuit_energy_holder p q hr0 i v hC (hM q hr0 hrp v)

end LorentzMirror.Homogenization
