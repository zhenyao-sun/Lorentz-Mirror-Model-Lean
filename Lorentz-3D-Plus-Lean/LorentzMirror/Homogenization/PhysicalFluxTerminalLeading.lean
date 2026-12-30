import LorentzMirror.Homogenization.PhysicalFluxHessianEnvelope

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The actual terminal-source displacement contributes vanishing
L² energy at the original cut intensity, by the checked fourth
moment and the fact that only named cut sources can depart. -/
theorem rootedTerminalDeparture_secondMoment_le (L M K h p : ℝ) (rank : State d → ℕ)
    (rate : I) (a : State d) (i : Fin d) :
    (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inr a) i 2 z)
      ∂rootedSignedLaw b d p rate) ≤
      (ENNReal.ofReal (rate : ℝ))^(1/2 : ℝ) *
        (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inr a) i 4 z)
          ∂rootedSignedLaw b d p rate)^(1/2 : ℝ) := by
  let μ := rootedSignedLaw b d p rate
  let S := {z : RootedSignedSample b d | sampleCut z.1 (physicalBond a) = true}
  let J (z : RootedSignedSample b d) : ℝ≥0∞ := S.indicator (fun _ => 1) z
  let D (z : RootedSignedSample b d) := ENNReal.ofReal
    (rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inr a) i 1 z)
  have hS : MeasurableSet S := ((measurable_pi_apply _).comp (measurable_sampleCut.comp measurable_fst))
    (measurableSet_singleton true)
  have hJ : Measurable J := measurable_const.indicator hS
  have hD : Measurable D :=
    (measurable_rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inr a) i 1).ennreal_ofReal
  have hj (z : RootedSignedSample b d) : (J z)^2 = J z := by
    by_cases hz : z ∈ S <;> simp [J,Set.indicator_apply,hz]
  have hd (n : ℕ) (hn : n ≠ 0) (z : RootedSignedSample b d) :
      (D z)^n = ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inr a) i n z) := by
    unfold D rootedInfiniteFluxSlotMoment
    split
    · rw [pow_one,← ENNReal.ofReal_pow (abs_nonneg _)]
    · simp [hn]
  have he (z : RootedSignedSample b d) : J z * (D z)^2 =
      ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inr a) i 2 z) := by
    rw [hd 2 (by decide)]
    by_cases hz : rootedInfiniteArrowName (B := B) L M K h rank z (.inr a)
    · have hs : z ∈ S := (show rootedOutgoingCutSource rank a z from hz).1
      simp [J,Set.indicator_apply,hs]
    · simp [rootedInfiniteFluxSlotMoment,hz]
  have hmass : (∫⁻ z, J z ∂μ) = ENNReal.ofReal (rate : ℝ) := by
    rw [show (∫⁻ z, J z ∂μ) = μ S by
      rw [lintegral_indicator hS,lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter]]
    exact rootedSignedLaw_namedTerminal_mass p rate a
  have h := flux_current_times_displacement_sq_le μ J D hJ.aemeasurable hD.aemeasurable
  simpa only [he,hj,hd 4 (by decide),hmass] using h

/-- Named terminal departure displacements vanish in squared mean
at the original cut-rate limit with the fixed actual witness. -/
theorem rootedTerminalDeparture_secondMoment_tendsto_zero
    (L M K h p : ℝ) (rank : State d → ℕ)
    (rates : ℕ → I) (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (a : State d) (i : Fin d) (A : ℝ≥0∞) (hA : A ≠ ∞)
    (hb : ∀ n, (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank
      (.inr a) i 4 z) ∂rootedSignedLaw b d p (rates n)) ≤ A) :
    Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank
      (.inr a) i 2 z) ∂rootedSignedLaw b d p (rates n)) atTop (𝓝 0) := by
  have hr : Tendsto (fun n => ENNReal.ofReal (rates n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  have hh : Tendsto (fun n => (ENNReal.ofReal (rates n : ℝ))^(1/2 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] using
      (ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).continuousAt.tendsto.comp hr
  have hf : A^(1/2 : ℝ) ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hA).ne
  have ht : Tendsto (fun n => (ENNReal.ofReal (rates n : ℝ))^(1/2 : ℝ) * A^(1/2 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using ((ENNReal.continuous_mul_const hf).tendsto 0).comp hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le)
    (Eventually.of_forall fun n =>
      (rootedTerminalDeparture_secondMoment_le (B := B) L M K h p rank (rates n) a i).trans
        (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hb n) (by norm_num))))


end LorentzMirror.Homogenization
