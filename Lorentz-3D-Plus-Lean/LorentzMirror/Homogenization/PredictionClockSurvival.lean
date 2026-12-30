import LorentzMirror.Homogenization.ClockExponentialCoupling

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical Topology ENNReal unitInterval

namespace LorentzMirror.Homogenization

/-- The past history mask includes the final incoming cut. Its tail
therefore starts at the preceding clock index. -/
theorem exponentialCutSteps_pastMask_real (s rate : ℝ) (hs : 0 < s) (hr : 0 < rate)
    (hr' : rate < 1) (n : ℕ) :
    ((expMeasure s).map (exponentialCutSteps s rate)).real (Ici n) = (1-rate)^(n-1) := by
  letI := isProbabilityMeasure_expMeasure hs
  let ν := (expMeasure s).map (exponentialCutSteps s rate)
  haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (measurable_exponentialCutSteps s rate).aemeasurable).mpr inferInstance
  cases n with
  | zero =>
    have he : Ici (0 : ℕ) = univ := by ext k; simp
    change ν.real (Ici 0) = _
    simp [he]
  | succ m =>
    let h := -Real.log (1-rate) / s
    have hh : 0 < h := div_pos (neg_pos.mpr (Real.log_neg (sub_pos.mpr hr') (sub_lt_self 1 hr))) hs
    have he : exponentialCutSteps s rate ⁻¹' Ici (m+1) = Ioi ((m:ℝ)*h) := by
      ext t
      change m+1 ≤ ⌈t/h⌉₊ ↔ (m:ℝ)*h < t
      rw [Nat.succ_le_iff,Nat.lt_ceil,lt_div_iff₀ hh]
    change (ν (Ici (m+1))).toReal = _
    rw [show ν (Ici (m+1)) = expMeasure s (Ioi ((m:ℝ)*h)) by
      rw [Measure.map_apply (measurable_exponentialCutSteps s rate) measurableSet_Ici,he]]
    change (expMeasure s).real (Ioi ((m:ℝ)*h)) = _
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, ← cdf_eq_real, cdf_expMeasure_eq hs,
      if_pos (mul_nonneg (Nat.cast_nonneg m) hh.le)]
    simp only [probReal_univ,Nat.add_sub_cancel]
    have hz : -(s * ((m:ℝ)*h)) = (m:ℝ)*Real.log (1-rate) := by dsimp [h]; field_simp
    rw [hz,Real.exp_nat_mul,Real.exp_log (sub_pos.mpr hr')]
    ring

/-- The actual mask probability stays nonzero at every fixed physical
history length in the kinetic clock limit. -/
theorem exponentialCutSteps_pastMask_tendsto (s : ℝ) (hs : 0 < s) (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun N : ℕ => ((expMeasure s).map (exponentialCutSteps s (physicalWindowRate s N))).real
        (Ici ⌊a*(N:ℝ)⌋₊)) atTop (𝓝 (Real.exp (-s*a))) := by
  let m (N : ℕ) := ⌊a*(N:ℝ)⌋₊-1
  have hm_hi (N : ℕ) : (m N : ℝ) ≤ a*(N:ℝ) := by
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  have hm_lo (N : ℕ) : a*(N:ℝ) ≤ (m N : ℝ)+2 := by
    have h := Nat.lt_floor_add_one (a*(N:ℝ))
    have hn : ⌊a*(N:ℝ)⌋₊ ≤ m N+1 := by dsimp [m]; omega
    have hn' : (⌊a*(N:ℝ)⌋₊ : ℝ) ≤ (m N : ℝ)+1 := by exact_mod_cast hn
    linarith
  have hminv : Tendsto (fun N : ℕ => (2 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun N : ℕ => (m N : ℝ) / N) atTop (𝓝 a) := by
    have hlow : Tendsto (fun N : ℕ => a-2/(N:ℝ)) atTop (𝓝 a) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := a)).sub hminv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
      have hNr : (0:ℝ) < N := by exact_mod_cast hN
      apply (le_div_iff₀ hNr).mpr
      calc
        _ = a*(N:ℝ)-2 := by field_simp
        _ ≤ _ := by linarith [hm_lo N]
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
      exact (div_le_iff₀ (by exact_mod_cast hN : 0 < (N:ℝ))).mpr (hm_hi N)
  have hrate : Tendsto (fun N : ℕ => (N : ℝ) * (-s / (N : ℝ))) atTop (𝓝 (-s)) := by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ne_atTop (0:ℕ)] with N hN
    exact mul_div_cancel₀ (-s) (by exact_mod_cast hN)
  have hlog := Real.tendsto_nat_mul_log_one_add_of_tendsto hrate
  have hl : Tendsto (fun N : ℕ => (N:ℝ)*Real.log (1-(physicalWindowRate s N : ℝ))) atTop (𝓝 (-s)) := by
    apply hlog.congr'
    filter_upwards [physicalWindowRate_eventually_eq s hs] with N hN
    simp [hN,neg_div,sub_eq_add_neg]
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp (hm.mul hl)
  rw [mul_comm a (-s)] at hexp
  apply hexp.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hNr : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [exponentialCutSteps_pastMask_real s _ hs (physicalWindowRate_pos s N) (physicalWindowRate_lt_one s N)]
  have hh : ((m N : ℝ) / N) * ((N:ℝ)*Real.log (1-(physicalWindowRate s N : ℝ))) =
      (m N : ℝ) * Real.log (1-(physicalWindowRate s N : ℝ)) := by field_simp
  simp only [Function.comp_apply]
  rw [hh,Real.exp_nat_mul,Real.exp_log (sub_pos.mpr (physicalWindowRate_lt_one s N))] <;> rfl

end LorentzMirror.Homogenization
