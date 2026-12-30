import LorentzMirror.Homogenization.ClockTail
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Function.Floor

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical Topology ENNReal unitInterval

namespace LorentzMirror.Homogenization

/-- Quantile coupling of a geometric cut clock with an exponential
clock of rate `s`. The rounded clock counts the first cut itself. -/
noncomputable def exponentialCutSteps (s rate t : ℝ) : ℕ :=
  ⌈t / (-Real.log (1-rate) / s)⌉₊

theorem measurable_exponentialCutSteps (s rate : ℝ) : Measurable (exponentialCutSteps s rate) :=
  Nat.measurable_ceil.comp (measurable_id.div_const _)

private theorem expMeasure_Ioc_of_nonnegative {s a b : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    (expMeasure s).real (Ioc a b) = Real.exp (-(s*a)) - Real.exp (-(s*b)) := by
  letI := isProbabilityMeasure_expMeasure hs
  have he : Iic b \ Iic a = Ioc a b := by ext t; simp [and_comm]
  rw [← he,measureReal_sdiff (Iic_subset_Iic.mpr hab) measurableSet_Iic,
    ← cdf_eq_real, ← cdf_eq_real, cdf_expMeasure_eq hs, cdf_expMeasure_eq hs,
    ite_eq_left ha,ite_eq_left (ha.trans hab)]
  ring

theorem exponentialCutSteps_atom (s rate : ℝ) (hs : 0 < s) (hr : 0 < rate)
    (hr' : rate < 1) (m : ℕ) :
    ((expMeasure s).map (exponentialCutSteps s rate)) {m+1} =
      ENNReal.ofReal (1-rate)^m * ENNReal.ofReal rate := by
  letI := isProbabilityMeasure_expMeasure hs
  let h := -Real.log (1-rate) / s
  have hh : 0 < h := div_pos (neg_pos.mpr (Real.log_neg (sub_pos.mpr hr') (sub_lt_self 1 hr))) hs
  have he : exponentialCutSteps s rate ⁻¹' {m+1} = Ioc ((m:ℝ)*h) (((m:ℝ)+1)*h) := by
    ext t
    change ⌈t / h⌉₊ = m+1 ↔ (m:ℝ)*h < t ∧ t ≤ ((m:ℝ)+1)*h
    constructor
    · intro ht
      have ht₁ : m < ⌈t / h⌉₊ := by omega
      have ht₂ : ⌈t / h⌉₊ ≤ m+1 := ht.le
      exact ⟨(lt_div_iff₀ hh).mp (Nat.lt_ceil.mp ht₁),
        (div_le_iff₀ hh).mp (by simpa using Nat.ceil_le.mp ht₂)⟩
    · rintro ⟨ht₁,ht₂⟩
      have hl := Nat.lt_ceil.mpr ((lt_div_iff₀ hh).mpr ht₁)
      have hu : ⌈t / h⌉₊ ≤ m+1 := Nat.ceil_le.mpr (by
        push_cast
        exact (div_le_iff₀ hh).mpr ht₂)
      omega
  rw [Measure.map_apply (measurable_exponentialCutSteps s rate) (measurableSet_singleton _),he]
  have exp_h (n : ℕ) : Real.exp (-(s * ((n:ℝ)*h))) = (1-rate)^n := by
    have hz : -(s * ((n:ℝ)*h)) = (n:ℝ) * Real.log (1-rate) := by
      dsimp [h]
      field_simp
    rw [hz,Real.exp_nat_mul,Real.exp_log (sub_pos.mpr hr')]
  have hm := expMeasure_Ioc_of_nonnegative hs (mul_nonneg (Nat.cast_nonneg m) hh.le)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hh.le)
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  change ENNReal.ofReal ((expMeasure s).real _) = _
  rw [hm,exp_h m,show (m:ℝ)+1 = ((m+1:ℕ):ℝ) by push_cast; rfl,exp_h (m+1),pow_succ]
  rw [← ENNReal.ofReal_pow (sub_nonneg.mpr hr'.le), ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hr'.le) m)]
  congr 1
  ring

theorem exponentialCutSteps_zero (s rate : ℝ) (hs : 0 < s) (hr : 0 < rate)
    (hr' : rate < 1) :
    ((expMeasure s).map (exponentialCutSteps s rate)) {0} = 0 := by
  letI := isProbabilityMeasure_expMeasure hs
  let h := -Real.log (1-rate) / s
  have hh : 0 < h := div_pos (neg_pos.mpr (Real.log_neg (sub_pos.mpr hr') (sub_lt_self 1 hr))) hs
  have he : exponentialCutSteps s rate ⁻¹' {0} = Iic 0 := by
    ext t
    change ⌈t/h⌉₊ = 0 ↔ t ≤ 0
    rw [← Nat.le_zero, Nat.ceil_le,Nat.cast_zero,div_le_iff₀ hh,zero_mul]
  rw [Measure.map_apply (measurable_exponentialCutSteps s rate) (measurableSet_singleton _),he]
  have hc : (expMeasure s).real (Iic 0) = 0 := by
    rw [← cdf_eq_real, cdf_expMeasure_eq hs]
    simp
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  change ENNReal.ofReal ((expMeasure s).real (Iic 0)) = 0
  rw [hc, ENNReal.ofReal_zero]

/-- For all sufficiently large discrete scales this is exactly
`s/N`. Its early values keep a genuine cut law at every index. -/
noncomputable def physicalWindowRate (s : ℝ) (N : ℕ) : I :=
  if h : 0 < s / (N:ℝ) ∧ s / (N:ℝ) < 1 then ⟨s / N,h.1.le,h.2.le⟩
  else ⟨1/2,by norm_num,by norm_num⟩

theorem physicalWindowRate_pos (s : ℝ) (N : ℕ) : 0 < (physicalWindowRate s N : ℝ) := by
  unfold physicalWindowRate
  split_ifs with h
  · exact h.1
  · norm_num

theorem physicalWindowRate_lt_one (s : ℝ) (N : ℕ) : (physicalWindowRate s N : ℝ) < 1 := by
  unfold physicalWindowRate
  split_ifs with h
  · exact h.2
  · norm_num

theorem physicalWindowRate_eventually_eq (s : ℝ) (hs : 0 < s) :
    ∀ᶠ N in atTop, (physicalWindowRate s N : ℝ) = s / (N:ℝ) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop s)] with N hN
  unfold physicalWindowRate
  rw [dite_eq_left ⟨div_pos hs (hs.trans hN), (div_lt_one (hs.trans hN)).mpr hN⟩]

/-- The rescaled positive clock converges pointwise under the
exponential coupling. This controls the clock jointly with any
independent frozen sample without a moment assumption. -/
theorem exponentialCutSteps_tendsto (s : ℝ) (hs : 0 < s) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ => (exponentialCutSteps s (physicalWindowRate s N) t : ℝ) / N)
      atTop (𝓝 t) := by
  let h (N : ℕ) := -Real.log (1-(physicalWindowRate s N : ℝ)) / s
  have hh N : 0 < h N := div_pos (neg_pos.mpr (Real.log_neg
    (sub_pos.mpr (physicalWindowRate_lt_one s N)) (sub_lt_self 1 (physicalWindowRate_pos s N)))) hs
  have hrate : Tendsto (fun N : ℕ => (N : ℝ) * (-s / (N : ℝ))) atTop (𝓝 (-s)) := by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with N hN
    exact mul_div_cancel₀ (-s) (by exact_mod_cast hN)
  have hlog := Real.tendsto_nat_mul_log_one_add_of_tendsto hrate
  have hd : Tendsto (fun N : ℕ => (N : ℝ) * h N) atTop (𝓝 1) := by
    have hz : (-(-s) / s : ℝ) = 1 := by simp [hs.ne']
    rw [← hz]
    apply (hlog.neg.div_const s).congr'
    filter_upwards [physicalWindowRate_eventually_eq s hs] with N hN
    simp [h,hN,neg_div,sub_eq_add_neg,mul_div_assoc]
  have hmain := (tendsto_const_nhds (x := t)).div hd (by norm_num : (1 : ℝ) ≠ 0)
  have hzero : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hupper := hmain.add hzero
  simp only [div_one,add_zero] at hmain hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain hupper
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hn : 0 < (N : ℝ) := by exact_mod_cast hN
    change t / ((N:ℝ) * h N) ≤ (⌈t / h N⌉₊ : ℝ) / N
    rw [mul_comm, ← div_div]
    exact div_le_div_of_nonneg_right (Nat.le_ceil _) hn.le
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hn : 0 < (N : ℝ) := by exact_mod_cast hN
    change (⌈t / h N⌉₊ : ℝ) / N ≤ t / ((N:ℝ) * h N) + 1 / N
    rw [mul_comm, ← div_div, ← add_div]
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg ht (hh N).le)).le hn.le

end LorentzMirror.Homogenization
