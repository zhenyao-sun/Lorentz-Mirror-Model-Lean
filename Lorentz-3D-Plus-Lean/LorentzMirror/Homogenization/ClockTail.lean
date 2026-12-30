import LorentzMirror.Homogenization.TwoClocks
import LorentzMirror.Moments.Abel
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

open Filter
open scoped Topology

namespace LorentzMirror.Homogenization

/-- For a positive geometric clock, survival after `k` steps is exactly
the sum of the geometric masses starting at index `k`. -/
theorem clock_tail {rate : ℝ} (hpos : 0 < rate) (hle : rate ≤ 1) (k : ℕ) :
    (∑' n : ℕ, clockMass rate (k + n)) = (1 - rate) ^ k := by
  have he (n : ℕ) : clockMass rate (k + n) = (1 - rate) ^ k * clockMass rate n := by
    simp only [clockMass, pow_add]
    ring
  simp_rw [he]
  rw [tsum_mul_left, (clockMass_hasSum hpos hle).tsum_eq, mul_one]

/-- Tail mass at index `k` for the sum of two positive geometric clocks
at the same rate, starting from physical time `k + 2`. -/
theorem two_clock_tail {rate : ℝ} (hpos : 0 < rate) (hle : rate ≤ 1) (k : ℕ) :
    (∑' n : ℕ, Moments.geometricTraceWeight rate (k + n)) =
      (1 - rate) ^ k * (1 + (k : ℝ) * rate) := by
  have he (n : ℕ) : Moments.geometricTraceWeight rate (k + n) =
      (1 - rate) ^ k *
        (Moments.geometricTraceWeight rate n + ((k : ℝ) * rate) * clockMass rate n) := by
    simp only [Moments.geometricTraceWeight, clockMass, Nat.cast_add, pow_add]
    ring
  simp_rw [he]
  have h₁ := Moments.geometricTraceWeight_hasSum hpos hle
  have h₂ := clockMass_hasSum hpos hle
  rw [tsum_mul_left, Summable.tsum_add h₁.summable (h₂.summable.mul_left _),
    tsum_mul_left, h₁.tsum_eq, h₂.tsum_eq, mul_one]

/-- Exponential scaling of the first-clock survival, allowing any sequence
of integer cutoffs whose ratio to the physical scale tends to `t`. -/
theorem scaled_clock_tail {s t : ℝ} {k : ℕ → ℕ}
    (hk : Tendsto (fun N : ℕ => (k N : ℝ) / N) atTop (𝓝 t)) :
    Tendsto (fun N : ℕ => (1 - s / (N : ℝ)) ^ k N) atTop (𝓝 (Real.exp (-(s * t)))) := by
  have hconst : Tendsto (fun N : ℕ => (N : ℝ) * (-s / (N : ℝ))) atTop (𝓝 (-s)) := by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with N hN
    exact mul_div_cancel₀ (-s) (by exact_mod_cast hN)
  have hlog := Real.tendsto_nat_mul_log_one_add_of_tendsto hconst
  have hexp := (Real.continuous_exp.tendsto _).comp (hk.mul hlog)
  have hnonzero : ∀ᶠ N : ℕ in atTop, 0 < (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ))
  have hbase : ∀ᶠ N : ℕ in atTop, 0 < 1 - s / (N : ℝ) := by
    filter_upwards [hnonzero, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop s)] with N hN hNs
    exact sub_pos.mpr ((div_lt_one hN).mpr hNs)
  have he : -(s * t) = t * -s := by ring
  rw [he]
  refine hexp.congr' ?_
  filter_upwards [hnonzero, hbase] with N hN hB
  change Real.exp ((k N : ℝ) / (N : ℝ) * ((N : ℝ) * Real.log (1 + -s / (N : ℝ)))) = _
  rw [neg_div, ← sub_eq_add_neg]
  have hs : (k N : ℝ) / (N : ℝ) * ((N : ℝ) * Real.log (1 - s / (N : ℝ))) =
      (k N : ℝ) * Real.log (1 - s / (N : ℝ)) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hN.ne']
  rw [hs, Real.exp_nat_mul, Real.exp_log hB]

/-- The floor used when a clock is compared with a deterministic physical
time has the ratio required by the exponential scaling lemma. -/
theorem physical_clock_tail (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ => (1 - s / (N : ℝ)) ^ ⌊t * N⌋₊) atTop (𝓝 (Real.exp (-(s * t)))) :=
  scaled_clock_tail ((tendsto_nat_floor_mul_div_atTop ht).comp tendsto_natCast_atTop_atTop)


/-- The exact two-clock survival tends to the rate-`s` Gamma survival.
The cutoff index counts physical time from the first attainable sum, two. -/
theorem scaled_two_clock_tail {s t : ℝ} (hs : 0 < s) {k : ℕ → ℕ}
    (hk : Tendsto (fun N : ℕ => (k N : ℝ) / N) atTop (𝓝 t)) :
    Tendsto (fun N : ℕ => ∑' n : ℕ, Moments.geometricTraceWeight (s / N) (k N + n))
      atTop (𝓝 (Real.exp (-(s * t)) * (1 + s * t))) := by
  have hcoef : Tendsto (fun N : ℕ => 1 + (k N : ℝ) * (s / N)) atTop (𝓝 (1 + s * t)) := by
    apply (tendsto_const_nhds.add (hk.const_mul s)).congr
    intro N
    change 1 + s * ((k N : ℝ) / N) = _
    ring
  have hN : ∀ᶠ N : ℕ in atTop, s < (N : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop s)
  apply ((scaled_clock_tail (s := s) hk).mul hcoef).congr'
  filter_upwards [hN] with N h
  have hpos : 0 < (N : ℝ) := hs.trans h
  exact (two_clock_tail (div_pos hs hpos) ((div_le_one hpos).mpr h.le) (k N)).symm

end LorentzMirror.Homogenization
