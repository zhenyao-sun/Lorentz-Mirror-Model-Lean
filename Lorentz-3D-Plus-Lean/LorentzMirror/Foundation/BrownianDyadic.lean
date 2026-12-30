import LorentzMirror.Foundation.BrownianSkeleton
import LorentzMirror.Foundation.GaussianMoments
import Mathlib.Data.Nat.Pairing
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace LorentzMirror

namespace BrownianDyadic

noncomputable def time (n j : ℕ) : ℝ≥0 := (j : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹

noncomputable def clock (i : ℕ) : ℝ≥0 := time (Nat.unpair i).1 (Nat.unpair i).2

noncomputable def law : Measure (ℕ → ℝ) := BrownianSkeleton.law clock

instance : IsProbabilityMeasure law := by
  unfold law
  infer_instance

def sample (x : ℕ → ℝ) (n j : ℕ) : ℝ := x (Nat.pair n j)

@[simp] theorem clock_pair (n j : ℕ) : clock (Nat.pair n j) = time n j := by
  simp [clock, Nat.unpair_pair]

theorem sample_eq_ae_of_time_eq {m i n j : ℕ} (h : time m i = time n j) :
    (fun x => sample x m i) =ᵐ[law] fun x => sample x n j := by
  have hmap := BrownianSkeleton.law_map_increment clock (Nat.pair m i) (Nat.pair n j)
  have hz : law.map (fun x => sample x m i - sample x n j) = Measure.dirac 0 := by
    simpa [law, sample, h, gaussianReal_zero_var] using hmap
  have hm : Measurable (fun x => sample x m i - sample x n j) :=
    (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hae : ∀ᵐ y ∂law.map (fun x => sample x m i - sample x n j), y = 0 := by
    rw [hz]
    simp
  filter_upwards [(ae_map_iff hm.aemeasurable (measurableSet_singleton 0)).1 hae] with x hx
  exact sub_eq_zero.mp hx

theorem time_double (n j : ℕ) : time (n + 1) (2 * j) = time n j := by
  simp only [time, Nat.cast_mul, Nat.cast_ofNat, pow_succ, mul_inv_rev]
  have h₂ : (2 : ℝ≥0) ≠ 0 := by norm_num
  calc
    2 * (j : ℝ≥0) * (2⁻¹ * (2 ^ n)⁻¹) =
        (2 * (2 : ℝ≥0)⁻¹) * ((j : ℝ≥0) * (2 ^ n)⁻¹) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel₀ h₂, one_mul]

theorem ae_consistent : ∀ᵐ x ∂law, ∀ n j : ℕ, sample x (n + 1) (2 * j) = sample x n j :=
  ae_all_iff.2 fun n => ae_all_iff.2 fun j => sample_eq_ae_of_time_eq (time_double n j)

theorem time_next (n j : ℕ) :
    time n (j + 1) = time n j + ((2 : ℝ≥0) ^ n)⁻¹ := by
  simp [time, add_mul]

theorem nndist_time_next (n j : ℕ) :
    nndist (time n (j + 1)) (time n j) = ((2 : ℝ≥0) ^ n)⁻¹ := by
  rw [time_next, NNReal.nndist_eq, add_tsub_cancel_left, tsub_eq_zero_of_le le_self_add]
  simp

noncomputable def increment (n j : ℕ) (x : ℕ → ℝ) : ℝ :=
  sample x n (j + 1) - sample x n j

theorem measurable_increment (n j : ℕ) : Measurable (increment n j) :=
  (measurable_pi_apply _).sub (measurable_pi_apply _)

theorem law_map_increment (n j : ℕ) :
    law.map (increment n j) = gaussianReal 0 (((2 : ℝ≥0) ^ n)⁻¹) := by
  change law.map (fun x => x (Nat.pair n (j + 1)) - x (Nat.pair n j)) = _
  simpa [law, increment, sample, nndist_time_next] using
    BrownianSkeleton.law_map_increment clock (Nat.pair n (j + 1)) (Nat.pair n j)

theorem lintegral_increment_fourth (n j : ℕ) :
    ∫⁻ x, ‖increment n j x‖ₑ ^ (4 : ℕ) ∂law =
      ((2 : ℝ≥0∞) ^ n)⁻¹ ^ 2 * gaussianFourth := by
  rw [← lintegral_map (f := fun y : ℝ => ‖y‖ₑ ^ (4 : ℕ)) (by fun_prop) (measurable_increment n j), law_map_increment,
    gaussianReal_lintegral_fourth]
  have h₂ : ((2 : ℝ≥0) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [ENNReal.coe_inv h₂, ENNReal.coe_pow]
  norm_num

private noncomputable def threshold (n : ℕ) : ℝ≥0∞ := ((7 : ℝ≥0∞) / 8) ^ n

private noncomputable def badRow (M n : ℕ) : Set (ℕ → ℝ) :=
  ⋃ j ∈ Finset.range (M * 2 ^ n), {x | threshold n < ‖increment n j x‖ₑ}

private theorem increment_tail (n j : ℕ) :
    law {x | threshold n < ‖increment n j x‖ₑ} ≤
      (((2 : ℝ≥0∞) ^ n)⁻¹ ^ 2 * gaussianFourth) / (threshold n ^ 4) := by
  have hm : Measurable (fun x => ‖increment n j x‖ₑ ^ (4 : ℕ)) :=
    (measurable_increment n j).enorm.pow_const _
  have h₀ : threshold n ^ 4 ≠ 0 := by
    simp [threshold]
  have htop : threshold n ^ 4 ≠ ∞ := by
    simp [threshold, ENNReal.div_ne_top]
  rw [← lintegral_increment_fourth n j]
  exact (measure_mono fun x hx => pow_le_pow_left' (show threshold n < ‖increment n j x‖ₑ from hx).le 4).trans
    (meas_ge_le_lintegral_div hm.aemeasurable h₀ htop)

private noncomputable def rowRatio : ℝ≥0∞ :=
  (2 : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 2) * (((7 : ℝ≥0∞) / 8) ^ 4)⁻¹

private theorem rowRatio_lt_one : rowRatio < 1 := by
  have h : (2 : ℝ) * ((2 : ℝ)⁻¹ ^ 2) * (((7 : ℝ) / 8) ^ 4)⁻¹ < 1 := by norm_num
  have h' : (2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹ ^ 2) * (((7 : ℝ≥0) / 8) ^ 4)⁻¹ < 1 := by
    exact_mod_cast h
  have hcoe : (((2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹ ^ 2) *
      (((7 : ℝ≥0) / 8) ^ 4)⁻¹ : ℝ≥0) : ℝ≥0∞) = rowRatio := by
    have h₂ : (2 : ℝ≥0) ≠ 0 := by norm_num
    have h₈ : (8 : ℝ≥0) ≠ 0 := by norm_num
    have hq : (((7 : ℝ≥0) / 8) ^ 4) ≠ 0 := by positivity
    rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_inv hq, ENNReal.coe_pow,
      ENNReal.coe_pow, ENNReal.coe_inv h₂]
    simp [rowRatio, div_eq_mul_inv, ENNReal.coe_inv h₈]
  rw [← hcoe]
  exact_mod_cast h'

private theorem badRow_measure (M n : ℕ) :
    law (badRow M n) ≤ ((M : ℝ≥0∞) * gaussianFourth) * rowRatio ^ n := by
  unfold badRow
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => increment_tail n j).trans ?_
  have h₂ : (((2 : ℝ≥0∞) ^ n)⁻¹ ^ 2) = (((2 : ℝ≥0∞)⁻¹ ^ 2) ^ n) := by
    rw [ENNReal.inv_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul]
  have hq : (threshold n ^ 4)⁻¹ = ((((7 : ℝ≥0∞) / 8) ^ 4)⁻¹) ^ n := by
    rw [threshold, ← pow_mul, Nat.mul_comm n 4, pow_mul, ENNReal.inv_pow]
  apply le_of_eq
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, div_eq_mul_inv, h₂, hq, rowRatio, mul_pow]
  simp only [mul_comm, mul_left_comm, mul_assoc]

/-- On each finite interval, all increments satisfy a geometric bound at
all sufficiently fine dyadic levels, almost surely. -/
theorem ae_dyadic_increment_bound (M : ℕ) :
    ∀ᵐ x ∂law, ∀ᶠ n in atTop, ∀ j < M * 2 ^ n,
      ‖increment n j x‖ₑ ≤ ((7 : ℝ≥0∞) / 8) ^ n := by
  have hsum : (∑' n, law (badRow M n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum (badRow_measure M))
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) gaussianFourth_lt_top.ne)
      ((tsum_geometric_lt_top.mpr rowRatio_lt_one).ne)
  filter_upwards [ae_eventually_notMem hsum] with x hx
  filter_upwards [hx] with n hn j hj
  exact le_of_not_gt fun hbad => hn (mem_iUnion.2 ⟨j, mem_iUnion.2
    ⟨Finset.mem_range.2 hj, hbad⟩⟩)

end BrownianDyadic

end LorentzMirror
