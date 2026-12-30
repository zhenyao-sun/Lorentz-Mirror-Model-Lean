import LorentzMirror.Statements
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace LorentzMirror.Escape.Coefficient

noncomputable section

/-- The normalized central binomial coefficient. -/
def central (n : ℕ) : ℝ := (Nat.centralBinom n : ℝ) / 4 ^ n

@[simp] theorem central_zero : central 0 = 1 := by simp [central]

theorem central_nonneg (n : ℕ) : 0 ≤ central n := by
  unfold central
  positivity

theorem central_le_one (n : ℕ) : central n ≤ 1 := by
  rw [central, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast Nat.centralBinom_le_four_pow n

theorem central_succ (n : ℕ) :
    central (n + 1) = (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) * central n := by
  have h : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold central
  rw [pow_succ]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [show (2 * (n : ℝ) + 2) = 2 * ((n : ℝ) + 1) by ring]
  field_simp
  linear_combination 2 * h

theorem integral_sin_even (n : ℕ) :
    (∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ (2 * n)) =
      (Real.pi / 2) * central n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, integral_sin_pow, central_succ]
    rw [ih]
    simp [Real.cos_pi_div_two]
    ring

theorem central_eq_choose_half (n : ℕ) :
    Ring.choose ((n : ℝ) - 1 / 2) n = central n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h (m : ℕ) :
        (m.factorial : ℝ) * Ring.choose ((m : ℝ) - 1 / 2) m =
          (descPochhammer ℤ m).smeval ((m : ℝ) - 1 / 2) := by
      rw [Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]
    have hs := h (n + 1)
    rw [central_succ]
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [descPochhammer_succ_left, Polynomial.smeval_mul, Polynomial.smeval_X,
      Polynomial.smeval_comp, Polynomial.smeval_sub, Polynomial.smeval_X] at hs
    simp only [Nat.cast_succ, Nat.factorial_succ, Nat.cast_mul, Polynomial.smeval_one, pow_one, pow_zero, one_smul] at hs
    rw [show (n : ℝ) + 1 - 1 / 2 - 1 = n - 1 / 2 by ring, ← h n, ih] at hs
    rw [Nat.cast_succ, div_mul_eq_mul_div]
    apply (eq_div_iff (show 2 * (n : ℝ) + 2 ≠ 0 by positivity)).mpr
    apply mul_left_cancel₀ hfac
    linear_combination 2 * hs

theorem hasSum_central (x : ℝ) (hx : |x| < 1) :
    HasSum (fun n => central n * x ^ n) (1 / Real.sqrt (1 - x)) := by
  have hball : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, enorm_eq_nnnorm]
    exact_mod_cast (show ‖x‖ < 1 by simpa [Real.norm_eq_abs] using hx)
  have hs := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum_sub hball
  rw [Real.sqrt_eq_rpow]
  simp only [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hs
  simp_rw [show ∀ n : ℕ, 1 / 2 + (n : ℝ) - 1 = n - 1 / 2 by intro; ring,
    central_eq_choose_half] at hs
  exact hs

/-- The coefficient at index zero vanishes. Index one is the rectangular circuit term. -/
def seriesTerm (z : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) / ((j : ℝ) + 1) * (central j) ^ 2 * z ^ j

theorem integral_seriesTerm (z : ℝ) (j : ℕ) :
    (∫ x in (0 : ℝ)..(Real.pi / 2),
      central j * (z * Real.sin x ^ 2) ^ j * (2 * Real.sin x ^ 2 - 1)) =
      (Real.pi / 2) * seriesTerm z j := by
  have hpoint (x : ℝ) :
      central j * (z * Real.sin x ^ 2) ^ j * (2 * Real.sin x ^ 2 - 1) =
        2 * (central j * z ^ j) * Real.sin x ^ (2 * (j + 1)) -
          (central j * z ^ j) * Real.sin x ^ (2 * j) := by
    rw [mul_pow, ← pow_mul, show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_even, integral_sin_even, central_succ, seriesTerm]
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  rw [show (2 * (j : ℝ) + 2) = 2 * ((j : ℝ) + 1) by ring]
  field_simp
  ring

private theorem sinSqBound (x : ℝ) : Real.sin x ^ 2 ≤ 1 := by
  nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]

private theorem sinParameterBound {z : ℝ} (hz : 0 ≤ z) (x : ℝ) :
    0 ≤ z * Real.sin x ^ 2 ∧ z * Real.sin x ^ 2 ≤ z :=
  ⟨mul_nonneg hz (sq_nonneg _), mul_le_of_le_one_right hz (sinSqBound x)⟩

theorem hasSum_integral_series {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun j => (Real.pi / 2) * seriesTerm z j)
      (∫ x in (0 : ℝ)..(Real.pi / 2),
        (1 / Real.sqrt (1 - z * Real.sin x ^ 2)) * (2 * Real.sin x ^ 2 - 1)) := by
  simp_rw [← integral_seriesTerm]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun j _ => z ^ j) ?_ ?_ ?_ ?_ ?_
  · intro j
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · intro j
    filter_upwards [] with x _
    obtain ⟨hx₀, hx₁⟩ := sinParameterBound hz x
    have hunit : |2 * Real.sin x ^ 2 - 1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [sinSqBound x, sq_nonneg (Real.sin x)]
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (central_nonneg j), abs_of_nonneg (pow_nonneg hx₀ _)]
    calc
      central j * (z * Real.sin x ^ 2) ^ j * |2 * Real.sin x ^ 2 - 1|
        ≤ 1 * z ^ j * 1 := by gcongr; exact central_le_one j
      _ = z ^ j := by simp
  · filter_upwards [] with _ _
    exact summable_geometric_of_lt_one hz hz1
  · exact intervalIntegrable_const
  · filter_upwards [] with x _
    obtain ⟨hx₀, hx₁⟩ := sinParameterBound hz x
    exact (hasSum_central _ (by rw [abs_of_nonneg hx₀]; exact hx₁.trans_lt hz1 : |z * Real.sin x ^ 2| < 1)).mul_right _

theorem elliptic_identity {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    (Real.pi / 2) * z * (∑' j, seriesTerm z j) = (2 - z) * ellipticK z - 2 * ellipticE z := by
  have hk (x : ℝ) : 0 < 1 - z * Real.sin x ^ 2 := by
    linarith [(sinParameterBound hz x).2]
  let u := fun x : ℝ => Real.sqrt (1 - z * Real.sin x ^ 2)
  have hu : Continuous u := by dsimp [u]; fun_prop
  have hui : Continuous (fun x => 1 / u x) :=
    continuous_const.div hu fun x => ne_of_gt (Real.sqrt_pos.2 (hk x))
  have hin : IntervalIntegrable (fun x => (2 - z) * (1 / u x)) volume 0 (Real.pi / 2) :=
    (continuous_const.mul hui).intervalIntegrable _ _
  have hie : IntervalIntegrable (fun x => 2 * u x) volume 0 (Real.pi / 2) :=
    (continuous_const.mul hu).intervalIntegrable _ _
  have hpoint (x : ℝ) :
      z * (1 / u x * (2 * Real.sin x ^ 2 - 1)) = (2 - z) * (1 / u x) - 2 * u x := by
    have hsq : u x ^ 2 = 1 - z * Real.sin x ^ 2 := Real.sq_sqrt (hk x).le
    have hne : u x ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hk x))
    field_simp [hne]
    linear_combination 2 * hsq
  have hs := (hasSum_integral_series hz hz1).mul_left z
  change HasSum _ (z * ∫ x in (0 : ℝ)..(Real.pi / 2),
    (1 / u x) * (2 * Real.sin x ^ 2 - 1)) at hs
  rw [← intervalIntegral.integral_const_mul] at hs
  simp_rw [hpoint] at hs
  rw [intervalIntegral.integral_sub hin hie, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hs
  simp only [u, one_div] at hs
  change HasSum _ ((2 - z) * ellipticK z - 2 * ellipticE z) at hs
  convert hs.tsum_eq using 1
  simp_rw [← mul_assoc, mul_comm z (Real.pi / 2)]
  rw [tsum_mul_left]

/-- Identification of the closure coefficient with the elliptic expression
in the target, where (q=(d-1)^2) and the parameter is (1/q). -/
theorem closure_series_elliptic {q d : ℝ} (hq : 1 < q) (hd : 1 < d) :
    (∑' j, seriesTerm (1 / q) j) / (4 * (2 * d - 1)) =
      ((2 * q - 1) * ellipticK (1 / q) - 2 * q * ellipticE (1 / q)) /
        (2 * Real.pi * (2 * d - 1)) := by
  have hq₀ : 0 < q := by linarith
  have h := elliptic_identity (show 0 ≤ 1 / q by positivity)
    ((div_lt_one hq₀).mpr hq)
  have hp := Real.pi_pos
  have hd₀ : 2 * d - 1 ≠ 0 := by linarith
  field_simp at h ⊢
  linear_combination 2 * h

@[simp] theorem seriesTerm_one (z : ℝ) : seriesTerm z 1 = z / 8 := by
  norm_num [seriesTerm, central, Nat.centralBinom, Nat.choose]
  ring

/-- The normalized series equals the coefficient in the shared EscapeStatement. -/
theorem closureConstant_eq_series {d : ℕ} (hd : 3 ≤ d) :
    closureConstant d = (∑' j, seriesTerm (1 / ((d : ℝ) - 1)^2) j) /
      (4 * (2 * (d : ℝ) - 1)) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : 1 < ((d : ℝ) - 1)^2 := by nlinarith
  simpa [closureConstant, one_div] using
    (closure_series_elliptic hq (show (1 : ℝ) < d by linarith)).symm

theorem closureConstant_pos {d : ℕ} (hd : 3 ≤ d) : 0 < closureConstant d := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let z : ℝ := 1 / ((d : ℝ) - 1)^2
  have hd₁ : 0 < (d : ℝ) - 1 := by linarith
  have hz : 0 < z := by dsimp [z]; positivity
  have hz1 : z < 1 := by dsimp [z]; rw [div_lt_one (by positivity)]; nlinarith
  have hs : Summable (seriesTerm z) := by
    have h := (hasSum_integral_series hz.le hz1).summable.mul_left (2 / Real.pi)
    simpa only [← mul_assoc,
      show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp [Real.pi_ne_zero], one_mul] using h
  have hnonneg (j : ℕ) : 0 ≤ seriesTerm z j := by unfold seriesTerm; positivity
  rw [closureConstant_eq_series hd]
  apply div_pos _ (by linarith)
  have h := hs.le_tsum (i := 1) (fun j _ => hnonneg j)
  rw [seriesTerm_one] at h
  exact (by positivity : 0 < z / 8).trans_le h

end

end LorentzMirror.Escape.Coefficient
