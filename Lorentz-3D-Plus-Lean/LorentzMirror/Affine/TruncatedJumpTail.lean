import LorentzMirror.Moments.ActualJumpMoments
import LorentzMirror.Affine.ShortJumpMoment

open MeasureTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Affine

/-- Integrate only the long part of the branching-scale diameter
tail. The initial rare-event factor is preserved when summing over
all larger scales. -/
theorem truncated_branching_moment {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (D : Ω → ℕ) {b C : ℕ} (hb : 1 < b) (hC : 0 < C) (r : ℕ)
    {q A : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hA : 0 ≤ A)
    (hsmall : ((b : ℝ)^r)*q ≤ 1/2)
    (htail : ∀ j : ℕ, 0 < j → μ.real {z | C*b^j ≤ D z} ≤ A*q^(2^j)) :
    (∫ z, if C*b ≤ D z then ((D z+1 : ℕ) : ℝ)^r else 0 ∂μ) ≤
      ((C*b : ℕ) : ℝ)^r * (2*A*(b : ℝ)^r*q^2) := by
  let f := (b : ℝ)^r
  let level (z : Ω) := Nat.log b (D z/C)
  let top := (Finset.univ : Finset Ω).sup level
  let T (j : ℕ) : Set Ω := {z | C*b^j ≤ D z}
  let g (j : ℕ) : Ω → ℝ := (T j).indicator (fun _ => f^j)
  let w := Finset.Ico 1 (top+1)
  have hpoint (z : Ω) :
      (if C*b ≤ D z then ((D z+1 : ℕ) : ℝ)^r else 0) ≤
        ((C*b : ℕ) : ℝ)^r * ∑ j ∈ w, g j z := by
    have hg (j : ℕ) : 0 ≤ g j z := Set.indicator_nonneg (fun _ _ => by dsimp [f]; positivity) _
    by_cases hz : C*b ≤ D z
    · have hpos : 0 < level z := by
        apply Nat.le_log_of_pow_le hb
        rw [Nat.le_div_iff_mul_le hC, pow_one, mul_comm]
        exact hz
      have htop : level z ≤ top := Finset.le_sup (Finset.mem_univ _)
      have hw : level z ∈ w := Finset.mem_Ico.mpr ⟨hpos,Nat.lt_succ_of_le htop⟩
      have hmem : z ∈ T (level z) := by
        have hn : D z / C ≠ 0 := by
          have : b ≤ D z / C := (Nat.le_div_iff_mul_le hC).mpr (by simpa [mul_comm] using hz)
          omega
        change C*b^level z ≤ D z
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hC).mp (Nat.pow_log_le_self b hn)
      have hlt := Nat.lt_pow_succ_log_self hb (D z/C)
      have hd : D z+1 ≤ C*b^(level z+1) := by
        rw [mul_comm]
        exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hC).mp hlt)
      rw [if_pos hz]
      calc
        _ ≤ ((C*b^(level z+1) : ℕ) : ℝ)^r :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hd) _
        _ = ((C*b : ℕ) : ℝ)^r * g (level z) z := by
          rw [show g (level z) z = f^(level z) from Set.indicator_of_mem hmem _]
          push_cast
          rw [pow_succ, show (C : ℝ)*((b : ℝ)^level z*b) = ((C : ℝ)*b)*(b : ℝ)^level z by ring,
            mul_pow]
          dsimp [f]
          rw [pow_right_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hg j) hw) (by positivity)
    · rw [if_neg hz]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hg j)
  have hsum (j : ℕ) (hj : j ∈ w) :
      (∫ z, g j z ∂μ) ≤ (A*q)*(f*q)^j := by
    rw [show (∫ z, g j z ∂μ) = μ.real (T j)*f^j by
      exact integral_indicator_const _ ((T j).toFinite.measurableSet)]
    have hj' : 0 < j := (Finset.mem_Ico.mp hj).1
    have hqj : q^(2^j) ≤ q^(j+1) := pow_le_pow_of_le_one hq hq1 (Nat.lt_two_pow_self (n := j))
    calc
      _ ≤ (A*q^(2^j))*f^j := mul_le_mul_of_nonneg_right (htail j hj') (by dsimp [f]; positivity)
      _ ≤ (A*q^(j+1))*f^j := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqj hA) (by dsimp [f]; positivity)
      _ = _ := by rw [pow_succ,mul_pow]; ring
  have hfq : 0 ≤ f*q := mul_nonneg (by dsimp [f]; positivity) hq
  have hlast : ∑ j ∈ w, (A*q)*(f*q)^j ≤ 2*A*f*q^2 := by
    rw [← Finset.mul_sum]
    calc
      _ ≤ (A*q)*((f*q)^1/(1-f*q)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hfq (by linarith)) (mul_nonneg hA hq)
      _ ≤ (A*q)*(2*(f*q)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hq)
        rw [pow_one]
        apply (div_le_iff₀ (by linarith)).mpr
        nlinarith only [mul_nonneg hfq (show 0 ≤ 1-2*(f*q) by linarith)]
      _ = _ := by ring
  calc
    _ ≤ ∫ z, ((C*b : ℕ) : ℝ)^r * ∑ j ∈ w, g j z ∂μ :=
      integral_mono Integrable.of_finite Integrable.of_finite hpoint
    _ = ((C*b : ℕ) : ℝ)^r * ∑ j ∈ w, ∫ z, g j z ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hsum).trans hlast) (by positivity)

end LorentzMirror.Affine
