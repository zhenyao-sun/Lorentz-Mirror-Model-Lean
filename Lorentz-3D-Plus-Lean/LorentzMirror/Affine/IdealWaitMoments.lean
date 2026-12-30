import LorentzMirror.Affine.IdealLength
import LorentzMirror.Affine.RawDilutionRate

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace LorentzMirror.Affine

/-- All kinetic waiting-time moments are bounded uniformly in the density.
One of the geometric factors is saved for summation. -/
theorem kineticLength_power_bound {p : I} (hp : 0 < (p : ℝ)) (m : ℕ) :
    Integrable (fun n => (kineticLength p n)^m) (geometricMeasure p) ∧
    (∫ n, (kineticLength p n)^m ∂geometricMeasure p) ≤ ((m : ℝ)+1)^(m+1) := by
  let A : ℝ := (m : ℝ)+1
  let r : ℝ := (p : ℝ)/A
  let q := 1-r
  have hA : 1 ≤ A := by dsimp [A]; linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  have hr : 0 < r := div_pos hp (by linarith)
  have hr1 : r ≤ 1 := (div_le_iff₀ (by linarith : 0 < A)).mpr (by linarith [p.property.2])
  have hq : 0 ≤ q := sub_nonneg.mpr hr1
  have hq1 : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq]; dsimp [q]; linarith
  have hAr : A*r = (p : ℝ) := by dsimp [r]; field_simp
  have hqpow : 1-(p : ℝ) ≤ q^(m+1) := by
    have aux (j : ℕ) : 1 - (j:ℝ)*r ≤ q^j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ,Nat.cast_succ]
        have hh := mul_le_mul_of_nonneg_right ih hq
        have ho := mul_nonneg (Nat.cast_nonneg j : 0 ≤ (j:ℝ)) (sq_nonneg r)
        dsimp [q] at hh
        dsimp [q]
        nlinarith only [hh,ho]
    convert aux (m+1) using 1
    rw [Nat.cast_add,Nat.cast_one]
    exact congrArg (1-·) hAr.symm
  have hp0 : p ≠ 0 := fun h => hp.ne' (congrArg Subtype.val h)
  have hterm (n : ℕ) : (1-(p : ℝ))^n * (p : ℝ) * (kineticLength p n)^m ≤
      ((p : ℝ)*A^m)*q^n := by
    have hleft := pow_le_pow_left₀ (sub_nonneg.mpr p.property.2) hqpow n
    have hX : 0 ≤ kineticLength p n := by unfold kineticLength; positivity
    have hY : kineticLength p n ≤ A*(1+(n:ℝ)*r) := by
      unfold kineticLength
      have he : A*(1+(n:ℝ)*r) = A+(n:ℝ)*(p : ℝ) := by
        rw [mul_add,mul_one,mul_left_comm,hAr]
      rw [he]
      nlinarith only [hA,p.property.2]
    have hnonneg : 0 ≤ 1+(n:ℝ)*r := by positivity
    have hs := pow_le_pow_left₀ hX hY m
    have htail : q^n*(1+(n:ℝ)*r) ≤ 1 := Raw.geometric_pow_mul_linear_le hr.le hr1 n
    calc
      _ ≤ (q^(m+1))^n * (p : ℝ) * (A*(1+(n:ℝ)*r))^m :=
        mul_le_mul (mul_le_mul_of_nonneg_right hleft hp.le) hs (pow_nonneg hX _) (by positivity)
      _ = ((p : ℝ)*A^m)*q^n*(q^n*(1+(n:ℝ)*r))^m := by
        rw [← pow_mul,Nat.add_mul,Nat.one_mul,show m*n+n = n*m+n by rw [Nat.mul_comm m n],
          pow_add,pow_mul,mul_pow,mul_pow]
        ring
      _ ≤ _ := by
        simpa only [mul_one,one_pow] using mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (pow_nonneg hq _) hnonneg) htail m)
          (show 0 ≤ ((p : ℝ)*A^m)*q^n by positivity)
  have hbase := (summable_geometric_of_norm_lt_one hq1).mul_left ((p : ℝ)*A^m)
  have hpos (n : ℕ) : 0 ≤ (1-(p : ℝ))^n * (p : ℝ) * (kineticLength p n)^m := by
    exact mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr p.property.2) _) hp.le)
      (pow_nonneg (by unfold kineticLength; positivity) _)
  have hs := Summable.of_nonneg_of_le hpos hterm hbase
  have hi : Integrable (fun n => (kineticLength p n)^m) (geometricMeasure p) := by
    rw [integrable_geometricMeasure_iff hp0]
    simpa only [Real.norm_of_nonneg (pow_nonneg (show 0 ≤ kineticLength p _ by unfold kineticLength; positivity) _)]
      using hs
  refine ⟨hi,?_⟩
  rw [integral_geometricMeasure' hp0 hi]
  simp only [smul_eq_mul]
  refine (hs.tsum_le_tsum hterm hbase).trans_eq ?_
  rw [tsum_mul_left,tsum_geometric_of_norm_lt_one hq1,show 1-q = r by dsimp [q]; ring]
  change (p : ℝ)*A^m*r⁻¹ = A^(m+1)
  rw [pow_succ,← hAr]
  field_simp

end LorentzMirror.Affine
