import LorentzMirror.Homogenization.ZeroWalkCubeOscillation

open Filter
open scoped Topology

namespace LorentzMirror.Homogenization

/-- The order of the two limits in the physical endpoint bound.
At fixed (A>0), choose (R=\lceil A\sqrt{n+1}\rceil).
The endpoint oscillations vanish as (n\to\infty);
then send (A\to\infty) in the displacement error. -/
theorem cubeOscillationTail_tendsto_zero (P r : ℕ → ℝ) (C K M : ℝ)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hP : ∀ n, 0 ≤ P n) (hr : ∀ R, 0 ≤ r R)
    (hrlim : Tendsto r atTop (𝓝 0))
    (hbound : ∀ n R : ℕ, 0 < R → P n ≤
      C * (n+1) / (R : ℝ)^2 + M * (K + (R : ℝ)*r R) / Real.sqrt (n+1)) :
    Tendsto P atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le (hP n),?_⟩
  intro b hb
  let A := Real.sqrt ((2*C+1)/(b/2))
  have hA : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hsmall : C/A^2 < b/2 := by
    have hAp : A^2 = (2*C+1)/(b/2) := Real.sq_sqrt (by positivity)
    rw [div_lt_iff₀ (pow_pos hA _),hAp]
    rw [mul_div_cancel₀ _ (by positivity)]
    linarith
  let t (n : ℕ) := Real.sqrt ((n : ℝ)+1)
  let R (n : ℕ) := ⌈A * t n⌉₊
  have ht₁ (n : ℕ) : 1 ≤ t n := by
    apply (Real.le_sqrt zero_le_one (by positivity)).mpr
    norm_num
  have ht' (n : ℕ) : 0 < t n := zero_lt_one.trans_le (ht₁ n)
  have hR₁ (n : ℕ) : A*t n ≤ (R n : ℝ) := Nat.le_ceil _
  have hR₂ (n : ℕ) : (R n : ℝ) ≤ (A+1)*t n := by
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ A*t n)).le.trans
      (by linarith [ht₁ n])
  have hRpos (n : ℕ) : 0 < R n := by
    exact_mod_cast (mul_pos hA (ht' n)).trans_le (hR₁ n)
  have htl : Tendsto t atTop atTop := by
    simpa only [t,Function.comp_def,Nat.cast_add,Nat.cast_one] using
      Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  have hRl : Tendsto R atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [(htl.const_mul_atTop hA).eventually_ge_atTop (j : ℝ)] with n hn
    exact_mod_cast hn.trans (hR₁ n)
  have hinv : Tendsto (fun n => K/t n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using htl.inv_tendsto_atTop.const_mul K
  have hsum : Tendsto (fun n => M*(K/t n+(A+1)*r (R n))) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero,Function.comp_apply] using (hinv.add ((hrlim.comp hRl).const_mul (A+1))).const_mul M
  filter_upwards [(tendsto_order.mp hsum).2 (b/2) (by positivity)] with n hn
  have hdis : C*(n+1)/(R n : ℝ)^2 ≤ C/A^2 := by
    have ht2 : (t n)^2 = (n : ℝ)+1 := Real.sq_sqrt (by positivity)
    apply (div_le_iff₀ (pow_pos (show 0 < (R n : ℝ) by exact_mod_cast hRpos n) _)).mpr
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hA _),← ht2]
    calc
      _ = C*(A*t n)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ A*t n) (hR₁ n) 2) hC
  have hos : M*(K+(R n : ℝ)*r (R n))/t n ≤ M*(K/t n+(A+1)*r (R n)) := by
    calc
      _ ≤ M*(K + ((A+1)*t n)*r (R n))/t n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hR₂ n) (hr _))) hM) (ht' n).le
      _ = _ := by field_simp [(ht' n).ne']
  exact ((hbound n (R n) (hRpos n)).trans (add_le_add hdis hos)).trans_lt (by linarith)

end LorentzMirror.Homogenization
