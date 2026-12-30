import LorentzMirror.Moments.AnnealedHeatScale

namespace LorentzMirror.Moments.DirectedNetwork

open scoped Classical BigOperators

/-- With the physical routed-energy comparison and a length-`R`
block Poincaré bound, the threshold `R^(1/4)` costs `R^(-3)` constraints
using the twelfth moment of the actual link weights. This gives the
annealed `t^(-4/3)` heat bound in dimensions at least three. -/
theorem annealed_groundedHeat_of_projected_comparison_subprobability
    {Ω A : Type*} [Fintype Ω] [Fintype A]
    {I T E : Ω → Type*} [∀ z, Fintype (I z)] [∀ z, DecidableEq (I z)] [∀ z, Fintype (E z)]
    (G : ∀ z, DirectedNetwork (I z) (T z) (E z))
    (mass : Ω → ℝ) (hmass : ∀ z, 0 ≤ mass z) (hnorm : ∑ z, mass z ≤ 1)
    (W : Ω → A → ℝ) (hW : ∀ z f, 0 ≤ W z f)
    (V C D M F : ℝ) (hV : 0 ≤ V) (hC : 0 < C) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hF : 0 ≤ F) (hlinks : (Fintype.card A : ℝ) ≤ V * F)
    (hmoment : ∀ f, ∑ z, mass z * (W z f)^12 ≤ M)
    (hcount : ∀ z α, 0 < α → (lowCount (G z).groundedEigenvalues α : ℝ) ≤ V)
    (hpoint : ∀ z (R : ℕ), 0 < R → ∀ a > 0,
      C * (R : ℝ) ^ (9/4 : ℝ) * a < 1 →
      (lowCount (G z).groundedEigenvalues a : ℝ) ≤
        2 * ((Finset.univ.filter fun f => (R : ℝ) ^ (1/4 : ℝ) < W z f).card : ℝ) +
          V * D / (R : ℝ)^3)
    {t : ℝ} (ht : 0 < t) :
    (∑ z, mass z * ((G z).groundedHeat t).trace) ≤
      (V * (1 + 8 * (2 * F * M + D)) * (2*C) ^ (4/3 : ℝ)) *
        Real.Gamma (7/3 : ℝ) * (1/t) ^ (4/3 : ℝ) := by
  apply annealed_groundedHeat_scale G mass V C (2 * F * M + D) hV hC (by positivity) ?_ ?_ ht
  · intro a ha
    calc
      _ ≤ ∑ z, mass z * V :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hcount z a ha) (hmass z)
      _ ≤ V := by rw [← Finset.sum_mul]; simpa using mul_le_mul_of_nonneg_right hnorm hV
  · intro R hR a ha hsmall
    let threshold := (R : ℝ) ^ (1/4 : ℝ)
    let count (z : Ω) := ((Finset.univ.filter fun f => threshold < W z f).card : ℝ)
    have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
    have hth : 0 < threshold := Real.rpow_pos_of_pos hR' _
    have hpow : threshold^12 = (R : ℝ)^3 := by
      dsimp [threshold]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR'.le]
      norm_num
    have hm := expected_heavy_link_count mass hmass W hW hth 12 hmoment
    rw [hpow] at hm
    have hm' : (∑ z, mass z * count z) ≤ (V * F) * M / (R : ℝ)^3 :=
      hm.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlinks hM) (by positivity))
    calc
      _ ≤ ∑ z, mass z * (2 * count z + V * D / (R : ℝ)^3) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpoint z R hR a ha hsmall) (hmass z)
      _ ≤ 2 * (∑ z, mass z * count z) + V * D / (R : ℝ)^3 := by
        simp_rw [mul_add, show ∀ z, mass z * (2 * count z) = 2 * (mass z * count z) from fun _ => by ring]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        have hterm : 0 ≤ V * D / (R : ℝ)^3 := by positivity
        exact add_le_add le_rfl (by simpa using mul_le_mul_of_nonneg_right hnorm hterm)
      _ ≤ 2 * ((V * F) * M / (R : ℝ)^3) + V * D / (R : ℝ)^3 :=
        add_le_add (mul_le_mul_of_nonneg_left hm' (by norm_num)) le_rfl
      _ = _ := by ring

/-- With the physical routed-energy comparison and a length-`R`
block Poincaré bound, the threshold `R^(1/4)` costs `R^(-3)` constraints
using the twelfth moment of the actual link weights. This gives the
annealed `t^(-4/3)` heat bound in dimensions at least three. -/
theorem annealed_groundedHeat_of_projected_comparison
    {Ω A : Type*} [Fintype Ω] [Fintype A]
    {I T E : Ω → Type*} [∀ z, Fintype (I z)] [∀ z, DecidableEq (I z)] [∀ z, Fintype (E z)]
    (G : ∀ z, DirectedNetwork (I z) (T z) (E z))
    (mass : Ω → ℝ) (hmass : ∀ z, 0 ≤ mass z) (hnorm : ∑ z, mass z = 1)
    (W : Ω → A → ℝ) (hW : ∀ z f, 0 ≤ W z f)
    (V C D M F : ℝ) (hV : 0 ≤ V) (hC : 0 < C) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hF : 0 ≤ F) (hlinks : (Fintype.card A : ℝ) ≤ V * F)
    (hmoment : ∀ f, ∑ z, mass z * (W z f)^12 ≤ M)
    (hcount : ∀ z α, 0 < α → (lowCount (G z).groundedEigenvalues α : ℝ) ≤ V)
    (hpoint : ∀ z (R : ℕ), 0 < R → ∀ a > 0,
      C * (R : ℝ) ^ (9/4 : ℝ) * a < 1 →
      (lowCount (G z).groundedEigenvalues a : ℝ) ≤
        2 * ((Finset.univ.filter fun f => (R : ℝ) ^ (1/4 : ℝ) < W z f).card : ℝ) +
          V * D / (R : ℝ)^3)
    {t : ℝ} (ht : 0 < t) :
    (∑ z, mass z * ((G z).groundedHeat t).trace) ≤
      (V * (1 + 8 * (2 * F * M + D)) * (2*C) ^ (4/3 : ℝ)) *
        Real.Gamma (7/3 : ℝ) * (1/t) ^ (4/3 : ℝ) :=
  annealed_groundedHeat_of_projected_comparison_subprobability G mass hmass hnorm.le W hW
    V C D M F hV hC hD hM hF hlinks hmoment hcount hpoint ht

end LorentzMirror.Moments.DirectedNetwork
