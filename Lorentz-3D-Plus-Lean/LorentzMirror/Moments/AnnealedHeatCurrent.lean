import LorentzMirror.Moments.HeatGradient
import Mathlib.Analysis.MeanInequalities

namespace LorentzMirror.Moments

open scoped Classical BigOperators Matrix

noncomputable section

private theorem weighted_holder {S : Type*} [Fintype S] (w a b : S → ℝ)
    (hw : ∀ z, 0 ≤ w z) (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, 0 ≤ b z)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : Real.HolderConjugate p q)
    (hsum : (1 / p + 1 / q : ℝ) = 1) :
    (∑ z, w z * a z * b z) ≤
      (∑ z, w z * (a z)^p)^(1/p : ℝ) * (∑ z, w z * (b z)^q)^(1/q : ℝ) := by
  let F z := (w z)^((1:ℝ)/p) * a z
  let H z := (w z)^((1:ℝ)/q) * b z
  have hF (z : S) : 0 ≤ F z := mul_nonneg (Real.rpow_nonneg (hw z) _) (ha z)
  have hH (z : S) : 0 ≤ H z := mul_nonneg (Real.rpow_nonneg (hw z) _) (hb z)
  have hF' (z : S) : F z ^ p = w z * (a z)^p := by
    dsimp only [F]
    rw [Real.mul_rpow (Real.rpow_nonneg (hw z) _) (ha z), ← Real.rpow_mul (hw z),
      div_mul_cancel₀ _ hp.ne', Real.rpow_one]
  have hH' (z : S) : H z ^ q = w z * (b z)^q := by
    dsimp only [H]
    rw [Real.mul_rpow (Real.rpow_nonneg (hw z) _) (hb z), ← Real.rpow_mul (hw z),
      div_mul_cancel₀ _ hq.ne', Real.rpow_one]
  have hFH (z : S) : F z * H z = w z * a z * b z := by
    dsimp only [F,H]
    rw [show (w z)^(1/p : ℝ) * a z * ((w z)^(1/q : ℝ) * b z) =
        ((w z)^(1/p : ℝ) * (w z)^(1/q : ℝ)) * a z * b z by ring,
      ← Real.rpow_add_of_nonneg (hw z) (by positivity) (by positivity), hsum, Real.rpow_one]
  simpa only [hF', hH', hFH] using
    Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ (f := F) (g := H) hpq
      (fun z _ => hF z) (fun z _ => hH z)

/-- The weighted Hölder step for (15). A nonnegative heat diagonal
bounded by one loses only the factor 19/20 in its decay exponent. -/
theorem weighted_heat_diagonal_bound {S : Type*} [Fintype S] (w D k : S → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hD : ∀ z, 0 ≤ D z) (hk : ∀ z, k z ∈ Set.Icc 0 1) :
    (∑ z, w z * D z * k z) ≤
      (∑ z, w z * (D z)^20)^(1/20 : ℝ) * (∑ z, w z * k z)^(19/20 : ℝ) := by
  have hc : Real.HolderConjugate 20 (20/19) := by
    norm_num [Real.HolderConjugate, Real.holderTriple_iff]
  have H := weighted_holder w D k hw hD (fun z => (hk z).1)
    (by norm_num) (by norm_num) hc (by norm_num)
  have hpow (x : ℝ) : x^(20 : ℝ) = x^(20 : ℕ) := Real.rpow_natCast x 20
  simp only [hpow] at H
  rw [show (1 / (20 / 19) : ℝ) = 19/20 by norm_num] at H
  have hpos : 0 ≤ ∑ z, w z * (D z)^20 :=
    Finset.sum_nonneg fun z _ => mul_nonneg (hw z) (pow_nonneg (hD z) _)
  refine H.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hpos _))
  apply Real.rpow_le_rpow
  · exact Finset.sum_nonneg fun z _ => mul_nonneg (hw z) (Real.rpow_nonneg (hk z).1 _)
  · apply Finset.sum_le_sum
    intro z _
    apply mul_le_mul_of_nonneg_left _ (hw z)
    rcases (hk z).1.eq_or_lt with hn | hp
    · rw [← hn, Real.zero_rpow (by norm_num)]
    · exact (Real.rpow_le_rpow_of_exponent_ge hp (hk z).2 (by norm_num : (1 : ℝ) ≤ 20/19)).trans_eq
        (Real.rpow_one _)
  · norm_num

/-- The exact normalized square-gradient decay after combining the
conditional covariance estimate, the twentieth diagonal moment and
the annealed heat trace. The weights may describe the finite law of
the unsigned physical reports. -/
theorem annealed_heatGradient_sq {Ω : Type*} [Fintype Ω]
    {I T E : Ω → Type*} [∀ z, Fintype (I z)] [∀ z, DecidableEq (I z)] [∀ z, Fintype (E z)]
    (G : ∀ z, DirectedNetwork (I z) (T z) (E z)) (w : Ω → ℝ) (hw : ∀ z, 0 ≤ w z)
    (D : ∀ z, I z → ℝ) (hD : ∀ z i, 0 ≤ D z i) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : (∑ z, w z * ∑ i, (D z i)^20) ≤ A)
    {t : ℝ} (ht : 0 < t)
    (htrace : (∑ z, w z * ((G z).groundedHeat t).trace) ≤ B * t^(-(4/3) : ℝ)) :
    t⁻¹ * (∑ z, w z * ∑ i, D z i * (G z).groundedHeat t i i) ≤
      (A^(1/20 : ℝ) * B^(19/20 : ℝ)) * t^(-(34/15) : ℝ) := by
  let S := Σ z, I z
  let W (x : S) := w x.1
  let d (x : S) := D x.1 x.2
  let k (x : S) := (G x.1).groundedHeat t x.2 x.2
  have h := weighted_heat_diagonal_bound W d k (fun x => hw x.1) (fun x => hD x.1 x.2)
    (fun x => (G x.1).groundedHeat_diag ht.le x.2)
  have htM : 0 ≤ ∑ x : S, W x * k x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hw x.1) ((G x.1).groundedHeat_diag ht.le x.2).1
  have htD : 0 ≤ ∑ x : S, W x * (d x)^20 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hw x.1) (pow_nonneg (hD x.1 x.2) _)
  have hsumD : (∑ x : S, W x * (d x)^20) ≤ A := by
    simpa only [S, W,d,Fintype.sum_sigma, Finset.mul_sum] using hM
  have hsumM : (∑ x : S, W x * k x) ≤ B * t^(-(4/3) : ℝ) := by
    simpa only [S, W,k,Fintype.sum_sigma, Matrix.trace, Matrix.diag_apply, Finset.mul_sum] using htrace
  have hsum : (∑ z, w z * ∑ i, D z i * (G z).groundedHeat t i i) = ∑ x : S, W x * d x * k x := by
    simp only [S,W,d,k,Fintype.sum_sigma, Finset.mul_sum, mul_assoc]
  rw [hsum]
  refine mul_le_mul_of_nonneg_left (h.trans (mul_le_mul
    (Real.rpow_le_rpow htD hsumD (by norm_num)) (Real.rpow_le_rpow htM hsumM (by norm_num))
    (Real.rpow_nonneg htM _) (Real.rpow_nonneg hA _))) (inv_nonneg.mpr ht.le) |>.trans_eq ?_
  rw [Real.mul_rpow hB (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
  rw [show (-(4/3) : ℝ) * (19/20) = -(19/15) by norm_num, ← Real.rpow_neg_one t]
  rw [show t ^ (-1 : ℝ) * (A^(1/20 : ℝ) * (B^(19/20 : ℝ) * t^(-(19/15) : ℝ))) =
      (A^(1/20 : ℝ) * B^(19/20 : ℝ)) * (t^(-1 : ℝ) * t^(-(19/15) : ℝ)) by ring]
  rw [← Real.rpow_add ht]
  norm_num

/-- The fixed interpolation exponents in (15). This is the
normalized L^(17/8) norm, with the same weights in both endpoint norms. -/
theorem heatGradient_interpolation {S : Type*} [Fintype S] (mass : S → ℝ)
    (hm : ∀ z, 0 ≤ mass z) (f : S → ℝ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {t : ℝ} (ht : 0 < t)
    (h₂ : (∑ z, mass z * |f z|^2) ≤ A * t^(-(34/15) : ℝ))
    (h₂₀ : (∑ z, mass z * |f z|^20) ≤ B) :
    (∑ z, mass z * |f z|^(17/8 : ℝ))^(8/17 : ℝ) ≤
      (A^(143/306 : ℝ) * B^(1/306 : ℝ)) * t^(-(143/135) : ℝ) := by
  let a z := |f z|^(2 * (143/144) : ℝ)
  let b z := |f z|^(20 / 144 : ℝ)
  have hc : Real.HolderConjugate (144/143 : ℝ) 144 := by
    norm_num [Real.HolderConjugate, Real.holderTriple_iff]
  have H := weighted_holder mass a b hm
    (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    (by norm_num) (by norm_num) hc (by norm_num)
  have ha (z : S) : (a z)^(144/143 : ℝ) = |f z|^2 := by
    dsimp [a]
    rw [← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have hb (z : S) : (b z)^(144 : ℝ) = |f z|^20 := by
    dsimp [b]
    rw [← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have hab (z : S) : mass z * a z * b z = mass z * |f z|^(17/8 : ℝ) := by
    rw [mul_assoc]
    dsimp [a,b]
    rw [← Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num) (by norm_num)]
    norm_num
  simp only [ha,hb,hab, show (1 / (144/143) : ℝ) = 143/144 by norm_num] at H
  have H' := H.trans (mul_le_mul
    (Real.rpow_le_rpow (Finset.sum_nonneg fun z _ => mul_nonneg (hm z) (sq_nonneg _)) h₂ (by norm_num))
    (Real.rpow_le_rpow (Finset.sum_nonneg fun z _ => mul_nonneg (hm z) (by positivity)) h₂₀ (by norm_num))
    (Real.rpow_nonneg (Finset.sum_nonneg fun z _ => mul_nonneg (hm z) (by positivity)) _)
    (by positivity))
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun z _ => mul_nonneg (hm z) (by positivity)) H'
    (by norm_num : 0 ≤ (8/17 : ℝ))).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul hB, Real.mul_rpow hA (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
  norm_num
  ring

end
end LorentzMirror.Moments
