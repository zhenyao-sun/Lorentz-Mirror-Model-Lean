import LorentzMirror.Moments.AnnealedHeatCurrent
import LorentzMirror.Moments.HeatIntegralMoment

namespace LorentzMirror.Moments

open DirectedNetwork
open scoped Classical BigOperators Matrix

variable {Ω : Type*} [Fintype Ω]
    {I T E : Ω → Type*} [∀ z, Fintype (I z)] [∀ z, DecidableEq (I z)] [∀ z, Fintype (E z)]
    (G : ∀ z, DirectedNetwork (I z) (T z) (E z)) (hg : ∀ z, (G z).ReachesGround)
    (u : ∀ z, I z → ℝ) (m : Ω → ℝ) (hm : ∀ z, 0 ≤ m z)

noncomputable def heatEdgeCurrent (t : ℝ) (z : Ω) (e : E z) : ℝ :=
  (G z).gradient (zeroExtend ((G z).groundedHeat t *ᵥ u z)) e

include hg hm in
/-- The quantitative resolvent bounds with the exponents of (15).
The same finite environment and edge weights are used for the heat
moments, the full resolvent gradient, and the integral tail. -/
theorem heatCurrent_resolvent_exponents (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₂ : ∀ t ≥ 1, (∑ z, m z * ∑ e, |heatEdgeCurrent G u t z e|^2) ≤
      A * t^(-(34/15) : ℝ))
    (h₂₀ : ∀ t ≥ 0, (∑ z, m z * ∑ e, |heatEdgeCurrent G u t z e|^20) ≤ B) :
    let volume := ∑ z, m z * (Fintype.card (E z) : ℝ)
    (∑ z, m z * ∑ e, |(G z).gradient (zeroExtend ((G z).heatTailPotential (u z) 0)) e|^(17/8 : ℝ))
        ^(8/17 : ℝ) ≤
      (volume + B)^(8/17 : ℝ) + (A^(143/306 : ℝ) * B^(1/306 : ℝ)) / (143/135 - 1) ∧
    ∀ t ≥ 1,
      (∑ z, m z * ∑ e, |(G z).gradient (zeroExtend ((G z).heatTailPotential (u z) t)) e|^(2 : ℝ))
          ^(1/2 : ℝ) ≤
        (A^(1/2 : ℝ) / (17/15 - 1)) * t^(-(2/15) : ℝ) := by
  intro volume
  let S := Σ z, E z
  let weight (x : S) := m x.1
  refine ⟨?_,?_⟩
  · rw [show (8/17 : ℝ) = 1/(17/8 : ℝ) by norm_num]
    apply weighted_groundedInverse_gradient_norm_le G hg u m hm (by norm_num : (1 : ℝ) ≤ 17/8)
      (by norm_num : (1 : ℝ) < 143/135)
    · intro t ht
      apply Real.rpow_le_rpow
      · exact Finset.sum_nonneg fun z _ => mul_nonneg (hm z)
          (Finset.sum_nonneg fun e _ => Real.rpow_nonneg (abs_nonneg _) _)
      · calc
          _ ≤ ∑ z, m z * ∑ e, (1 + |heatEdgeCurrent G u t z e|^20) := by
            apply Finset.sum_le_sum
            intro z _
            apply mul_le_mul_of_nonneg_left _ (hm z)
            apply Finset.sum_le_sum
            intro e _
            exact show |heatEdgeCurrent G u t z e|^(17/8 : ℝ) ≤ 1 + |heatEdgeCurrent G u t z e|^20 from by
              let x := |heatEdgeCurrent G u t z e|
              have hx : 0 ≤ x := abs_nonneg _
              have hbound : x^(17/8 : ℝ) ≤ 1 + x^20 := by
                by_cases he : x ≤ 1
                · exact (Real.rpow_le_rpow hx he (by norm_num)).trans (by
                    rw [Real.one_rpow]; linarith [pow_nonneg hx 20])
                · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge he)
                    (show (17/8 : ℝ) ≤ 20 by norm_num)).trans (by
                      rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                      linarith)
              exact hbound
          _ ≤ volume + B := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              mul_one, mul_add, volume]
            exact add_le_add le_rfl (h₂₀ t ht.1.le)
      · norm_num
    · intro t ht
      have H := heatGradient_interpolation weight (fun x => hm x.1)
        (fun x => heatEdgeCurrent G u t x.1 x.2) A B hA hB (by linarith)
        (by simpa only [S,weight,Fintype.sum_sigma,Finset.mul_sum] using h₂ t ht.le)
        (by simpa only [S,weight,Fintype.sum_sigma,Finset.mul_sum] using h₂₀ t (by linarith))
      simpa only [S,weight,Fintype.sum_sigma,Finset.mul_sum,heatEdgeCurrent,
        show (8/17 : ℝ) = 1/(17/8 : ℝ) by norm_num] using H
  · intro t ht
    rw [show (-(2/15) : ℝ) = 1 - (17/15) by norm_num]
    apply weighted_heatTailPotential_norm_le G hg u m hm (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 : ℝ) < 17/15) (Real.rpow_nonneg hA _) (by linarith)
    intro s hs
    have hspec := Real.rpow_le_rpow
      (show 0 ≤ ∑ z, m z * ∑ e, |heatEdgeCurrent G u s z e|^2 from
        Finset.sum_nonneg fun z _ => mul_nonneg (hm z) (Finset.sum_nonneg fun e _ => sq_nonneg _))
      (h₂ s (ht.trans hs.le)) (by norm_num : (0 : ℝ) ≤ 1/2)
    rw [Real.mul_rpow hA (Real.rpow_nonneg (by linarith : 0 ≤ s) _),
      ← Real.rpow_mul (by linarith : 0 ≤ s), show (-(34/15) : ℝ)*(1/2) = -(17/15) by norm_num] at hspec
    simpa only [heatEdgeCurrent, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hspec

end LorentzMirror.Moments
