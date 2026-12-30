import LorentzMirror.Moments.PathSignMoments

open MeasureTheory
open scoped BigOperators

namespace LorentzMirror.Affine

open Moments

variable {d : ℕ} (V : CutVolume d) (ω : Environment d)

open Classical in
/-- Conditional on the full frozen realization, the second moment of any
signed linear flux is the sum of squared masses on entire terminal paths.
In particular, multiple sampled arrows of the same path may not be treated
as independent. Their reference signs are carried by the coefficients. -/
theorem integral_sq_pathSignedFlux (weight : V.PathRepresentative ω → ℝ) :
    (∫ c, (∑ e, weight e * V.coinSign ω e c)^2 ∂V.pathCoinLaw ω) =
      ∑ e, (weight e)^2 := by
  let summand (e f : V.PathRepresentative ω) (c : V.PathCoins ω) : ℝ :=
    (weight e * weight f) * (V.coinSign ω e c * V.coinSign ω f c)
  have hi (e f : V.PathRepresentative ω) : Integrable (summand e f) (V.pathCoinLaw ω) :=
    (SimpleFunc.ofFinite (summand e f)).integrable_of_isFiniteMeasure
  have he (c : V.PathCoins ω) :
      (∑ e, weight e * V.coinSign ω e c)^2 = ∑ e, ∑ f, summand e f c := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by simp only [summand]; ring
  simp only [he]
  rw [integral_finsetSum _ (fun e _ => integrable_finsetSum _ (fun f _ => hi e f))]
  simp_rw [integral_finsetSum _ (fun f _ => hi _ f), summand, integral_const_mul,
    V.coinSign_orthogonal]
  apply Finset.sum_congr rfl
  intro e _
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ e]
  simp [pow_two]

open Classical in
/-- Group arrow contributions by their actual path representative. This form
is suitable for the sign-linear part of the residual split. -/
theorem integral_sq_grouped_flux {E : Type*} [Fintype E]
    (path : E → V.PathRepresentative ω) (a : E → ℝ) :
    (∫ c, (∑ e, a e * V.coinSign ω (path e) c)^2 ∂V.pathCoinLaw ω) =
      ∑ r, (∑ e, if path e = r then a e else 0)^2 := by
  have he (c : V.PathCoins ω) :
      (∑ e, a e * V.coinSign ω (path e) c) =
        ∑ r, (∑ e, if path e = r then a e else 0) * V.coinSign ω r c := by
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp only [eq_comm (a := path e)]
    rw [Finset.sum_ite_eq' Finset.univ (path e)]
    simp
  simp_rw [he]
  exact integral_sq_pathSignedFlux V ω (fun r => ∑ e, if path e = r then a e else 0)

end LorentzMirror.Affine
