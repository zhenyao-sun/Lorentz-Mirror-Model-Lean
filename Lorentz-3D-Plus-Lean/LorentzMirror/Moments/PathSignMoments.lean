import LorentzMirror.Moments.Sampling
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace LorentzMirror.Moments.CutVolume

variable {d : ℕ} (V : CutVolume d) (ω : Environment d)

def realSign (b : Bool) : ℝ := if b then 1 else -1

noncomputable def coinSign (e : V.PathRepresentative ω) (c : V.PathCoins ω) : ℝ :=
  realSign (c e)

theorem coinSign_mean_zero (e : V.PathRepresentative ω) :
    (∫ c, V.coinSign ω e c ∂V.pathCoinLaw ω) = 0 := by
  classical
  have hm : Measurable (fun c : V.PathCoins ω => c e) := measurable_pi_apply e
  change (∫ c, realSign (c e) ∂V.pathCoinLaw ω) = 0
  rw [← integral_map hm.aemeasurable (f := realSign)
    ((measurable_of_countable realSign).aestronglyMeasurable),
    pathCoinLaw, Measure.pi_map_eval]
  simp only [measure_univ, Finset.prod_const_one, one_smul]
  rw [integral_bernoulliMeasure]
  norm_num [realSign]

open Classical in
/-- On the law conditioned on the whole physical sample, distinct full
path signs have zero covariance, and each sign has second moment one. -/
theorem coinSign_orthogonal (e f : V.PathRepresentative ω) :
    (∫ c, V.coinSign ω e c * V.coinSign ω f c ∂V.pathCoinLaw ω) =
      if e = f then 1 else 0 := by
  classical
  by_cases h : e = f
  · subst f
    have hone (c : V.PathCoins ω) :
        V.coinSign ω e c * V.coinSign ω e c = 1 := by
      unfold coinSign realSign
      cases c e <;> norm_num
    simp [hone]
  · have hi := (V.independent_pathCoins ω).indepFun h
    have hind : (V.coinSign ω e) ⟂ᵢ[V.pathCoinLaw ω] (V.coinSign ω f) :=
      hi.comp (measurable_of_countable realSign) (measurable_of_countable realSign)
    have hm (a : V.PathRepresentative ω) : AEStronglyMeasurable (V.coinSign ω a) (V.pathCoinLaw ω) :=
      ((measurable_of_countable realSign).comp (measurable_pi_apply a)).aestronglyMeasurable
    rw [hind.integral_fun_mul_eq_mul_integral (hm e) (hm f),
      V.coinSign_mean_zero, V.coinSign_mean_zero, mul_zero, ite_eq_right h]

end LorentzMirror.Moments.CutVolume
