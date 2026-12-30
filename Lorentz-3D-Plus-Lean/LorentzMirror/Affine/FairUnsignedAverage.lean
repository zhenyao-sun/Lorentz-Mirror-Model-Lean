import LorentzMirror.Affine.FairSplitPhysicalNorm
import LorentzMirror.Escape.Retention.FairExposureAverage

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Affine.CutVolume

open Moments Retention

variable {d : ℕ} (V : Moments.CutVolume d) (core : Finset (Site d))

/-- Average the conditional signed split over oriented observations
on an unsigned fibre of the actual fair profile. The unsigned weight
may be the indicator of the fibre. The bound is integrated over the
same profile, so a dependence on the observed directions is retained. -/
theorem fairUnsigned_average_split (p : ℝ) {E T : Type*} [Fintype E] [Fintype T]
    (j : ∀ w : MarkedProfile V.sites d, E → V.Jump (profileEnvironment V.sites w) core)
    (w : MarkedProfile V.sites d → E → ℝ) (unsigned : MarkedProfile V.sites d → ℝ)
    (observe : FairProfile V.sites V.cuts → T) (dual : FairProfile V.sites V.cuts → ℝ) :
    let μ := fairProfileLaw V.sites V.cuts p
    let sign (a : FairProfile V.sites V.cuts) (e : E) :=
      let ω := profileEnvironment V.sites a.1
      let s := V.pathSignsOfHalfSigns ω a.2
      Moments.CutVolume.realSign ((V.orientationFromSigns ω core s).forward (j a.1 e))
    let splitResidual (a : FairProfile V.sites V.cuts) :=
      let ω := profileEnvironment V.sites a.1
      unsigned a.1 * ((∑ q : V.PathRepresentative ω,
        (∑ e, if fullPathLabel V ω core (j a.1 e) = q then w a.1 e * sign a e else 0)^2) -
        (∑ e, (w a.1 e)^2) - dual a)
    (∀ t, let F := (Finset.univ : Finset (FairProfile V.sites V.cuts)).filter (fun a => observe a = t)
      μ F ≠ 0 → (∑ a ∈ F, (μ[{a} | (F : Set _)]).toReal * splitResidual a) ≤ 0) →
    (∫ a, unsigned a.1 * (∑ e, w a.1 e * sign a e)^2 ∂μ) ≤
      ∫ a, unsigned a.1 * ((∑ e, (w a.1 e)^2) + dual a) ∂μ := by
  intro μ sign splitResidual hsplit
  have hi (f : FairProfile V.sites V.cuts → ℝ) : Integrable f μ :=
    (SimpleFunc.ofFinite f).integrable_of_isFiniteMeasure
  have hsum := fairProfile_annealed_le_of_fibres V.sites V.cuts p observe splitResidual
    (fun _ => 0) hsplit
  simp only [mul_zero,Finset.sum_const_zero] at hsum
  have hint : (∫ a, splitResidual a ∂μ) ≤ 0 := by
    rw [integral_fintype (hi splitResidual)]
    exact hsum
  let f (a : FairProfile V.sites V.cuts) := unsigned a.1 *
    ∑ q : V.PathRepresentative (profileEnvironment V.sites a.1),
      (∑ e, if fullPathLabel V (profileEnvironment V.sites a.1) core (j a.1 e) = q
        then w a.1 e * sign a e else 0)^2
  let g (a : FairProfile V.sites V.cuts) := unsigned a.1 * ((∑ e, (w a.1 e)^2) + dual a)
  have he : splitResidual = fun a => f a - g a := by
    funext a
    unfold splitResidual f g
    ring
  rw [he,integral_sub (hi f) (hi g),sub_nonpos] at hint
  rw [fairProfile_signed_average_eq_pathMass V core p j w unsigned]
  exact hint

end LorentzMirror.Affine.CutVolume
