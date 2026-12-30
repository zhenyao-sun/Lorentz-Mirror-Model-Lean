import LorentzMirror.Homogenization.PhysicalFluxGlobalTaylor
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Set MeasureTheory
open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

/-- Restrict a smooth spatial test to the affine segment between two
physical positions. The bound scales with the actual displacement. -/
theorem affineLine_iteratedDeriv_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {n : ℕ}
    (hf : ContDiff ℝ n f) (x a : E) (M : ℝ)
    (hM : ∀ u, ‖iteratedFDeriv ℝ n f u‖ ≤ M) (t : ℝ) :
    ‖iteratedDeriv n (fun s : ℝ => f (x+s • a)) t‖ ≤ M * ‖a‖^n := by
  let A : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight a
  let g (y : E) := f (x+y)
  have hg : ContDiff ℝ n g := hf.comp (contDiff_const.add contDiff_id)
  change ‖iteratedDeriv n (g ∘ A) t‖ ≤ _
  rw [iteratedDeriv_eq_iteratedFDeriv,
    A.iteratedFDeriv_comp_right hg t (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hA : A 1 = a := by simp [A]
  simp_rw [hA]
  have hD : ‖iteratedFDeriv ℝ n g (A t)‖ ≤ M := by
    simpa only [g,iteratedFDeriv_comp_add_left] using hM (x+A t)
  exact ((iteratedFDeriv ℝ n g (A t)).le_opNorm (fun _ => a)).trans (by
    simpa using mul_le_mul_of_nonneg_right hD (pow_nonneg (norm_nonneg a) n))

/-- A third derivative bound on the spatial test gives the
cubic trapezoid error on a full jump segment, in physical units. -/
theorem smoothFlux_headTrapezoid_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ 3 f) (x a : E) (M₃ : ℝ)
    (hM : ∀ u, ‖iteratedFDeriv ℝ 3 f u‖ ≤ M₃)
    (uy u₀x u₀y : ℂ) (hu : ‖uy‖ ≤ 1) :
    let α := fderiv ℝ f x a
    let β := fderiv ℝ f (x+a) a
    ‖2 * ((f (x+a) : ℂ) - (f x : ℂ)) * uy -
      ((α : ℂ) * (u₀y - u₀x) + ((α : ℂ) * u₀x + (β : ℂ) * u₀y))‖ ≤
      M₃ * ‖a‖^3 / 6 + (|α| + |β|) * ‖uy-u₀y‖ := by
  let g (t : ℝ) := f (x+t • a)
  let dg := deriv g
  have hg : ContDiff ℝ 3 g := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hdg : ContDiff ℝ 2 dg := (contDiff_succ_iff_deriv.mp hg).2.2
  have hd (t : ℝ) : HasDerivAt g (fderiv ℝ f (x+t • a) a) t := by
    have he : HasDerivAt (fun s : ℝ => x+s • a) a t := by
      simpa using ((hasDerivAt_id t).smul_const a).const_add x
    exact ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt t he)
  have hG (t : ℝ) : HasDerivAt g (dg t) t := by
    simpa only [dg,(hd t).deriv] using hd t
  have hM₃ : 0 ≤ M₃ := (norm_nonneg _).trans (hM x)
  have hbound (t : ℝ) : |iteratedDerivWithin 2 dg (Icc (0 : ℝ) 1) t| ≤ M₃ * ‖a‖ ^ 3 := by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1)) hdg.contDiffAt ht]
      change |iteratedDeriv 2 (deriv g) t| ≤ _
      rw [← iteratedDeriv_succ']
      exact affineLine_iteratedDeriv_bound hf x a M₃ hM t
    · rw [show (2 : ℕ) = 1+1 by decide,iteratedDerivWithin_succ,
        derivWithin_zero_of_notMem_closure (by simpa only [isClosed_Icc.closure_eq] using ht)]
      simpa only [abs_zero] using mul_nonneg hM₃ (pow_nonneg (norm_nonneg a) 3)
  have hquad (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      derivWithin dg (Icc (0 : ℝ) 1) t = deriv dg t :=
    ((hdg.differentiable (by norm_num)).differentiableAt.hasDerivAt.hasDerivWithinAt).derivWithin
      ((uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1)) t ht)
  have hc : Continuous (fun t => |deriv dg t|) := (hdg.continuous_deriv (by norm_num)).abs
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc.continuousOn
  have hE := physicalFlux_headTrapezoid_error g dg |deriv dg t| (M₃ * ‖a‖^3)
    (fun t _ => hG t) hdg.contDiffOn (fun s hs => by rw [hquad s hs]; exact ht hs)
    hbound u₀x u₀y uy hu
  simpa only [g,dg,(hd 0).deriv,(hd 1).deriv,zero_smul,add_zero,one_smul] using hE

/-- First-order expansion of a gradient component at the true tail,
with the squared physical displacement error used in the current term. -/
theorem smoothFlux_headDerivative_remainder {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ContDiff ℝ 2 f) (x a : E) (M : ℝ)
    (hM : ∀ u, ‖iteratedFDeriv ℝ 2 f u‖ ≤ M) :
    ‖f (x+a) - f x - fderiv ℝ f x a‖ ≤ M * ‖a‖^2 := by
  let g (t : ℝ) := f (x+t • a)
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hd (t : ℝ) : HasDerivAt g (fderiv ℝ f (x+t • a) a) t := by
    have he : HasDerivAt (fun s : ℝ => x+s • a) a t := by
      simpa using ((hasDerivAt_id t).smul_const a).const_add x
    exact (hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt t he
  have hdg : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hbound (t : ℝ) : ‖deriv (deriv g) t‖ ≤ M * ‖a‖^2 := by
    rw [← iteratedDeriv_one (f := g),← iteratedDeriv_succ]
    exact affineLine_iteratedDeriv_bound hf x a M hM t
  have hL (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖deriv g t - deriv g 0‖ ≤ M * ‖a‖^2 := by
    have hder (s : ℝ) := ((hdg.differentiable (by norm_num)).differentiableAt (x := s)).hasDerivAt
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s (_ : s ∈ Icc (0 : ℝ) 1) => (hder s).hasDerivWithinAt)
      (fun s _ => hbound s) t ht
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left ht.2 (le_trans (norm_nonneg _) (hbound 0)))
  let r (t : ℝ) := g t - t • deriv g 0
  have hr (t : ℝ) : HasDerivAt r (deriv g t - deriv g 0) t := by
    have he : HasDerivAt g (deriv g t) t := by simpa only [(hd t).deriv] using hd t
    change HasDerivAt (g - fun s : ℝ => s • deriv g 0) _ t
    simpa only [id_eq,one_smul] using he.sub ((hasDerivAt_id t).smul_const (deriv g 0))
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hr t).hasDerivWithinAt) (fun t ht => hL t (Ico_subset_Icc_self ht))
  simpa only [r,g,one_smul,zero_smul,add_zero,sub_zero,(hd 0).deriv,sub_right_comm] using h

end LorentzMirror.Homogenization
