import LorentzMirror.Moments.Dirichlet
import Mathlib.Analysis.InnerProductSpace.Dual

namespace LorentzMirror.Moments

open scoped BigOperators ENNReal

variable {I E : Type*} [Fintype E]

/-- Represent a functional controlled by a finite gradient seminorm
on the image of that gradient. The bound holds even with a
nontrivial kernel, so only the selected old edges are used. -/
theorem gradient_representer (gradient : (I → ℝ) →ₗ[ℝ] (E → ℝ))
    (f : (I → ℝ) →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ u, (f u)^2 ≤ C * ∑ e, (gradient u e)^2) :
    ∃ r : E → ℝ, (∑ e, (r e)^2) ≤ C ∧
      ∀ u, f u = ∑ e, r e * gradient u e := by
  let U := EuclideanSpace ℝ E
  let g : (I → ℝ) →ₗ[ℝ] U := ((WithLp.linearEquiv 2 ℝ (E → ℝ)).symm : (E → ℝ) →ₗ[ℝ] U).comp gradient
  have hg (u : I → ℝ) : ‖g u‖^2 = ∑ e, (gradient u e)^2 := EuclideanSpace.real_norm_sq_eq (g u)
  have hker : g.ker ≤ f.ker := by
    intro u hu
    have h := hbound u
    rw [← hg, LinearMap.mem_ker.mp hu, norm_zero, zero_pow (by decide), mul_zero] at h
    exact LinearMap.mem_ker.mpr (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
  let l : g.range →ₗ[ℝ] ℝ := (g.ker.liftQ f hker).comp g.quotKerEquivRange.symm.toLinearMap
  have hl (u : I → ℝ) (x : g.range) (hx : (x : U) = g u) : l x = f u := by
    have he : g.quotKerEquivRange (Submodule.Quotient.mk u) = x :=
      Subtype.ext ((g.quotKerEquivRange_apply_mk u).trans hx.symm)
    rw [← he]
    simp [l, Submodule.liftQ_apply]
  have hlbound (x : g.range) : ‖l x‖ ≤ √C * ‖x‖ := by
    obtain ⟨u, hu⟩ := x.property
    rw [hl u x hu.symm, Submodule.coe_norm, ← hu]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hC, hg, Real.norm_eq_abs, sq_abs]
    exact hbound u
  let L := l.mkContinuous (√C) hlbound
  have hL : ‖L‖ ≤ √C := l.mkContinuous_norm_le (by positivity) hlbound
  let r₀ := (InnerProductSpace.toDual ℝ g.range).symm L
  have hnorm : ‖r₀‖ ≤ √C :=
    ((InnerProductSpace.toDual ℝ g.range).symm.norm_map L).le.trans hL
  refine ⟨(r₀.val : U).ofLp, ?_, fun u => ?_⟩
  · rw [← EuclideanSpace.real_norm_sq_eq r₀.val, ← Submodule.coe_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm |>.trans_eq (Real.sq_sqrt hC)
  · let x : g.range := ⟨g u, u, rfl⟩
    have he : inner ℝ r₀ x = L x := InnerProductSpace.toDual_symm_apply
    rw [show L x = f u from hl u x rfl] at he
    have he' : inner ℝ (r₀.val : U) (g u) = f u := he
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at he'
    have hgu : (g u).ofLp = gradient u := rfl
    simpa only [hgu, star_trivial, mul_comm] using he'.symm

namespace DirectedNetwork

variable {T : Type*} (G : DirectedNetwork I T E)

/-- The actual old network may keep only selected complete-line and
shared-face jumps. Its gradient representer is supported exactly on
those selected old labels. -/
theorem restricted_gradient_representer (oldEdges : Finset E)
    (f : (I → ℝ) →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ u, (f u)^2 ≤ C * ∑ e ∈ oldEdges, (G.gradient (zeroExtend u) e)^2) :
    ∃ r : oldEdges → ℝ, (∑ e, (r e)^2) ≤ C ∧
      ∀ u, f u = ∑ e : oldEdges, r e * G.gradient (zeroExtend u) e := by
  classical
  let restr : (E → ℝ) →ₗ[ℝ] (oldEdges → ℝ) :=
    { toFun := fun u e => u e.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let grad := restr.comp (G.gradientLinear.comp extendLinear)
  apply gradient_representer grad f hC
  intro u
  change (f u)^2 ≤ C * ∑ e : oldEdges, (G.gradient (zeroExtend u) e)^2
  calc
    _ ≤ C * ∑ e ∈ oldEdges, (G.gradient (zeroExtend u) e)^2 := hbound u
    _ = _ := congrArg (fun t : ℝ => C * t)
      (Finset.sum_subtype oldEdges (fun _ => Iff.rfl) (fun e => (G.gradient (zeroExtend u) e)^2))

end DirectedNetwork
end LorentzMirror.Moments
