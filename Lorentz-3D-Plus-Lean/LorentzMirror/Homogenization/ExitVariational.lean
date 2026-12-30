import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Closure
import Mathlib.Tactic.Linarith

open Filter Set
open scoped InnerProductSpace Topology

namespace LorentzMirror.Homogenization

/-- The integrated prediction variance is determined by its variational
tests on any dense class. In the rooted-network passage the dense class
consists of bounded functions of finite observed path prefixes. -/
theorem variance_le_of_dense_tests {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} (hd : Dense S) (u : H) (bound : ℝ)
    (h : ∀ g ∈ S, 2 * ⟪u, g⟫_ℝ - ‖g‖ ^ 2 ≤ bound) : ‖u‖ ^ 2 ≤ bound := by
  let F (g : H) : ℝ := 2 * ⟪u, g⟫_ℝ - ‖g‖ ^ 2
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  have hclosed : IsClosed {g | F g ≤ bound} :=
    isClosed_le hF continuous_const
  have hself : F u ≤ bound :=
    closure_minimal h hclosed (hd u)
  change 2 * ⟪u, u⟫_ℝ - ‖u‖ ^ 2 ≤ bound at hself
  rw [real_inner_self_eq_norm_sq] at hself
  linarith

/-- Pass the finite variance bounds by evaluating one test at a time. The
finitely observed approximations can have different spaces and need only
convergence of the corresponding scalar expressions. -/
theorem variance_le_of_test_limits {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {l : Filter ι} [l.NeBot]
    {S : Set H} (hd : Dense S) (u : H) (bound : ℝ) {B : ι → ℝ}
    (hB : Tendsto B l (𝓝 bound))
    (h : ∀ g ∈ S, ∃ F : ι → ℝ, Tendsto F l (𝓝 (2 * ⟪u, g⟫_ℝ - ‖g‖ ^ 2)) ∧
      ∀ᶠ i in l, F i ≤ B i) :
    ‖u‖ ^ 2 ≤ bound := by
  apply variance_le_of_dense_tests hd u bound
  intro g hg
  obtain ⟨F, hF, hle⟩ := h g hg
  exact le_of_tendsto_of_tendsto hF hB hle

end LorentzMirror.Homogenization
