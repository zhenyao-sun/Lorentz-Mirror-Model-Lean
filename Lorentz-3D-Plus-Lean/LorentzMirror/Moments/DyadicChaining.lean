import LorentzMirror.Moments.PathCompactness
import Mathlib.Analysis.SpecificLimits.Basic

open Filter
open scoped BigOperators Topology

namespace LorentzMirror.Moments

variable {X E : Type*} [MetricSpace X] [MetricSpace E]

/-- The path from the `j`th approximation to its limit costs the tail of a
geometrically summable sequence of approximation errors. -/
theorem dist_limit_le_of_geometric_steps {u : ℕ → E} {z : E} (hu : Tendsto u atTop (𝓝 z))
    {ρ L : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hL : 0 ≤ L)
    (hstep : ∀ j, dist (u j) (u (j + 1)) ≤ L * ρ ^ j) (j : ℕ) :
    dist (u j) z ≤ L * ρ ^ j / (1 - ρ) := by
  have hfinite (n : ℕ) : dist (u j) (u (j + n)) ≤ ∑ k ∈ Finset.range n, L * ρ ^ (j + k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have ht := dist_triangle (u j) (u (j + n)) (u (j + n + 1))
      exact ht.trans (add_le_add ih (hstep (j + n)))
  have hs : Summable (fun k : ℕ => L * ρ ^ (j + k)) := by
    simp only [pow_add, ← mul_assoc]
    exact (summable_geometric_of_lt_one hρ hρ').mul_left _
  have hsum : (∑' k : ℕ, L * ρ ^ (j + k)) = L * ρ ^ j / (1 - ρ) := by
    simp_rw [pow_add, ← mul_assoc]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hρ hρ', div_eq_mul_inv]
  have hc : Continuous (fun z : E => dist (u j) z) := continuous_const.dist continuous_id
  have hf := hc.continuousAt.tendsto.comp (hu.comp (tendsto_add_atTop_nat j))
  apply le_of_tendsto' (by simpa [add_comm] using hf)
  intro n
  rw [← hsum]
  exact (hfinite n).trans (hs.sum_le_tsum _ (fun k _ => mul_nonneg hL (pow_nonneg hρ _)))

/-- Compare two points at any level at which their approximants are
neighbors. This is the deterministic chaining step, separate from the
probability of the dyadic increment event. -/
theorem compare_of_geometric_approximations
    {f : X → E} {a : ℕ → X → X} (hf : Continuous f)
    (ha : ∀ x, Tendsto (fun j => a j x) atTop (𝓝 x))
    {ρ L : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hL : 0 ≤ L)
    (hlocal : ∀ j x, dist (f (a j x)) (f (a (j + 1) x)) ≤ L * ρ ^ j)
    {x y : X} {j : ℕ} (hneighbor : dist (f (a j x)) (f (a j y)) ≤ L * ρ ^ j) :
    dist (f x) (f y) ≤ L * ρ ^ j + 2 * (L * ρ ^ j / (1 - ρ)) := by
  have hx := dist_limit_le_of_geometric_steps (hf.continuousAt.tendsto.comp (ha x))
    hρ hρ' hL (fun k => hlocal k x) j
  have hy := dist_limit_le_of_geometric_steps (hf.continuousAt.tendsto.comp (ha y))
    hρ hρ' hL (fun k => hlocal k y) j
  change dist (f (a j x)) (f x) ≤ _ at hx
  change dist (f (a j y)) (f y) ≤ _ at hy
  have hx' := dist_triangle (f x) (f (a j x)) (f y)
  have hy' := dist_triangle (f (a j x)) (f (a j y)) (f y)
  rw [dist_comm (f x) (f (a j x))] at hx'
  linarith

end LorentzMirror.Moments
