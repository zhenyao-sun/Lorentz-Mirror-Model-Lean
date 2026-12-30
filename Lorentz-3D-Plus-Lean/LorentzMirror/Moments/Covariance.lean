import LorentzMirror.Moments.Dirichlet
import Mathlib.Analysis.SpecificLimits.Basic

open Filter
open scoped BigOperators Topology

namespace LorentzMirror.Moments

noncomputable section

variable {E F : Type*} [Fintype E] [Fintype F]

def sqMass (h : E → ℝ) : ℝ := ∑ e, (h e) ^ 2

theorem sqMass_nonneg (h : E → ℝ) : 0 ≤ sqMass h :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Absorb the small Gram contribution in the signed covariance estimate.
The (v_j) are rows of the Gram factor. The initial finite-dimensional
bound need not be uniform in the graph size. -/
theorem absorb_signed_covariance (Q : (E → ℝ) → ℝ) (v : F → E → ℝ) {A K : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hsmall : ∀ e, ∑ j, (v j e) ^ 2 ≤ 1 / 2)
    (hbase : ∀ h, Q h ≤ K * sqMass h)
    (hstep : ∀ h, Q h ≤ A * sqMass h + ∑ j, Q (fun e => h e * v j e)) :
    ∀ h, Q h ≤ 2 * A * sqMass h := by
  have hv (h : E → ℝ) : (∑ j, sqMass (fun e => h e * v j e)) ≤ sqMass h / 2 := by
    unfold sqMass
    simp_rw [mul_pow]
    rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (by simpa using hsmall e) (sq_nonneg _)
  let c : ℕ → ℝ := fun n => 2 * A + K * (1 / 2 : ℝ) ^ n
  have hc (n : ℕ) : 0 ≤ c n := by dsimp [c]; positivity
  have hcb (n : ℕ) (h : E → ℝ) : Q h ≤ c n * sqMass h := by
    induction n generalizing h with
    | zero =>
      apply (hbase h).trans
      apply mul_le_mul_of_nonneg_right _ (sqMass_nonneg h)
      dsimp [c]
      nlinarith
    | succ n ih =>
      calc
        _ ≤ A * sqMass h + ∑ j, Q (fun e => h e * v j e) := hstep h
        _ ≤ A * sqMass h + ∑ j, c n * sqMass (fun e => h e * v j e) :=
          add_le_add_right (Finset.sum_le_sum fun j _ => ih _) _
        _ ≤ A * sqMass h + c n * (sqMass h / 2) := by
          rw [← Finset.mul_sum]
          exact add_le_add_right (mul_le_mul_of_nonneg_left (hv h) (hc n)) _
        _ = c (n + 1) * sqMass h := by
          simp only [c, pow_succ]
          ring
  have hlim : Tendsto c atTop (𝓝 (2 * A)) := by
    have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [c] using tendsto_const_nhds.add (tendsto_const_nhds.mul hp)
  intro h
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim.mul_const (sqMass h))
    (fun n => hcb n h)

end

end LorentzMirror.Moments
