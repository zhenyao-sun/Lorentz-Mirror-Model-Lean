import LorentzMirror.Escape.Retention.FaceCurrent
import Mathlib.Data.Finset.Card

namespace LorentzMirror.Retention

open scoped Classical BigOperators

variable {I : Type*} [Fintype I]

/-- At most the sum of the two numbers of missing ports is lost when
requiring a port to be complete on both sides of a common face. -/
theorem sharedFace_card (left right : Finset I) :
    Fintype.card I ≤ (left ∩ right).card +
      ((Finset.univ \ left).card + (Finset.univ \ right).card) := by
  classical
  have hun := Finset.card_union_add_card_inter left right
  have hleft := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ left)
  have hright := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ right)
  have hcap := Finset.card_le_univ (left ∪ right)
  rw [Finset.card_univ] at hleft hright
  omega

/-- Compare two means through the same complete ports. Each port has
one common test value, and each side supplies its own pointwise
squared error budget at that port. -/
theorem sharedFace_mean_sq_le (ports : Finset I) (hne : ports.Nonempty)
    (u : I → ℝ) (a b : ℝ) (leftError rightError : I → ℝ)
    (hleft : ∀ i ∈ ports, (u i - a)^2 ≤ leftError i)
    (hright : ∀ i ∈ ports, (u i - b)^2 ≤ rightError i) :
    (a-b)^2 ≤ (2 * ((∑ i ∈ ports, leftError i) + ∑ i ∈ ports, rightError i)) /
      (ports.card : ℝ) := by
  have hcard : (0 : ℝ) < ports.card := by exact_mod_cast hne.card_pos
  apply (le_div_iff₀ hcard).mpr
  have hsum : (∑ i ∈ ports, (a - b)^2) ≤
      ∑ i ∈ ports, 2 * (leftError i + rightError i) := by
    refine Finset.sum_le_sum fun i hi => ?_
    calc
      _ ≤ 2 * ((u i - a)^2 + (u i - b)^2) := by
        nlinarith [sq_nonneg (2*u i-a-b)]
      _ ≤ _ := by
        gcongr
        exacts [hleft i hi, hright i hi]
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm (ports.card : ℝ),
    ← Finset.mul_sum,Finset.sum_add_distrib] using hsum

/-- A face average may be tested against its cell mean at reciprocal
port count times the sum of the available squared errors. -/
theorem faceAverage_sub_sq_le (ports : Finset I) (hne : ports.Nonempty)
    (u : I → ℝ) (a : ℝ) (error : I → ℝ)
    (herr : ∀ i ∈ ports, (u i - a)^2 ≤ error i) :
    ((∑ i ∈ ports, u i)/(ports.card : ℝ) - a)^2 ≤
      (∑ i ∈ ports, error i)/(ports.card : ℝ) := by
  let n : ℝ := ports.card
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast hne.card_pos
  have hsum : (∑ i ∈ ports, (u i - a)) = (∑ i ∈ ports, u i) - n * a := by
    simp [Finset.sum_sub_distrib,n]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq ports (fun i => u i - a) (fun _ => (1 : ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul] at hcs
  have hbound : (∑ i ∈ ports, (u i - a))^2 ≤ n * ∑ i ∈ ports, error i := by
    rw [mul_comm]
    exact hcs.trans (mul_le_mul_of_nonneg_right (Finset.sum_le_sum herr) hn.le)
  change ((∑ i ∈ ports, u i)/n - a)^2 ≤ _
  rw [show (∑ i ∈ ports, u i)/n - a = (∑ i ∈ ports, (u i - a))/n by
    rw [hsum]
    field_simp]
  rw [div_pow]
  change _ ≤ _ / n
  apply (div_le_div_iff₀ (by positivity : 0 < n^2) hn).mpr
  nlinarith [mul_le_mul_of_nonneg_right hbound hn.le]

end LorentzMirror.Retention
