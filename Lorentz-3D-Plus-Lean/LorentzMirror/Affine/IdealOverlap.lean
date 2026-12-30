import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace LorentzMirror.Affine

/-- Two independent strings of uniform outgoing labels agree for all
`n` choices with probability `d⁻ⁿ`. The pair of strings is represented
by the uniform law on strings of pairs. -/
theorem uniform_branch_coincidence {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Fin d × Fin d))
      {a | ∀ j, (a j).1 = (a j).2}).toReal = ((d : ℝ) ^ n)⁻¹ := by
  classical
  let X := Fin n → Fin d × Fin d
  let same : Set X := {a | ∀ j, (a j).1 = (a j).2}
  let ef : same ≃ (Fin n → Fin d) :=
    { toFun := fun a j => (a.val j).1
      invFun := fun a => ⟨fun j => (a j, a j), by intro j; rfl⟩
      left_inv := by
        intro a
        apply Subtype.ext
        funext j
        exact Prod.ext rfl (a.property j)
      right_inv := fun _ => rfl }
  have hcard : Fintype.card same = d ^ n := by
    rw [Fintype.card_congr ef, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hfilterAny (dec : DecidablePred (· ∈ same)) :
      (@Finset.filter X (· ∈ same) dec Finset.univ).card = d ^ n := by
    have h := Fintype.card_of_subtype (@Finset.filter X (· ∈ same) dec Finset.univ)
      (by intro a; simp : ∀ a : X, a ∈ @Finset.filter X (· ∈ same) dec Finset.univ ↔ a ∈ same)
    have h' := @Fintype.card_congr _ _ (@Subtype.fintype X (· ∈ same) dec inferInstance) _ ef
    simpa using h.symm.trans h'
  change (Measure.uniformOfFinset (Finset.univ : Finset X) same).toReal = _
  rw [Measure.uniformOfFinset_apply, ENNReal.toReal_div]
  rw [hfilterAny, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Finset.card_univ]
  simp only [X, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul,
    mul_pow]
  have hdn : (0 : ℝ) < (d : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hd) n
  field_simp

/-- Quantitative solution of the two-walk split recurrence. The recurrence
separates the case when the first choices agree (factor `1/d`) from the
product of the two subsequent conditional means. -/
theorem overlap_decay_of_split_recurrence {d rho A : ℝ} (hd : 0 < d)
    (hsmall : d * rho ^ 2 < 1) (moment : ℕ → ℝ)
    (hbase : moment 0 ≤ A)
    (hstep : ∀ n, moment (n + 1) ≤ moment n / d + rho ^ (2 * (n + 1))) :
    ∀ n, moment n ≤ (A + 1 / (1 - d * rho ^ 2)) / d ^ n := by
  let q := d * rho ^ 2
  have hq0 : 0 ≤ q := mul_nonneg hd.le (sq_nonneg _)
  have hq1 : q < 1 := hsmall
  have hsum (n : ℕ) : moment n * d ^ n ≤ A + ∑ j ∈ Finset.range (n + 1), q ^ j := by
    induction n with
    | zero => simp; linarith
    | succ n ih =>
      have hh := mul_le_mul_of_nonneg_right (hstep n) (pow_nonneg hd.le (n + 1))
      rw [add_mul] at hh
      have hs : (moment n / d) * d ^ (n + 1) = moment n * d ^ n := by
        rw [pow_succ]
        field_simp
      rw [hs, pow_mul, mul_comm ((rho ^ 2) ^ (n + 1)), ← mul_pow] at hh
      change moment (n + 1) * d ^ (n + 1) ≤ moment n * d ^ n + q ^ (n + 1) at hh
      rw [Finset.sum_range_succ]
      linarith
  intro n
  have hgeom : (∑ j ∈ Finset.range (n + 1), q ^ j) ≤ 1 / (1 - q) := by
    apply (le_div_iff₀ (sub_pos.mpr hq1)).2
    rw [geom_sum_mul_neg]
    linarith [pow_nonneg hq0 (n + 1)]
  exact (le_div_iff₀ (pow_pos hd _)).2 ((hsum n).trans (add_le_add le_rfl hgeom))

end LorentzMirror.Affine
