module

public import Lorentz.Adaptive.Endpoint
public import Lorentz.Adaptive.StoppedSet

/-! Independent thinning of a bounded-overlap family of stopped sets. -/

@[expose] public section

namespace Lorentz.Adaptive

open scoped BigOperators
open Polynomial
open Classical

variable {ι σ : Type*} {A : ι → Type*} [Fintype ι] [Fintype σ] [DecidableEq ι]

/-- The number of queries that read a given coordinate on this input. -/
def multiplicity (S : σ → StoppedSet A) (x : ∀ i, A i) (i : ι) : ℕ :=
  (Finset.univ.filter fun s => i ∈ (S s).sites x).card

private def selected (f : σ → Bool) : Finset σ :=
  Finset.univ.filter fun s => f s = true

private def bernoulliMass (t : ℝ) (b : Bool) : ℝ :=
  if b then t else 1 - t

private theorem sum_bernoulliMass (t : ℝ) : ∑ b, bernoulliMass t b = 1 := by
  simp [bernoulliMass]

private theorem sum_selector_mass (t : ℝ) :
    ∑ f : σ → Bool, productMass (fun _ => bernoulliMass t) f = 1 := by
  simp only [productMass, ← Fintype.piFinset_univ, ← Finset.prod_univ_sum,
    sum_bernoulliMass, Finset.prod_const_one]

private theorem selector_mass_nonneg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (f : σ → Bool) :
    0 ≤ productMass (fun _ => bernoulliMass t) f :=
  Finset.prod_nonneg fun s _ => by cases f s <;> simp [bernoulliMass, ht.1, ht.2]

omit [Fintype ι] in
private theorem mass_hit (S : σ → StoppedSet A) (x : ∀ i, A i) (i : ι) (t : ℝ) :
    ∑ f : σ → Bool,
      (if i ∈ ((StoppedSet.biUnion (selected f) S).sites x)
       then productMass (fun _ => bernoulliMass t) f else 0) =
        1 - (1 - t) ^ multiplicity S x i := by
  classical
  let hits := Finset.univ.filter fun s => i ∈ (S s).sites x
  let C (s : σ) : Finset Bool := if s ∈ hits then {false} else Finset.univ
  have hno (f : σ → Bool) :
      f ∈ cylinder C ↔ i ∉ (StoppedSet.biUnion (selected f) S).sites x := by
    rw [Fintype.mem_piFinset]
    simp only [StoppedSet.biUnion, Finset.mem_biUnion, selected, Finset.mem_filter,
      Finset.mem_univ, true_and, not_exists, not_and]
    constructor
    · intro h s htrue hi
      have hh : s ∈ hits := by simpa [hits]
      have := h s
      simp [C, hh, htrue] at this
    · intro h s
      by_cases hh : i ∈ (S s).sites x
      · have hfalse : f s = false := by
          cases hb : f s
          · rfl
          · exact (h s hb hh).elim
        simp [C, hits, hh, hfalse]
      · simp [C, hits, hh]
  have hmiss : eventMass (productMass (fun _ => bernoulliMass t)) (cylinder C) =
      (1 - t) ^ multiplicity S x i := by
    rw [eventMass_cylinder, ← Finset.prod_mul_prod_compl hits]
    have hfirst :
        ∏ s ∈ hits, eventMass (bernoulliMass t) (C s) = (1 - t) ^ hits.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun s hs => by simp [C, hs, eventMass, bernoulliMass]
    have hsecond : ∏ s ∈ hitsᶜ, eventMass (bernoulliMass t) (C s) = 1 := by
      apply Finset.prod_eq_one
      intro s hs
      change eventMass (bernoulliMass t) (if s ∈ hits then {false} else Finset.univ) = 1
      rw [ite_eq_right (Finset.mem_compl.mp hs)]
      exact sum_bernoulliMass t
    rw [hfirst, hsecond, mul_one]
    rfl
  rw [← hmiss, ← sum_selector_mass (σ := σ) t]
  change _ = _ - ∑ f ∈ cylinder C, productMass (fun _ => bernoulliMass t) f
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun f => f ∈ cylinder C) (f := productMass (fun _ : σ => bernoulliMass t))]
  have hsub : Finset.univ.filter (fun f => f ∈ cylinder C) = cylinder C := by ext; simp
  rw [hsub, add_sub_cancel_left, Finset.sum_filter]
  simp only [hno, not_not]

variable [∀ i, Fintype (A i)]

/-- The expected total weight of the coordinates read by a stopped set. Any input
probability weights can be included in `w`. -/
def queryWeight (S : StoppedSet A) (w : (∀ i, A i) → ι → ℝ) : ℝ :=
  ∑ x, ∑ i ∈ S.sites x, w x i

private noncomputable def thinningPolynomial
    (S : σ → StoppedSet A) (w : (∀ i, A i) → ι → ℝ) : ℝ[X] :=
  ∑ x, ∑ i, C (w x i) * (1 - (1 - X) ^ multiplicity S x i)

private theorem thinningPolynomial_degree (S : σ → StoppedSet A)
    (w : (∀ i, A i) → ι → ℝ) (b : ℕ) (hb : ∀ x i, w x i ≠ 0 → multiplicity S x i ≤ b) :
    (thinningPolynomial S w).natDegree ≤ b := by
  apply natDegree_sum_le_of_forall_le
  intro x _
  apply natDegree_sum_le_of_forall_le
  intro i _
  by_cases hw : w x i = 0
  · simp [hw]
  apply (natDegree_C_mul_le _ _).trans
  have hbase : (1 - X : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
  exact (natDegree_sub_le _ _).trans <| max_le (by simp) <|
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul (hb x i hw) hbase)

private theorem thinningPolynomial_eval (S : σ → StoppedSet A)
    (w : (∀ i, A i) → ι → ℝ) (t : ℝ) :
    (thinningPolynomial S w).eval t =
      ∑ f : σ → Bool, productMass (fun _ => bernoulliMass t) f *
        queryWeight (StoppedSet.biUnion (selected f) S) w := by
  classical
  simp only [thinningPolynomial, eval_finsetSum, eval_mul, eval_C, eval_sub, eval_one,
    eval_pow, eval_X, ← mass_hit S _ _ t, Finset.mul_sum, queryWeight]
  let V (f : σ → Bool) (x : ∀ i, A i) := (StoppedSet.biUnion (selected f) S).sites x
  let weight (f : σ → Bool) := productMass (fun _ => bernoulliMass t) f
  calc
    _ = ∑ x, ∑ f : σ → Bool, ∑ i, w x i * (if i ∈ V f x then weight f else 0) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ f : σ → Bool, ∑ x, ∑ i, (if i ∈ V f x then weight f * w x i else 0) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun i _ => by by_cases h : i ∈ V f x <;> simp [h, mul_comm]
    _ = _ := by
      simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, V, weight]

private theorem thinningPolynomial_derivative (S : σ → StoppedSet A)
    (w : (∀ i, A i) → ι → ℝ) :
    (thinningPolynomial S w).derivative.eval 0 = ∑ s, queryWeight (S s) w := by
  classical
  have hterm (m : ℕ) : (1 - (1 - X) ^ m : ℝ[X]).derivative.eval 0 = m := by
    simp [derivative_pow]
  simp only [thinningPolynomial, derivative_sum, derivative_C_mul, eval_finsetSum,
    eval_mul, eval_C, hterm, queryWeight]
  simp only [multiplicity, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum,
    mul_one]
  calc
    _ = ∑ x, ∑ s, ∑ i ∈ (S s).sites x, w x i := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      calc
        _ = ∑ i, if i ∈ (S s).sites x then w x i else 0 :=
          Finset.sum_congr rfl fun i _ => by split <;> simp [*]
        _ = _ := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = _ := Finset.sum_comm

/-- If every fixed union has weight in `[0,M]`, the sum of the individual weights is
at most `M b²`, provided each nonzero score occurs in at most `b` queries. -/
theorem sum_queryWeight_le_on_support (S : σ → StoppedSet A)
    (w : (∀ i, A i) → ι → ℝ) (b : ℕ) (M : ℝ)
    (hb : ∀ x i, w x i ≠ 0 → multiplicity S x i ≤ b)
    (hunions : ∀ J : Finset σ, 0 ≤ queryWeight (StoppedSet.biUnion J S) w ∧
      queryWeight (StoppedSet.biUnion J S) w ≤ M) :
    ∑ s, queryWeight (S s) w ≤ M * (b : ℝ) ^ 2 := by
  rw [← thinningPolynomial_derivative]
  apply endpoint_derivative_le (thinningPolynomial_degree S w b hb)
  intro t ht
  rw [thinningPolynomial_eval]
  refine ⟨Finset.sum_nonneg fun f _ =>
    mul_nonneg (selector_mass_nonneg ht f) (hunions (selected f)).1, ?_⟩
  calc
    _ ≤ ∑ f : σ → Bool, productMass (fun _ => bernoulliMass t) f * M :=
      Finset.sum_le_sum fun f _ =>
        mul_le_mul_of_nonneg_left (hunions (selected f)).2 (selector_mass_nonneg ht f)
    _ = M := by rw [← Finset.sum_mul, sum_selector_mass, one_mul]

/-- Bounded-read union estimate under a pointwise bound on the query multiplicity. -/
theorem sum_queryWeight_le (S : σ → StoppedSet A)
    (w : (∀ i, A i) → ι → ℝ) (b : ℕ) (M : ℝ)
    (hb : ∀ x i, multiplicity S x i ≤ b)
    (hunions : ∀ J : Finset σ, 0 ≤ queryWeight (StoppedSet.biUnion J S) w ∧
      queryWeight (StoppedSet.biUnion J S) w ≤ M) :
    ∑ s, queryWeight (S s) w ≤ M * (b : ℝ) ^ 2 :=
  sum_queryWeight_le_on_support S w b M (fun x i _ => hb x i) hunions

end Lorentz.Adaptive
