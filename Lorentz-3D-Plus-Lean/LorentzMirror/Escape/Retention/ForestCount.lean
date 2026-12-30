import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace LorentzMirror.Retention

open Function Matrix
open scoped BigOperators Classical

variable {V : Type*}

/-- A choice of one labelled exit from each interior vertex is a forest to the
sinks if its iteration always reaches a sink. `none` represents any sink. -/
def ReachesSink (next : V → Option V) (x : V) : Prop :=
  ∃ n : ℕ, (fun a : Option V => a.bind next)^[n] (some x) = none

theorem reachesSink_of_exit {next : V → Option V} {x : V} (h : next x = none) :
    ReachesSink next x := ⟨1, h⟩

theorem reachesSink_iff_next {next : V → Option V} {x y : V} (h : next x = some y) :
    ReachesSink next x ↔ ReachesSink next y := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => contradiction
    | succ k => exact ⟨k, by simpa [iterate_succ_apply, h] using hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, by simpa [iterate_succ_apply, h] using hn⟩

theorem sinkHeight_lt {next : V → Option V} (h : ∀ x, ReachesSink next x)
    {x y : V} (hxy : next x = some y) : Nat.find (h y) < Nat.find (h x) := by
  have hx := Nat.find_spec (h x)
  generalize heq : Nat.find (h x) = n at hx ⊢
  cases n with
  | zero => contradiction
  | succ k =>
    have hy : (fun a : Option V => a.bind next)^[k] (some y) = none := by
      simpa [iterate_succ_apply, hxy] using hx
    exact Nat.lt_succ_of_le (Nat.find_min' (h y) hy)

variable [Fintype V] [DecidableEq V]

/-- The contribution of a single labelled exit to a Laplacian row. -/
def exitRow (x : V) (a : Option V) (y : V) : ℤ :=
  (if x = y then 1 else 0) - (if a = some y then 1 else 0)

private def choiceMatrix (next : V → Option V) : Matrix V V ℤ :=
  fun x => exitRow x (next x)

private theorem choiceMatrix_det_one {next : V → Option V} (h : ∀ x, ReachesSink next x) :
    (choiceMatrix next).det = 1 := by
  classical
  let height : V → ℕ := fun x => Nat.find (h x)
  have diagonal (i : V) : choiceMatrix next i i = 1 := by
    have hn : next i ≠ some i := fun heq => (lt_irrefl _) (sinkHeight_lt h heq)
    simp [choiceMatrix, exitRow, hn]
  rw [Matrix.det_apply', Finset.sum_eq_single (Equiv.refl V)]
  · simp [diagonal]
  · intro σ _ hσ
    have hm : ∃ i, σ i ≠ i := by
      by_contra! heq
      exact hσ (Equiv.ext heq)
    by_contra hnonzero
    have hn (i : V) : choiceMatrix next (σ i) i ≠ 0 := by
      intro hz
      have hp : ∏ j, choiceMatrix next (σ j) j = 0 :=
        Finset.prod_eq_zero (f := fun j => choiceMatrix next (σ j) j) (Finset.mem_univ i) hz
      exact hnonzero (by rw [hp, mul_zero])
    have hl (i : V) : height i ≤ height (σ i) := by
      by_cases hi : σ i = i
      · simp [hi]
      · have ha : next (σ i) = some i := by
          by_contra! ha
          exact hn i (by simp [choiceMatrix, exitRow, hi, ha])
        exact (sinkHeight_lt h ha).le
    obtain ⟨i, hi⟩ := hm
    have ha : next (σ i) = some i := by
      by_contra! ha
      exact hn i (by simp [choiceMatrix, exitRow, hi, ha])
    have hlt := Finset.sum_lt_sum (fun j _ => hl j)
      ⟨i, Finset.mem_univ i, sinkHeight_lt h ha⟩
    exact (lt_irrefl _) ((Equiv.sum_comp σ height) ▸ hlt)
  · simp

private theorem choiceMatrix_det_zero {next : V → Option V} {x : V}
    (h : ¬ ReachesSink next x) : (choiceMatrix next).det = 0 := by
  classical
  let u : V → ℤ := fun y => if ReachesSink next y then 0 else 1
  have hmul : choiceMatrix next *ᵥ u = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, choiceMatrix, exitRow, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
    cases hi : next i with
    | none => simp [u, reachesSink_of_exit hi]
    | some j => simp [u, reachesSink_iff_next hi]
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hmul (i := x)
  simp [u, h]

/-- The outgoing Laplacian. `A x` is the finite type of exits from `x`, so
parallel arrows contribute with their full multiplicity. -/
def exitLaplacian {A : V → Type*} [∀ x, Fintype (A x)]
    (target : ∀ x, A x → Option V) : Matrix V V ℤ :=
  fun x => ∑ a : A x, exitRow x (target x a)

/-- Relabelling the outgoing arrows at each tail preserves the Laplacian. -/
theorem exitLaplacian_reindex {A B : V → Type*} [∀ x, Fintype (A x)] [∀ x, Fintype (B x)]
    (e : ∀ x, A x ≃ B x) (target : ∀ x, B x → Option V) :
    exitLaplacian (fun x a => target x (e x a)) = exitLaplacian target := by
  ext x y
  simp only [exitLaplacian, Finset.sum_apply]
  exact Equiv.sum_comp (e x) (fun b => exitRow x (target x b) y)

/-- Reassign one labelled exit, leaving its tail and all other exits fixed. -/
noncomputable def redirectExit {A : V → Type*} (target : ∀ x, A x → Option V)
    (y : V) (a : A y) (head : Option V) : ∀ x, A x → Option V := by
  classical
  exact Function.update target y (Function.update (target y) a head)

omit [Fintype V] in
/-- Redirecting a sink exit into `x` subtracts one entry from the outgoing
Laplacian, exactly in row `y` and column `x`. -/
theorem exitLaplacian_redirect_sink {A : V → Type*} [∀ z, Fintype (A z)]
    (target : ∀ z, A z → Option V) {y x : V} {a : A y}
    (hsink : target y a = none) :
    exitLaplacian (redirectExit target y a (some x)) = exitLaplacian target - Matrix.single y x 1 := by
  classical
  ext i j
  by_cases hi : i = y
  · subst i
    simp only [Matrix.sub_apply, exitLaplacian, Finset.sum_apply]
    rw [← Finset.sum_erase_add Finset.univ
      (fun b => exitRow y (redirectExit target y a (some x) y b) j) (Finset.mem_univ a),
      ← Finset.sum_erase_add Finset.univ (fun b => exitRow y (target y b) j) (Finset.mem_univ a)]
    have hsum : (∑ b ∈ Finset.univ.erase a, exitRow y (redirectExit target y a (some x) y b) j) =
        ∑ b ∈ Finset.univ.erase a, exitRow y (target y b) j := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [redirectExit, Function.update_self, Function.update_of_ne (Finset.mem_erase.mp hb).1]
    rw [hsum, redirectExit, Function.update_self, Function.update_self, hsink]
    by_cases hj : x = j <;> simp [Matrix.single, exitRow, hj] <;> omega
  · simp [redirectExit, exitLaplacian, Function.update_of_ne hi, Matrix.single, Ne.symm hi]

/-- The determinant counts the labelled exit choices that form a forest to the
sinks. No feasibility assumption is needed. Loops and parallel arrows are allowed. -/
theorem det_exitLaplacian {A : V → Type*} [∀ x, Fintype (A x)]
    (target : ∀ x, A x → Option V) :
    (exitLaplacian target).det = ∑ pick : (∀ x, A x),
      if ∀ x, ReachesSink (fun y => target y (pick y)) x then (1 : ℤ) else 0 := by
  classical
  change ((Matrix.detRowAlternating : (V → ℤ) [⋀^V]→ₗ[ℤ] ℤ).toMultilinearMap
    (fun x => ∑ a : A x, exitRow x (target x a))) = _
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun pick _ => ?_
  change (choiceMatrix (fun x => target x (pick x))).det = _
  split_ifs with hf
  · exact choiceMatrix_det_one hf
  · push Not at hf
    obtain ⟨x, hx⟩ := hf
    exact choiceMatrix_det_zero hx

end LorentzMirror.Retention
