import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace LorentzMirror.Retention

open scoped BigOperators Classical

/-- Divergence of a signed current on labelled edges. Each oriented edge is
listed once, and contributes positive mass at its tail. -/
noncomputable def currentDivergence {V E : Type*} [Fintype E] (tail head : E → V)
    (flow : E → ℝ) (x : V) : ℝ :=
  (∑ e, if tail e = x then flow e else 0) - ∑ e, if head e = x then flow e else 0

/-- Discrete summation by parts for the current and its divergence. -/
theorem sum_currentDivergence_mul {V E : Type*} [Fintype V] [Fintype E] (tail head : E → V)
    (flow : E → ℝ) (u : V → ℝ) :
    ∑ x, currentDivergence tail head flow x * u x =
      ∑ e, flow e * (u (tail e) - u (head e)) := by
  classical
  unfold currentDivergence
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_sub, ite_mul, zero_mul]
  congr 1 <;> (rw [Finset.sum_comm]; simp)


/-- The divergence of a finite superposition is the sum of the divergences
of its individual currents. -/
theorem currentDivergence_sum {V E I : Type*} [Fintype E] [Fintype I]
    (tail head : E → V) (J : I → E → ℝ) (v : V) :
    currentDivergence tail head (fun e => ∑ i, J i e) v =
      ∑ i, currentDivergence tail head (J i) v := by
  unfold currentDivergence
  simp only [Finset.ite_sum_zero, Finset.sum_sub_distrib]
  congr 1 <;> exact Finset.sum_comm

/-- A current gives a deterministic bound on the square of the tested
divergence by its squared norm times the potential's edge energy. -/
theorem currentDivergence_energy {V E : Type*} [Fintype V] [Fintype E] (tail head : E → V)
    (flow : E → ℝ) (u : V → ℝ) :
    (∑ x, currentDivergence tail head flow x * u x)^2 ≤
      (∑ e, (flow e)^2) * ∑ e, (u (tail e) - u (head e))^2 := by
  rw [sum_currentDivergence_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Superposing currents with at most `k` nonzero contributors at each edge
costs at most `k` times their total squared norms. -/
theorem current_superposition_energy {E I : Type*} [Fintype E] [Fintype I]
    (flow : I → E → ℝ) (k : ℕ)
    (hOverlap : ∀ e, (Finset.univ.filter fun i => flow i e ≠ 0).card ≤ k) :
    ∑ e, (∑ i, flow i e)^2 ≤ (k : ℝ) * ∑ i, ∑ e, (flow i e)^2 := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset I))]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← Finset.sum_filter_ne_zero (s := Finset.univ) (f := fun i => flow i e)]
  calc
    _ ≤ ((Finset.univ.filter fun i => flow i e ≠ 0).card : ℝ) *
        ∑ i ∈ Finset.univ.filter (fun i => flow i e ≠ 0), (flow i e)^2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ.filter (fun i => flow i e ≠ 0)) (fun i => flow i e) (fun _ => (1 : ℝ))
      simpa [mul_comm] using h
    _ ≤ (k : ℝ) * ∑ i, (flow i e)^2 := by
      apply mul_le_mul (by exact_mod_cast hOverlap e)
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      · positivity
    _ = _ := Finset.mul_sum _ _ _

/-- Flux after the first `k` vertices of one normal row in two adjacent
all-good cubes of side `b`. Each row transports mass `1 / rows`. -/
noncomputable def normalRowFlux (b rows k : ℕ) : ℝ :=
  ((if k ≤ b then k else 2 * b - k : ℕ) : ℝ) / ((b : ℝ) * rows)

@[simp] theorem normalRowFlux_zero (b rows : ℕ) : normalRowFlux b rows 0 = 0 := by
  simp [normalRowFlux]

@[simp] theorem normalRowFlux_end (b rows : ℕ) : normalRowFlux b rows (2 * b) = 0 := by
  unfold normalRowFlux
  split_ifs with h
  · have hb : b = 0 := by omega
    simp [hb]
  · simp

/-- The row current places equal injection on each vertex in the left parent
and equal withdrawal on each vertex in the right parent. -/
theorem normalRowFlux_divergence {b rows k : ℕ} (hb : 0 < b) (hr : 0 < rows) (hk : k < 2*b) :
    normalRowFlux b rows (k+1) - normalRowFlux b rows k =
      (if k < b then 1 else -1) / ((b : ℝ) * rows) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hr' : (0 : ℝ) < rows := by exact_mod_cast hr
  by_cases h : k < b
  · have h1 : k + 1 ≤ b := by omega
    have h0 : k ≤ b := by omega
    simp only [normalRowFlux, ite_eq_left h, ite_eq_left h1, ite_eq_left h0, Nat.cast_add, Nat.cast_one]
    rw [← sub_div]
    ring
  · have h1 : ¬ k + 1 ≤ b := by omega
    have h2 : 2 * b - k = (2 * b - (k + 1)) + 1 := by omega
    have hφ : (if k ≤ b then k else 2 * b - k) = 2 * b - k := by split <;> omega
    simp only [normalRowFlux, ite_eq_right h, ite_eq_right h1, hφ]
    rw [h2, Nat.cast_add, Nat.cast_one, ← sub_div]
    ring

theorem normalRowFlux_nonneg (b rows k : ℕ) : 0 ≤ normalRowFlux b rows k := by
  unfold normalRowFlux
  positivity

theorem normalRowFlux_le {b rows : ℕ} (hb : 0 < b) (hr : 0 < rows) (k : ℕ) :
    normalRowFlux b rows k ≤ 1 / (rows : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hr' : (0 : ℝ) < rows := by exact_mod_cast hr
  have hnum : (if k ≤ b then k else 2 * b - k) ≤ b := by split <;> omega
  unfold normalRowFlux
  rw [div_le_div_iff₀ (mul_pos hb' hr') hr', one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnum) hr'.le

/-- The all-good refinement of a unit transfer along one parent edge costs at
most `2b / rows` in squared norm. With `rows = b^(d-1)` this gives the
unmodified child-grid term of order `b^(2-d)`. -/
theorem normalRows_energy {b rows : ℕ} (hb : 0 < b) (hr : 0 < rows) :
    ∑ _ : Fin rows, ∑ k : Fin (2*b), (normalRowFlux b rows k)^2 ≤ 2 * b / (rows : ℝ) := by
  have hr' : (0 : ℝ) < rows := by exact_mod_cast hr
  calc
    _ ≤ ∑ _ : Fin rows, ∑ _ : Fin (2*b), (1 / (rows : ℝ))^2 := by
      refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun k _ => ?_
      exact pow_le_pow_left₀ (normalRowFlux_nonneg b rows k) (normalRowFlux_le hb hr k) 2
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
        Nat.cast_ofNat]
      field_simp

end LorentzMirror.Retention
