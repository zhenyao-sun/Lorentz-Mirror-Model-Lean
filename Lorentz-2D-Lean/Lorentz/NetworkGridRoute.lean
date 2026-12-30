module

public import Lorentz.NetworkGridFlow
public import Lorentz.NetworkFourPort

@[expose] public section

namespace Lorentz.Network

abbrev GridPoint (n : ℕ) := Fin (n + 1) × Fin (n + 1)

/-- Horizontal wires are indexed by row and step. Vertical wires are
indexed by column and step. Both point in the increasing direction. -/
abbrev GridEdge (n : ℕ) := (Fin (n + 1) × Fin n) ⊕ (Fin (n + 1) × Fin n)

def gridGraph (n : ℕ) : Graph (GridPoint n) (GridEdge n)
  | .inl (row, k) => Wire.unit (k.castSucc, row) (k.succ, row)
  | .inr (col, k) => Wire.unit (col, k.castSucc) (col, k.succ)

@[simp] theorem gridGraph_weight (e : GridEdge n) : (gridGraph n e).weight = 1 := by
  rcases e with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

noncomputable def axisPrefix (x : Fin (n + 1)) (k : Fin n) : ℝ :=
  if k.val < x.val then 1 else 0

noncomputable def axisRoute (a b : Fin (n + 1)) (k : Fin n) : ℝ :=
  axisPrefix b k - axisPrefix a k

private theorem prefix_telescope (x : Fin (n + 1)) (u : Fin (n + 1) → ℝ) :
    (∑ k, axisPrefix x k * (u k.castSucc - u k.succ)) = u 0 - u x := by
  let g (k : ℕ) := if h : k < n + 1 then u ⟨k, h⟩ else 0
  have hg (k : Fin n) : g k.val = u k.castSucc := by
    simp [g]
    rfl
  have hgs (k : Fin n) : g (k.val + 1) = u k.succ := by
    simp [g]
    rfl
  simp_rw [axisPrefix, ite_mul, zero_mul, one_mul, ← hg, ← hgs]
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < x.val then g k - g (k + 1) else 0), ← Finset.sum_filter]
  have hr : (Finset.range n).filter (fun k => k < x.val) = Finset.range x.val := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hr]
  calc
    _ = -(∑ k ∈ Finset.range x.val, (g (k + 1) - g k)) := by
      rw [← Finset.sum_neg_distrib]
      simp only [neg_sub]
    _ = _ := by rw [Finset.sum_range_sub, neg_sub]; simp [g, show x.val ≤ n by omega]

theorem axisRoute_telescope (a b : Fin (n + 1)) (u : Fin (n + 1) → ℝ) :
    (∑ k, axisRoute a b k * (u k.castSucc - u k.succ)) = u a - u b := by
  simp only [axisRoute, sub_mul, Finset.sum_sub_distrib, prefix_telescope]
  ring

theorem abs_axisRoute_le_one (a b : Fin (n + 1)) (k : Fin n) : |axisRoute a b k| ≤ 1 := by
  unfold axisRoute axisPrefix
  split_ifs <;> norm_num

/-- Route horizontally along the source row, then vertically along the
destination column. Reversed segments give negative coefficients. -/
noncomputable def gridRoute {n : ℕ} (a b : GridPoint n) : GridEdge n → ℝ
  | .inl (row, k) => if row = a.2 then axisRoute a.1 b.1 k else 0
  | .inr (col, k) => if col = b.1 then axisRoute a.2 b.2 k else 0

theorem gridRoute_isUnitFlow (a b : GridPoint n) : IsUnitFlow (gridGraph n) (gridRoute a b) a b := by
  intro u
  symm
  simp only [gridGraph_weight, one_mul, Fintype.sum_sum_type, Fintype.sum_prod_type]
  change (∑ row, ∑ k,
      (if row = a.2 then axisRoute a.1 b.1 k else 0) *
        (u (k.castSucc, row) - u (k.succ, row))) +
    (∑ col, ∑ k, (if col = b.1 then axisRoute a.2 b.2 k else 0) *
        (u (col, k.castSucc) - u (col, k.succ))) = _
  simp_rw [ite_mul, zero_mul, Finset.sum_ite_irrel]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero]
  rw [axisRoute_telescope a.1 b.1 (fun x => u (x, a.2)),
    axisRoute_telescope a.2 b.2 (fun y => u (b.1, y))]
  ring

/-- The flow obtained by routing the product of two endpoint laws. The
laws can be indexed by diagonal fans rather than by the grid vertices. -/
noncomputable def coupledRoute [Fintype A] [Fintype B] {n : ℕ}
    (src : A → GridPoint n) (dst : B → GridPoint n) (p : A → ℝ) (q : B → ℝ)
    (e : GridEdge n) : ℝ :=
  ∑ i, ∑ j, p i * q j * gridRoute (src i) (dst j) e

noncomputable def marginal [Fintype A] {n : ℕ}
    (pos : A → Fin (n + 1)) (p : A → ℝ) (r : Fin (n + 1)) : ℝ :=
  ∑ i, if pos i = r then p i else 0

theorem marginal_nonneg [Fintype A] {n : ℕ} (pos : A → Fin (n + 1))
    {p : A → ℝ} (hp : ∀ i, 0 ≤ p i) (r : Fin (n + 1)) : 0 ≤ marginal pos p r := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact hp i
  · exact le_rfl

theorem sum_marginal [Fintype A] {n : ℕ} (pos : A → Fin (n + 1)) (p : A → ℝ) :
    ∑ r, marginal pos p r = ∑ i, p i := by
  unfold marginal
  rw [Finset.sum_comm]
  simp

/-- The coupled route has divergence equal to the difference of the
two endpoint laws. -/
theorem coupledRoute_telescope [Fintype A] [Fintype B] {n : ℕ}
    (src : A → GridPoint n) (dst : B → GridPoint n) (p : A → ℝ) (q : B → ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1) (u : GridPoint n → ℝ) :
    (∑ e, coupledRoute src dst p q e * (gridGraph n e).drop u) =
      (∑ i, p i * u (src i)) - (∑ j, q j * u (dst j)) := by
  unfold coupledRoute
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (GridEdge n))) (t := (Finset.univ : Finset B))]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  have hr (i : A) (j : B) :
      (∑ e, gridRoute (src i) (dst j) e * (gridGraph n e).drop u) =
        u (src i) - u (dst j) := by
    simpa only [gridGraph_weight, one_mul] using (gridRoute_isUnitFlow (src i) (dst j) u).symm
  simp_rw [hr, mul_sub, Finset.sum_sub_distrib]
  have hl (i : A) : p i * (∑ j, q j * u (src i)) = p i * u (src i) := by
    rw [← Finset.sum_mul, hq, one_mul]
  simp_rw [mul_sub, Finset.sum_sub_distrib, hl]
  rw [← Finset.sum_mul, hp, one_mul]

private theorem abs_product_route_le [Fintype A] [Fintype B]
    (p : A → ℝ) (q : B → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hqsum : ∑ j, q j = 1) (gate : A → Prop) [DecidablePred gate]
    (c : A → B → ℝ) (hc : ∀ i j, |c i j| ≤ 1) :
    |∑ i, ∑ j, p i * q j * (if gate i then c i j else 0)| ≤ ∑ i, if gate i then p i else 0 := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  by_cases h : gate i
  · simp only [ite_eq_left h]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ j, p i * q j := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_of_nonneg (mul_nonneg (hp i) (hq j))]
        exact (mul_le_mul_of_nonneg_left (hc i j) (mul_nonneg (hp i) (hq j))).trans_eq (mul_one _)
      _ = _ := by rw [← Finset.mul_sum, hqsum, mul_one]
  · simp [h]

theorem coupledRoute_row_bound [Fintype A] [Fintype B] {n : ℕ}
    (src : A → GridPoint n) (dst : B → GridPoint n) (p : A → ℝ) (q : B → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hqsum : ∑ j, q j = 1)
    (r : Fin (n + 1)) (k : Fin n) :
    |coupledRoute src dst p q (.inl (r, k))| ≤ marginal (fun i => (src i).2) p r := by
  unfold coupledRoute marginal
  simp only [gridRoute, eq_comm (a := r)]
  exact abs_product_route_le p q hp hq hqsum _ _ fun _ _ => abs_axisRoute_le_one _ _ _

theorem coupledRoute_col_bound [Fintype A] [Fintype B] {n : ℕ}
    (src : A → GridPoint n) (dst : B → GridPoint n) (p : A → ℝ) (q : B → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hpsum : ∑ i, p i = 1)
    (r : Fin (n + 1)) (k : Fin n) :
    |coupledRoute src dst p q (.inr (r, k))| ≤ marginal (fun j => (dst j).1) q r := by
  unfold coupledRoute marginal
  rw [Finset.sum_comm]
  simp only [gridRoute, eq_comm (a := r), mul_comm (p _) (q _)]
  exact abs_product_route_le q p hq hp hpsum _ _ fun _ _ => abs_axisRoute_le_one _ _ _

/-- Routing the product law costs at most the wire length bound times
the sum of the maximum source row and destination column masses. -/
theorem coupledRoute_cost_le [Fintype A] [Fintype B] {n : ℕ}
    (src : A → GridPoint n) (dst : B → GridPoint n) (p : A → ℝ) (q : B → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hpsum : ∑ i, p i = 1) (hqsum : ∑ j, q j = 1)
    {maxRow maxCol : ℝ}
    (hrow : ∀ r, marginal (fun i => (src i).2) p r ≤ maxRow)
    (hcol : ∀ r, marginal (fun j => (dst j).1) q r ≤ maxCol) :
    (∑ e, coupledRoute src dst p q e ^ 2) ≤ n * (maxRow + maxCol) := by
  let R := marginal (fun i => (src i).2) p
  let C := marginal (fun j => (dst j).1) q
  have hsqRow : (∑ r, R r ^ 2) ≤ maxRow := by
    calc
      _ ≤ ∑ r, maxRow * R r := Finset.sum_le_sum fun r _ =>
        (le_of_eq (pow_two _)).trans (mul_le_mul_of_nonneg_right (hrow r) (marginal_nonneg _ hp r))
      _ = _ := by rw [← Finset.mul_sum, sum_marginal, hpsum, mul_one]
  have hsqCol : (∑ r, C r ^ 2) ≤ maxCol := by
    calc
      _ ≤ ∑ r, maxCol * C r := Finset.sum_le_sum fun r _ =>
        (le_of_eq (pow_two _)).trans (mul_le_mul_of_nonneg_right (hcol r) (marginal_nonneg _ hq r))
      _ = _ := by rw [← Finset.mul_sum, sum_marginal, hqsum, mul_one]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h₁ : (∑ r : Fin (n + 1), ∑ k : Fin n, coupledRoute src dst p q (.inl (r, k)) ^ 2) ≤
      n * maxRow := by
    calc
      _ ≤ ∑ r : Fin (n + 1), ∑ _k : Fin n, R r ^ 2 := by
        apply Finset.sum_le_sum
        intro r _
        exact Finset.sum_le_sum fun k _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (coupledRoute_row_bound src dst p q hp hq hqsum r k) 2
      _ = n * ∑ r, R r ^ 2 := by simp [nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsqRow (Nat.cast_nonneg _)
  have h₂ : (∑ r : Fin (n + 1), ∑ k : Fin n, coupledRoute src dst p q (.inr (r, k)) ^ 2) ≤
      n * maxCol := by
    calc
      _ ≤ ∑ r : Fin (n + 1), ∑ _k : Fin n, C r ^ 2 := by
        apply Finset.sum_le_sum
        intro r _
        exact Finset.sum_le_sum fun k _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (coupledRoute_col_bound src dst p q hp hq hpsum r k) 2
      _ = n * ∑ r, C r ^ 2 := by simp [nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsqCol (Nat.cast_nonneg _)
  linarith only [h₁, h₂]

end Lorentz.Network
