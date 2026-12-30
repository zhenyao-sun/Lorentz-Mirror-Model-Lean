module

public import Lorentz.Network

/-! Algebra at a uniform four-port switch. Port names are independent of
the vertices at which the incidences end. -/

@[expose] public section

namespace Lorentz.Network

noncomputable section

def partner : Fin 3 → Fin 4 → Fin 4 :=
  ![![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

def meanFour (u : Fin 4 → ℝ) : ℝ := (∑ i, u i) / 4

def centered (u : Fin 4 → ℝ) (i : Fin 4) : ℝ := u i - meanFour u

def centeredStar (f : Fin 4 → ℝ) : ℝ := ∑ i, f i ^ 2

def uniformMean (F : Fin 3 → ℝ) : ℝ := (∑ p, F p) / 3

def switchShift (f : Fin 4 → ℝ) (p : Fin 3) (i : Fin 4) : ℝ :=
  (f i + 3 * f (partner p i)) / 8

/-- Each of the two undirected pairs occurs twice in the sum. -/
def pairedEnergy (g : Fin 4 → ℝ) (p : Fin 3) : ℝ :=
  (∑ i, (g i - g (partner p i)) ^ 2) / 2

theorem centered_sum (u : Fin 4 → ℝ) : ∑ i, centered u i = 0 := by
  simp [centered, meanFour, Finset.sum_sub_distrib]
  ring

theorem star_decomposition (u : Fin 4 → ℝ) (x : ℝ) :
    (∑ i, (u i - x) ^ 2) = centeredStar (centered u) + 4 * (meanFour u - x) ^ 2 := by
  simp only [centeredStar, centered, meanFour, Fin.sum_univ_succ, Fin.sum_univ_zero]
  ring

theorem switchShift_mean_zero (f : Fin 4 → ℝ) (hf : ∑ i, f i = 0) (i : Fin 4) :
    uniformMean (fun p => switchShift f p i) = 0 := by
  fin_cases i <;>
    simp [uniformMean, switchShift, partner, Fin.sum_univ_succ] at hf ⊢ <;>
    linarith

theorem switchShift_mean_sq (f : Fin 4 → ℝ) (hf : ∑ i, f i = 0) (i : Fin 4) :
    uniformMean (fun p => switchShift f p i ^ 2) =
      3 / 64 * centeredStar f - 1 / 16 * f i ^ 2 := by
  fin_cases i <;>
    simp [uniformMean, switchShift, partner, centeredStar, Fin.sum_univ_succ] at hf ⊢
  · linear_combination (f 0 / 32) * hf
  · linear_combination (f 1 / 32) * hf
  · linear_combination (f 2 / 32) * hf
  · linear_combination (f 3 / 32) * hf

theorem switchShift_mean_total_sq (f : Fin 4 → ℝ) (hf : ∑ i, f i = 0) :
    uniformMean (fun p => centeredStar (switchShift f p)) = centeredStar f / 8 := by
  rw [show uniformMean (fun p => centeredStar (switchShift f p)) =
    ∑ i, uniformMean (fun p => switchShift f p i ^ 2) by
      simp only [uniformMean, centeredStar, div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_comm]
  simp_rw [switchShift_mean_sq f hf]
  simp [Finset.sum_sub_distrib, ← Finset.mul_sum, centeredStar]
  ring

theorem mean_pairedEnergy (f : Fin 4 → ℝ) (hf : ∑ i, f i = 0) :
    uniformMean (pairedEnergy f) = 4 / 3 * centeredStar f := by
  simp [uniformMean, pairedEnergy, partner, centeredStar, Fin.sum_univ_succ] at hf ⊢
  linear_combination -(f 0 + f 1 + f 2 + f 3) * hf / 3

theorem pairedEnergy_add_shift (f : Fin 4 → ℝ) (p : Fin 3) :
    pairedEnergy (fun i => f i + switchShift f p i) p = 9 / 16 * pairedEnergy f p := by
  fin_cases p <;>
    simp [pairedEnergy, switchShift, partner, Fin.sum_univ_succ] <;> ring

/-- The mean spliced-wire cost plus the exterior tree budget exactly
balances the centered part of the removed star. -/
theorem centered_switch_cancel (f : Fin 4 → ℝ) (hf : ∑ i, f i = 0) :
    uniformMean (fun p => pairedEnergy (fun i => f i + switchShift f p i) p
        + 2 * centeredStar (switchShift f p)) = centeredStar f := by
  simp_rw [pairedEnergy_add_shift]
  change (∑ p, (9 / 16 * pairedEnergy f p + 2 * centeredStar (switchShift f p))) / 3 = _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, add_div,
    mul_div_assoc, mul_div_assoc]
  change (9 / 16 : ℝ) * uniformMean (pairedEnergy f) +
    2 * uniformMean (fun p => centeredStar (switchShift f p)) = _
  rw [mean_pairedEnergy f hf, switchShift_mean_total_sq f hf]
  ring

/-- The finite ternary-tree allowance is the root budget minus the costs
of the tree edges. The second term allocates two thirds of the squared
shift to every unused child slot. -/
theorem ternary_tree_slot_identity [Fintype V] [Fintype E] [DecidableEq V]
    (parent child : E → V) (hchild : Function.Injective child) (η : V → ℝ)
    (hdecay : ∀ e, η (child e) = η (parent e) / 3) :
    (∑ e, (η (parent e) - η (child e)) ^ 2) +
      (2 * (∑ v, η v ^ 2) - (2 / 3) * (∑ e, η (parent e) ^ 2)) =
      2 * (∑ v ∈ Finset.univ \ Finset.univ.image child, η v ^ 2) := by
  classical
  have hsum : (∑ v ∈ Finset.univ.image child, η v ^ 2) = ∑ e, η (child e) ^ 2 :=
    Finset.sum_image (fun _ _ _ _ h => hchild h)
  have hpartition := Finset.sum_sdiff (f := fun v => η v ^ 2)
    (Finset.subset_univ (Finset.univ.image child))
  rw [hsum] at hpartition
  have hedge : (∑ e, (η (parent e) - η (child e)) ^ 2) =
      (2 / 3) * (∑ e, η (parent e) ^ 2) - 2 * (∑ e, η (child e) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => by rw [hdecay]; ring
  linarith only [hpartition, hedge]

private theorem ternary_geometric_sum (n : ℕ) :
    (∑ k ∈ Finset.range n, (1 / 3 : ℝ) ^ k) = (3 / 2) * (1 - (1 / 3 : ℝ) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- If level `k` has at most `3^k` vertices, the total squared
shift of one cell is at most three halves of the root shift squared. -/
theorem cell_shift_sq_le (n : ℕ) (count : ℕ → ℕ)
    (hcount : ∀ k < n, count k ≤ 3 ^ k) (z : ℝ) :
    (∑ k ∈ Finset.range n, (count k : ℝ) * ((1 / 3 : ℝ) ^ k * z) ^ 2) ≤ (3 / 2) * z ^ 2 := by
  calc
    _ ≤ ∑ k ∈ Finset.range n, (1 / 3 : ℝ) ^ k * z ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      have hc : (count k : ℝ) ≤ (3 : ℝ) ^ k := by exact_mod_cast hcount k (Finset.mem_range.mp hk)
      apply (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq
      rw [mul_pow, ← mul_assoc, pow_two ((1 / 3 : ℝ) ^ k), ← mul_assoc, ← mul_pow]
      norm_num
    _ = (3 / 2) * (1 - (1 / 3 : ℝ) ^ n) * z ^ 2 := by
      rw [← Finset.sum_mul, ternary_geometric_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg z)
      nlinarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) n]

private theorem uniformMean_mono {f g : Fin 3 → ℝ} (h : ∀ p, f p ≤ g p) :
    uniformMean f ≤ uniformMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => h p) (by norm_num)

private theorem uniformMean_add_mul (f g : Fin 3 → ℝ) (a b : ℝ) :
    uniformMean (fun p => a * f p + b * g p) = a * uniformMean f + b * uniformMean g := by
  unfold uniformMean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, add_div, mul_div_assoc,
    mul_div_assoc]

/-- The exterior squared perturbation bound at any finite truncation.
The count hypothesis is supplied by the three forward slots at each
vertex of the shortest-path trees. -/
theorem centered_switch_bracket (f : Fin 4 → ℝ) (hf : ∑ i, f i = 0)
    (n : ℕ) (count : Fin 4 → ℕ → ℕ) (hc : ∀ i k, k < n → count i k ≤ 3 ^ k) :
    uniformMean (fun p => ∑ i, ∑ k ∈ Finset.range n,
      (count i k : ℝ) * ((1 / 3 : ℝ) ^ k * switchShift f p i) ^ 2) ≤
      (3 / 16) * centeredStar f := by
  have hp (p : Fin 3) :
      (∑ i, ∑ k ∈ Finset.range n,
        (count i k : ℝ) * ((1 / 3 : ℝ) ^ k * switchShift f p i) ^ 2) ≤
        (3 / 2) * centeredStar (switchShift f p) := by
    rw [centeredStar, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => cell_shift_sq_le n (count i) (hc i) _
  apply (uniformMean_mono hp).trans
  unfold uniformMean
  rw [← Finset.mul_sum, mul_div_assoc]
  change (3 / 2) * uniformMean (fun p => centeredStar (switchShift f p)) ≤ _
  rw [switchShift_mean_total_sq f hf]
  linarith

private theorem cross_edge_decay (a d : ℕ) (ha : a ≤ d + 1) (hd : d ≤ a + 1) :
    ((1 / 3 : ℝ) ^ a) ^ 2 + ((1 / 3 : ℝ) ^ d) ^ 2 ≤
      (10 / 3) * (1 / 3 : ℝ) ^ a * (1 / 3 : ℝ) ^ d := by
  have h : a = d ∨ a = d + 1 ∨ d = a + 1 := by omega
  rcases h with rfl | rfl | rfl
  · nlinarith only [sq_nonneg ((1 / 3 : ℝ) ^ a)]
  · rw [pow_succ]
    ring_nf
    exact le_rfl
  · rw [pow_succ]
    ring_nf
    exact le_rfl

/-- One cross-cell edge's excess after using both ternary-tree slots.
The circuit it closes has length `a + d + 3`, giving the charge per edge. -/
theorem centered_cross_edge_charge (f : Fin 4 → ℝ) (hf : ∑ i, f i = 0)
    (i j : Fin 4) (a d : ℕ) (ha : a ≤ d + 1) (hd : d ≤ a + 1) :
    let α := (1 / 3 : ℝ) ^ a
    let β := (1 / 3 : ℝ) ^ d
    uniformMean (fun p => (α * switchShift f p i - β * switchShift f p j) ^ 2 -
      (2 / 3) * ((α * switchShift f p i) ^ 2 + (β * switchShift f p j) ^ 2)) ≤
      4 * centeredStar f * (1 / 3 : ℝ) ^ (a + d + 3) := by
  let α := (1 / 3 : ℝ) ^ a
  let β := (1 / 3 : ℝ) ^ d
  have hα : 0 ≤ α := by unfold α; positivity
  have hβ : 0 ≤ β := by unfold β; positivity
  have hH : 0 ≤ centeredStar f := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hvar (k : Fin 4) :
      uniformMean (fun p => switchShift f p k ^ 2) ≤ (3 / 64) * centeredStar f := by
    rw [switchShift_mean_sq f hf]
    linarith only [sq_nonneg (f k)]
  have hp (p : Fin 3) :
      (α * switchShift f p i - β * switchShift f p j) ^ 2 -
        (2 / 3) * ((α * switchShift f p i) ^ 2 + (β * switchShift f p j) ^ 2) ≤
      (α ^ 2 / 3 + α * β) * switchShift f p i ^ 2 +
        (β ^ 2 / 3 + α * β) * switchShift f p j ^ 2 := by
    nlinarith only [mul_nonneg (mul_nonneg hα hβ)
      (sq_nonneg (switchShift f p i + switchShift f p j))]
  change uniformMean _ ≤ _
  apply (uniformMean_mono hp).trans
  rw [uniformMean_add_mul]
  have hA : 0 ≤ α ^ 2 / 3 + α * β := by positivity
  have hB : 0 ≤ β ^ 2 / 3 + α * β := by positivity
  have hbound := add_le_add (mul_le_mul_of_nonneg_left (hvar i) hA)
    (mul_le_mul_of_nonneg_left (hvar j) hB)
  apply hbound.trans
  rw [pow_add, pow_add, show (1 / 3 : ℝ) ^ a = α from rfl, show (1 / 3 : ℝ) ^ d = β from rfl]
  norm_num
  have hdecay := cross_edge_decay a d ha hd
  change α ^ 2 + β ^ 2 ≤ (10 / 3) * α * β at hdecay
  have hdecay' := mul_le_mul_of_nonneg_right hdecay hH
  have hprod := mul_nonneg (mul_nonneg hα hβ) hH
  nlinarith only [hdecay', hprod]

/-- Close the centered drift calculation from the exterior shift budget. -/
theorem centered_switch_drift_of_budget (u : Fin 4 → ℝ) (x : ℝ)
    (exterior : Fin 3 → ℝ) (err : ℝ)
    (hbudget : uniformMean exterior ≤
      2 * uniformMean (fun p => centeredStar (switchShift (centered u) p)) +
        err * centeredStar (centered u)) :
    uniformMean (fun p => pairedEnergy (fun i => centered u i + switchShift (centered u) p i) p +
        exterior p - (∑ i, (u i - x) ^ 2)) ≤
      err * centeredStar (centered u) - 4 * (meanFour u - x) ^ 2 := by
  have hm (pair extra : Fin 3 → ℝ) (old : ℝ) :
      uniformMean (fun p => pair p + extra p - old) =
        uniformMean pair + uniformMean extra - old := by
    simp [uniformMean, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [hm, star_decomposition]
  have hbalance := centered_switch_cancel (centered u) (centered_sum u)
  rw [show uniformMean (fun p => pairedEnergy (fun i => centered u i +
        switchShift (centered u) p i) p + 2 * centeredStar (switchShift (centered u) p)) =
      uniformMean (fun p => pairedEnergy (fun i => centered u i + switchShift (centered u) p i) p) +
      2 * uniformMean (fun p => centeredStar (switchShift (centered u) p)) by
    simpa only [one_mul] using uniformMean_add_mul
      (fun p => pairedEnergy (fun i => centered u i + switchShift (centered u) p i) p)
      (fun p => centeredStar (switchShift (centered u) p)) 1 2] at hbalance
  linarith only [hbudget, hbalance]

/-- If a parallel pair supplies a two-edge circuit, it suffices to
leave all labels in place. The budget `c ≥ 1/9` is that circuit's weight. -/
theorem centered_switch_parallel (u : Fin 4 → ℝ) (x c : ℝ) (hc : 1 / 9 ≤ c) :
    uniformMean (fun p => pairedEnergy (centered u) p - (∑ i, (u i - x) ^ 2)) ≤
      4 * c * centeredStar (centered u) - 4 * (meanFour u - x) ^ 2 := by
  have he : uniformMean (fun p => pairedEnergy (centered u) p - (∑ i, (u i - x) ^ 2)) =
      uniformMean (pairedEnergy (centered u)) - (∑ i, (u i - x) ^ 2) := by
    simp [uniformMean, Finset.sum_sub_distrib]
    ring
  rw [he, mean_pairedEnergy _ (centered_sum u), star_decomposition]
  have hH : 0 ≤ centeredStar (centered u) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := mul_le_mul_of_nonneg_right (show (1 / 3 : ℝ) ≤ 4 * c by linarith) hH
  linarith only [h]

/-- The single-loop case uses no perturbation. The centered star has
two entries at the switched vertex and two at the other endpoints. -/
theorem centered_switch_loop (a b x : ℝ) :
    let u : Fin 4 → ℝ := ![a, b, x, x]
    (a - b) ^ 2 - (a - x) ^ 2 - (b - x) ^ 2 ≤
      centeredStar (centered u) - 4 * (meanFour u - x) ^ 2 := by
  dsimp only
  simp [centeredStar, centered, meanFour, Fin.sum_univ_four]
  nlinarith only [sq_nonneg (a + b - 2 * x)]

/-- A zero-mean shift contributes exactly its variance to a squared
terminal penalty or a weak connection with the other endpoint fixed. -/
theorem mean_square_shift (b : ℝ) (δ : Fin 3 → ℝ) (hδ : uniformMean δ = 0) :
    uniformMean (fun p => (b + δ p) ^ 2 - b ^ 2) = uniformMean (fun p => δ p ^ 2) := by
  simp only [show ∀ d : ℝ, (b + d) ^ 2 - b ^ 2 = 2 * b * d + 1 * d ^ 2 from fun d => by ring]
  rw [uniformMean_add_mul, hδ, mul_zero, zero_add, one_mul]

end

end Lorentz.Network
