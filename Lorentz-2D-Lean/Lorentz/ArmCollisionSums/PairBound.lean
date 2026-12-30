module

public import Lorentz.ArmCollisionSums.Grid
public import Lorentz.ArmCollisionSums.Scales
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.ArmCollisionSums

private theorem sum_separation_weights (a : ℕ) (bins : Finset ℕ)
    (hbins : bins ⊆ Finset.range (a + 6)) :
    (∑ l ∈ bins, (2 : ℝ) ^ l / 2 ^ a) ≤ 64 := by
  have hpow (n : ℕ) : (∑ l ∈ Finset.range n, (2 : ℝ) ^ l) = 2 ^ n - 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  calc
    _ ≤ ∑ l ∈ Finset.range (a + 6), (2 : ℝ) ^ l / 2 ^ a :=
      Finset.sum_le_sum_of_subset_of_nonneg hbins (fun _ _ _ => by positivity)
    _ = ((2 : ℝ) ^ (a + 6) - 1) / 2 ^ a := by rw [← Finset.sum_div, hpow]
    _ ≤ 64 := by
      apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ a)).2
      rw [pow_add]
      norm_num
      linarith

/-- The grid sum of near and far thinned pair probabilities. Each far bin
uses its separation-dependent pair charge, and the resulting weights sum
geometrically. The diagonal belongs to the near term. -/
theorem grid_pair_sum_le (tiles : Finset Vertex) {b a : ℕ} (hba : b ≤ a)
    (hcore : tiles ⊆ square 0 (2 ^ (a - b))) (w : Vertex → Vertex → ℝ)
    {p U K D : ℝ} (hp : 0 ≤ p) (hU : 0 ≤ U) (hK : 0 < K) (hD : 0 ≤ D)
    (hthin : p * ((2 : ℝ) ^ a / 2 ^ b)^2 ≤ U * K)
    (hnear : ∀ i ∈ tiles, ∀ j ∈ tiles, tileSeparation b i j < 2 ^ (b + 30) → w i j ≤ p)
    (hfar : ∀ i ∈ tiles, ∀ j ∈ tiles, ∀ l,
      b + 30 ≤ l → l ≤ a + 5 → 2 ^ l ≤ tileSeparation b i j →
      tileSeparation b i j < 2 ^ (l + 1) →
      w i j ≤ p^2 * D * ((2 : ℝ) ^ a / 2 ^ l) / K) :
    (∑ i ∈ tiles, ∑ j ∈ tiles, w i j) ≤
      9 * (25 * (2 : ℝ)^58 * U + 1600 * D * U^2) * K := by
  classical
  let R := (2 : ℝ) ^ a / 2 ^ b
  let J := Finset.Icc (b + 30) (a + 5)
  let N := 25 * (2 : ℝ)^58
  let G := 25 * p^2 * D * R^2 / K
  have hR : 0 < R := by positivity
  have hG : 0 ≤ G := by positivity
  have hN : 0 ≤ N := by positivity
  have htile := tile_core_card tiles hba hcore
  have hrow (i : Vertex) (hi : i ∈ tiles) : (∑ j ∈ tiles, w i j) ≤ N * p + 64 * G := by
    let s := tiles.filter fun j => tileSeparation b i j < 2 ^ (b + 30)
    let t := tiles.filter fun j => ¬tileSeparation b i j < 2 ^ (b + 30)
    let bin (j : Vertex) := (tileSeparation b i j).log2
    have hmaps : Set.MapsTo bin (↑t : Set Vertex) (↑J : Set ℕ) := by
      intro j hj
      have hj' := Finset.mem_filter.mp (show j ∈ t by exact hj)
      have hfar₀ := Nat.le_of_not_gt hj'.2
      have hp₀ : 0 < tileSeparation b i j := (by positivity : 0 < 2 ^ (b + 30)).trans_le hfar₀
      refine Finset.mem_Icc.mpr ⟨(Nat.le_log2 hp₀.ne').2 hfar₀, ?_⟩
      exact Nat.le_of_lt_succ ((Nat.log2_lt hp₀.ne').2
        (tile_core_separation_lt hba (hcore hi) (hcore hj'.1)))
    have hs : (∑ j ∈ s, w i j) ≤ N * p := calc
      _ ≤ ∑ _j ∈ s, p := Finset.sum_le_sum fun j hj =>
        let h := Finset.mem_filter.mp hj
        hnear i hi j h.1 h.2
      _ = (s.card : ℝ) * p := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (tile_near_card tiles i b) hp
    have hbin (l : ℕ) (hl : l ∈ J) :
        (∑ j ∈ t.filter (fun j => bin j = l), w i j) ≤ G * ((2 : ℝ) ^ l / 2 ^ a) := by
      have hl' := Finset.mem_Icc.mp hl
      let S := t.filter (fun j => bin j = l)
      have hwithin (j : Vertex) (hj : j ∈ S) :
          2 ^ l ≤ tileSeparation b i j ∧ tileSeparation b i j < 2 ^ (l + 1) := by
        have hj' := Finset.mem_filter.mp hj
        have ht := Finset.mem_filter.mp hj'.1
        have hfar₀ := Nat.le_of_not_gt ht.2
        have hp₀ : 0 < tileSeparation b i j := (by positivity : 0 < 2 ^ (b + 30)).trans_le hfar₀
        exact (Nat.log2_eq_iff hp₀.ne').mp hj'.2
      have hsub : S ⊆ tiles.filter (fun j => 2 ^ l ≤ tileSeparation b i j ∧
          tileSeparation b i j < 2 ^ (l + 1)) := fun j hj =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1, hwithin j hj⟩
      have hcard : (S.card : ℝ) ≤ 25 * ((2 : ℝ) ^ l / 2 ^ b)^2 :=
        (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (tile_bin_card tiles i (by omega))
      let W := p^2 * D * ((2 : ℝ) ^ a / 2 ^ l) / K
      have hW : 0 ≤ W := by positivity
      change (∑ j ∈ S, w i j) ≤ _
      calc
        _ ≤ ∑ _j ∈ S, W := Finset.sum_le_sum fun j hj =>
          hfar i hi j (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
            l hl'.1 hl'.2 (hwithin j hj).1 (hwithin j hj).2
        _ = (S.card : ℝ) * W := by simp
        _ ≤ (25 * ((2 : ℝ) ^ l / 2 ^ b)^2) * W := mul_le_mul_of_nonneg_right hcard hW
        _ = _ := by
          dsimp [W, G, R]
          field_simp
    have ht : (∑ j ∈ t, w i j) ≤ 64 * G := calc
      _ = ∑ l ∈ J, ∑ j ∈ t.filter (fun j => bin j = l), w i j :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ l ∈ J, G * ((2 : ℝ) ^ l / 2 ^ a) := Finset.sum_le_sum hbin
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_comm 64]
        exact mul_le_mul_of_nonneg_left (sum_separation_weights a J (by
          intro l hl
          have h := (Finset.mem_Icc.mp hl).2
          exact Finset.mem_range.mpr (by omega))) hG
    have he : (∑ j ∈ s, w i j) + (∑ j ∈ t, w i j) = ∑ j ∈ tiles, w i j :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    rw [← he]
    exact add_le_add hs ht
  have hcap : (p * R^2)^2 ≤ (U * K)^2 :=
    pow_le_pow_left₀ (by positivity) hthin _
  calc
    _ ≤ ∑ _i ∈ tiles, (N * p + 64 * G) := Finset.sum_le_sum hrow
    _ = (tiles.card : ℝ) * (N * p + 64 * G) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (9 * R^2) * (N * p + 64 * G) := mul_le_mul_of_nonneg_right htile (by positivity)
    _ = 9 * (N * (p * R^2) + 1600 * D * ((p * R^2)^2 / K)) := by
      dsimp [G]
      ring
    _ ≤ 9 * (N * (U * K) + 1600 * D * ((U * K)^2 / K)) := by
      gcongr
    _ = _ := by
      dsimp [N]
      field_simp

/-- The same grid bound when the probability law is indexed by the subtype
of candidate tiles. -/
theorem grid_pair_sum_le_on_tiles (tiles : Finset Vertex) {b a : ℕ} (hba : b ≤ a)
    (hcore : tiles ⊆ square 0 (2 ^ (a - b))) (w : tiles → tiles → ℝ)
    {p U K D : ℝ} (hp : 0 ≤ p) (hU : 0 ≤ U) (hK : 0 < K) (hD : 0 ≤ D)
    (hthin : p * ((2 : ℝ) ^ a / 2 ^ b)^2 ≤ U * K)
    (hnear : ∀ i j : tiles, tileSeparation b i j < 2 ^ (b + 30) → w i j ≤ p)
    (hfar : ∀ (i j : tiles) (l : ℕ),
      b + 30 ≤ l → l ≤ a + 5 → 2 ^ l ≤ tileSeparation b i j →
      tileSeparation b i j < 2 ^ (l + 1) →
      w i j ≤ p^2 * D * ((2 : ℝ) ^ a / 2 ^ l) / K) :
    (∑ i : tiles, ∑ j : tiles, w i j) ≤
      9 * (25 * (2 : ℝ)^58 * U + 1600 * D * U^2) * K := by
  classical
  let W (i j : Vertex) := if hi : i ∈ tiles then
    if hj : j ∈ tiles then w ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
  have hW (i j : tiles) : W i j = w i j := by simp [W, i.property, j.property]
  have hsum := grid_pair_sum_le tiles hba hcore W hp hU hK hD hthin
    (fun i hi j hj hn => (hW ⟨i, hi⟩ ⟨j, hj⟩).trans_le (hnear ⟨i, hi⟩ ⟨j, hj⟩ hn))
    (fun i hi j hj l h₁ h₂ h₃ h₄ =>
      (hW ⟨i, hi⟩ ⟨j, hj⟩).trans_le (hfar ⟨i, hi⟩ ⟨j, hj⟩ l h₁ h₂ h₃ h₄))
  calc
    _ = ∑ i ∈ tiles, ∑ j ∈ tiles, W i j := by
      simp_rw [← hW, Finset.univ_eq_attach, Finset.sum_attach]
      exact Finset.sum_attach tiles (fun i => ∑ j ∈ tiles, W i j)
    _ ≤ _ := hsum

end Lorentz.ArmCollisionSums
