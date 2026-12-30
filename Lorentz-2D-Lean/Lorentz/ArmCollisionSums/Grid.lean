module

public import Lorentz.FiniteTrace
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.ArmCollisionSums

/-- The indices are integral coordinates on a grid of physical spacing (20cdot2^b). -/
def tileCenter (anchor : Vertex) (b : ℕ) (i : Vertex) : Vertex :=
  (anchor.1 + (20 * (2 : ℤ) ^ b) * i.1, anchor.2 + (20 * (2 : ℤ) ^ b) * i.2)

def latticeSeparation (i j : Vertex) : ℕ :=
  max (j.1 - i.1).natAbs (j.2 - i.2).natAbs

def tileSeparation (b : ℕ) (i j : Vertex) : ℕ :=
  (20 * 2 ^ b) * latticeSeparation i j

theorem tileSeparation_eq (anchor : Vertex) (b : ℕ) (i j : Vertex) :
    latticeSeparation (tileCenter anchor b i) (tileCenter anchor b j) =
      tileSeparation b i j := by
  have h₁ : (tileCenter anchor b j).1 - (tileCenter anchor b i).1 =
      (20 * (2 : ℤ) ^ b) * (j.1 - i.1) := by simp only [tileCenter]; ring
  have h₂ : (tileCenter anchor b j).2 - (tileCenter anchor b i).2 =
      (20 * (2 : ℤ) ^ b) * (j.2 - i.2) := by simp only [tileCenter]; ring
  unfold latticeSeparation tileSeparation
  simp only [h₁, h₂, Int.natAbs_mul, Int.natAbs_pow]
  norm_num
  rfl

private theorem mem_square_of_latticeSeparation {i j : Vertex} {r : ℕ}
    (h : latticeSeparation i j ≤ r) : j ∈ square i r := by
  have hx := (max_le_iff.mp h).1
  have hy := (max_le_iff.mp h).2
  have hx' : |j.1 - i.1| ≤ (r : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hx
  have hy' : |j.2 - i.2| ≤ (r : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hy
  obtain ⟨_, _⟩ := abs_le.mp hx'
  obtain ⟨_, _⟩ := abs_le.mp hy'
  exact (mem_square _ _ _).mpr ⟨by omega, by omega, by omega, by omega⟩

private theorem grid_card_square (i : Vertex) (r : ℕ) : (square i r).card = (2 * r + 1)^2 := by
  unfold square
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
  have hx : (i.1 + (r : ℤ) + 1 - (i.1 - r)).toNat = 2 * r + 1 := by omega
  have hy : (i.2 + (r : ℤ) + 1 - (i.2 - r)).toNat = 2 * r + 1 := by omega
  simp [hx, hy, pow_two]

/-- For a fixed tile, the number of candidate neighbors through separation
index (l) is at most (25cdot (2^l/2^b)^2), uniformly in the core. -/
theorem tile_neighbors_card (tiles : Finset Vertex) (i : Vertex) {b l : ℕ} (hbl : b ≤ l) :
    ((tiles.filter fun j => tileSeparation b i j < 2 ^ (l + 1)).card : ℝ) ≤
      25 * ((2 : ℝ) ^ l / 2 ^ b)^2 := by
  classical
  let Q : ℕ := 2 ^ (l - b)
  have hQ : 0 < Q := by positivity
  have hs : (2 : ℕ) ^ l = 2 ^ b * Q := by
    simp only [Q, ← pow_add, Nat.add_sub_of_le hbl]
  have hc : (tiles.filter fun j => tileSeparation b i j < 2 ^ (l + 1)).card ≤ (4 * Q + 1)^2 := by
    calc
      _ ≤ (square i (2 * Q)).card := by
        apply Finset.card_le_card
        intro j hj
        apply mem_square_of_latticeSeparation
        have h := (Finset.mem_filter.mp hj).2
        rw [tileSeparation, pow_succ, hs] at h
        have hsmall : 2 ^ b * latticeSeparation i j ≤ 2 ^ b * (2 * Q) := by
          calc
            _ ≤ (20 * 2 ^ b) * latticeSeparation i j := by gcongr; omega
            _ ≤ _ := by
              have hie : (2 : ℕ) ^ b * Q * 2 = 2 ^ b * (2 * Q) := by ring
              exact h.le.trans_eq hie
        exact Nat.le_of_mul_le_mul_left hsmall (by positivity)
      _ = _ := by rw [grid_card_square]; ring
  have hQc : (Q : ℝ) = (2 : ℝ) ^ l / 2 ^ b := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hs
    push_cast at h
    apply (eq_div_iff (by positivity : ((2 : ℝ) ^ b) ≠ 0)).2
    linarith only [h, mul_comm (Q : ℝ)]
  rw [← hQc]
  have hcR : ((tiles.filter fun j => tileSeparation b i j < 2 ^ (l + 1)).card : ℝ) ≤
      (4 * (Q : ℝ) + 1)^2 := by exact_mod_cast hc
  have hQ₁ : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  calc
    _ ≤ (4 * (Q : ℝ) + 1)^2 := hcR
    _ ≤ (5 * (Q : ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := by ring

theorem tile_bin_card (tiles : Finset Vertex) (i : Vertex) {b l : ℕ} (hbl : b ≤ l) :
    ((tiles.filter fun j => 2 ^ l ≤ tileSeparation b i j ∧
        tileSeparation b i j < 2 ^ (l + 1)).card : ℝ) ≤
      25 * ((2 : ℝ) ^ l / 2 ^ b)^2 := by
  apply le_trans _ (tile_neighbors_card tiles i hbl)
  have hsub : (tiles.filter fun j => 2 ^ l ≤ tileSeparation b i j ∧
      tileSeparation b i j < 2 ^ (l + 1)) ⊆
      (tiles.filter fun j => tileSeparation b i j < 2 ^ (l + 1)) := fun j hj =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2.2⟩
  exact_mod_cast Finset.card_le_card hsub

/-- Every diagonal index and every near neighbor is included in this
uniform bound, independent of the packing scale. -/
theorem tile_near_card (tiles : Finset Vertex) (i : Vertex) (b : ℕ) :
    ((tiles.filter fun j => tileSeparation b i j < 2 ^ (b + 30)).card : ℝ) ≤
      25 * (2 : ℝ) ^ 58 := by
  have h := tile_neighbors_card tiles i (show b ≤ b + 29 by omega)
  refine h.trans_eq ?_
  rw [pow_add, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ b ≠ 0), ← pow_mul]

/-- A core of radius at most (2^a) lies in this index box around the
grid origin. This counts all candidate tiles, including those with empty nominations. -/
theorem tile_core_card (tiles : Finset Vertex) {b a : ℕ} (hba : b ≤ a)
    (hcore : tiles ⊆ square 0 (2 ^ (a - b))) :
    (tiles.card : ℝ) ≤ 9 * ((2 : ℝ) ^ a / 2 ^ b)^2 := by
  let Q : ℕ := 2 ^ (a - b)
  have hQ : 0 < Q := by positivity
  have hs : (2 : ℕ) ^ a = 2 ^ b * Q := by
    simp only [Q, ← pow_add, Nat.add_sub_of_le hba]
  have hc := Finset.card_le_card hcore
  rw [grid_card_square] at hc
  have hQc : (Q : ℝ) = (2 : ℝ) ^ a / 2 ^ b := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hs
    push_cast at h
    apply (eq_div_iff (by positivity : ((2 : ℝ) ^ b) ≠ 0)).2
    linarith only [h, mul_comm (Q : ℝ)]
  rw [← hQc]
  have hcR : (tiles.card : ℝ) ≤ (2 * (Q : ℝ) + 1)^2 := by exact_mod_cast hc
  have hQ₁ : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  calc
    _ ≤ (2 * (Q : ℝ) + 1)^2 := hcR
    _ ≤ (3 * (Q : ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := by ring

/-- Both core indices fit in the largest separation bin (a+5). -/
theorem tile_core_separation_lt {b a : ℕ} (hba : b ≤ a) {i j : Vertex}
    (hi : i ∈ square 0 (2 ^ (a - b))) (hj : j ∈ square 0 (2 ^ (a - b))) :
    tileSeparation b i j < 2 ^ (a + 6) := by
  let Q : ℕ := 2 ^ (a - b)
  have hi' := (mem_square 0 i Q).mp hi
  have hj' := (mem_square 0 j Q).mp hj
  have hsep : latticeSeparation i j ≤ 2 * Q := by
    unfold latticeSeparation
    apply max_le
    · have hh : |j.1 - i.1| ≤ (↑(2 * Q) : ℤ) := by
        push_cast
        exact abs_le.mpr ⟨by omega, by omega⟩
      rw [← Int.natCast_natAbs] at hh
      exact_mod_cast hh
    · have hh : |j.2 - i.2| ≤ (↑(2 * Q) : ℤ) := by
        push_cast
        exact abs_le.mpr ⟨by omega, by omega⟩
      rw [← Int.natCast_natAbs] at hh
      exact_mod_cast hh
  have hs : (2 : ℕ) ^ b * Q = 2 ^ a := by
    simp only [Q, ← pow_add, Nat.add_sub_of_le hba]
  unfold tileSeparation
  calc
    _ ≤ (20 * 2 ^ b) * (2 * Q) := Nat.mul_le_mul_left _ hsep
    _ = 40 * (2 : ℕ) ^ a := by rw [← hs]; ring
    _ < _ := by
      rw [pow_add, mul_comm 40]
      exact Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)

end Lorentz.ArmCollisionSums
