import LorentzMirror.Moments.MarkedIntervals
import Mathlib.Algebra.BigOperators.Intervals

open scoped BigOperators

namespace LorentzMirror.Moments

/-- Telescoping on a finite coordinate row costs the number of intervals,
irrespective of their physical lengths. -/
theorem line_sq_difference_le (m : ℕ) (v : ℕ → ℝ) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    (v i - v j) ^ 2 ≤ (m : ℝ) * ∑ k ∈ Finset.range m, (v (k + 1) - v k) ^ 2 := by
  have hforward (a b : ℕ) (hab : a ≤ b) (hb : b ≤ m) :
      (v b - v a) ^ 2 ≤ (m : ℝ) * ∑ k ∈ Finset.range m, (v (k + 1) - v k) ^ 2 := by
    have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico a b) (fun _ => (1 : ℝ)) (fun k => v (k + 1) - v k)
    have htel : (∑ k ∈ Finset.Ico a b, (v (k + 1) - v k)) = v b - v a := by
      rw [Finset.sum_Ico_eq_sub _ hab, Finset.sum_range_sub, Finset.sum_range_sub]
      ring
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, htel] at hs
    have hsize : ((Finset.Ico a b).card : ℝ) ≤ m := by
      rw [Nat.card_Ico]
      exact_mod_cast (Nat.sub_le b a).trans hb
    have hsub : Finset.Ico a b ⊆ Finset.range m := by
      intro k hk
      exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans_le hb)
    exact hs.trans (mul_le_mul hsize
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _))
  rcases le_total i j with h | h
  · rw [← neg_sub (v j) (v i), neg_sq]
    exact hforward i j h hj
  · exact hforward j i h hi

/-- Point-to-mean comparison for the marks on a line. The mean counts
the (m+1) marks uniformly, including both ends of the marked row. -/
theorem line_sq_mean_deviation_le (m : ℕ) (v : ℕ → ℝ) {i : ℕ} (hi : i ≤ m) :
    (v i - (∑ j ∈ Finset.range (m + 1), v j) / (m + 1 : ℝ)) ^ 2 ≤
      (m : ℝ) * ∑ k ∈ Finset.range m, (v (k + 1) - v k) ^ 2 := by
  let c : ℝ := (m : ℝ) + 1
  have hc : 0 < c := by dsimp [c]; positivity
  let E := ∑ k ∈ Finset.range m, (v (k + 1) - v k) ^ 2
  let s := Finset.range (m + 1)
  have hsum : (∑ j ∈ s, (v i - v j)) = c * v i - ∑ j ∈ s, v j := by
    simp [s, c, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_add]
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun j => v i - v j)
  have h2 : (∑ j ∈ s, (v i - v j) ^ 2) ≤ c * ((m : ℝ) * E) := by
    calc
      _ ≤ ∑ _j ∈ s, (m : ℝ) * E :=
        Finset.sum_le_sum (fun j hj =>
          line_sq_difference_le m v hi (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      _ = _ := by simp [s, c, nsmul_eq_mul, Nat.cast_add]
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsum] at h1
  have h3 : (c * v i - ∑ j ∈ s, v j) ^ 2 ≤ c * (c * ((m : ℝ) * E)) := by
    refine h1.trans ?_
    have he : ((s.card : ℕ) : ℝ) = c := by simp [s, c, Nat.cast_add]
    rw [he]
    exact mul_le_mul_of_nonneg_left h2 hc.le
  change (v i - (∑ j ∈ s, v j) / c) ^ 2 ≤ (m : ℝ) * E
  rw [sub_div' hc.ne', div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hc)).2
  convert h3 using 1 <;> ring

namespace CutVolume

variable {d B : ℕ} {corner : Site d} (V : CutVolume d)
variable (ω : Environment d) (mark : Site d → Bool)
variable (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
variable (hc : corner ∈ corners) (L : CellLine d B)
variable (hcomplete : V.CompleteLine ω (hcell corner hc) L)

local notation "core" => V.retainedCore ω mark corners hcell

/-- A point-to-mean comparison on a complete retained line whose marks
are enumerated in axial order. The cost is in the actual cut energy and
covers an arbitrary cut configuration between successive marks. -/
theorem markedLine_mean_comparison (m : ℕ)
    (point : Fin (m + 1) → Fin B) (hpoint : Function.Injective point)
    (hmark : ∀ j, mark (L.site corner (point j)) = true)
    (N : Fin m → ℕ) (idx : Fin m → ℕ → Fin B)
    (h : ∀ i, MarkedInterval (corner := corner) ω mark L (N i) (idx i))
    (hstart : ∀ i, idx i 0 = point i.castSucc)
    (hend : ∀ i, idx i (N i + 1) = point i.succ)
    (O : V.Orientation ω core) (u : V.Interior ω core → ℝ) (j : Fin (m + 1)) :
    let value := fun k => u (V.markedLineVertex ω mark corners hcell hc L hcomplete (point k) (hmark k))
    (value j - (∑ k, value k) / (m + 1 : ℝ)) ^ 2 ≤
      (4 * (m : ℝ)) * (V.directed ω core O).energy u := by
  classical
  intro value
  let v (k : ℕ) := if hk : k < m + 1 then value ⟨k, hk⟩ else 0
  have hv (k : Fin (m + 1)) : v k = value k := by
    exact dif_pos k.isLt
  have hsum :
      (∑ k ∈ Finset.range m, (v (k + 1) - v k) ^ 2) ≤ 4 * (V.directed ω core O).energy u := by
    have hi : Function.Injective (fun i => idx i 0) := by
      intro a b hab
      change idx a 0 = idx b 0 at hab
      rw [hstart, hstart] at hab
      exact Fin.castSucc_injective _ (hpoint hab)
    have hj : Function.Injective (fun i => idx i (N i + 1)) := by
      intro a b hab
      change idx a (N a + 1) = idx b (N b + 1) at hab
      rw [hend, hend] at hab
      exact Fin.succ_injective _ (hpoint hab)
    have hs := V.markedIntervals_comparison_sum ω mark corners hcell hc L hcomplete N idx h hi hj O u
    dsimp only at hs
    simp only [V.activeTail_lineMarkJump, DirectedNetwork.zeroExtend_inl] at hs
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => (v (k + 1) - v k) ^ 2)]
    refine le_trans ?_ hs
    apply Finset.sum_le_sum
    intro k _
    have ha : v k = value k.castSucc := hv k.castSucc
    have hb : v ((k : ℕ) + 1) = value k.succ := hv k.succ
    rw [ha, hb]
    have hpos : u (V.markedLineVertex ω mark corners hcell hc L hcomplete (idx k 0) (h k).first_mark) =
        value k.castSucc := by
      simp only [value, hstart]
    have hneg : u (V.markedLineVertex ω mark corners hcell hc L hcomplete
        (idx k (N k + 1)) (h k).last_mark) = value k.succ := by
      simp only [value, hend]
    rw [hpos, hneg, ← neg_sub (value k.castSucc) (value k.succ), neg_sq]
  have hp := line_sq_mean_deviation_le m v (i := j.val) (Nat.le_of_lt_succ j.isLt)
  rw [hv j, ← Fin.sum_univ_eq_sum_range v] at hp
  have hp' : (value j - (∑ k, value k) / (m + 1 : ℝ)) ^ 2 ≤
      (m : ℝ) * ∑ k ∈ Finset.range m, (v (k + 1) - v k) ^ 2 := by
    simpa only [hv] using hp
  exact hp'.trans ((mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg m)).trans_eq (by ring))

end CutVolume

end LorentzMirror.Moments
