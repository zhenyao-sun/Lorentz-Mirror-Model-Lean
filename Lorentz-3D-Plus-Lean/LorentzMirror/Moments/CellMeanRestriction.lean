import LorentzMirror.Moments.ActualCellVariance

open scoped BigOperators

namespace LorentzMirror.Moments

variable {C : Type*} [Fintype C] {L : C → Type*} [∀ i, Fintype (L i)]

/-- Restricting a post-cut cell mean to any nonempty old subfamily of
its complete lines costs at most the sum of the post-cut line-mean
deviations in that cell. The estimate sums over all cells. -/
theorem restrictedCellMeans_sq_le (old : ∀ i, Finset (L i))
    (hne : ∀ i, (old i).Nonempty) (mean : ∀ i, L i → ℝ) (base : C → ℝ) :
    (∑ i, ((∑ j ∈ old i, mean i j) / (old i).card - base i)^2) ≤
      ∑ i, ∑ j, (mean i j - base i)^2 := by
  classical
  apply Finset.sum_le_sum
  intro i _
  let n : ℝ := (old i).card
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast (hne i).card_pos
  have hn1 : 1 ≤ n := by
    dsimp only [n]
    exact_mod_cast (show 1 ≤ (old i).card from (hne i).card_pos)
  let v (j : L i) := mean i j - base i
  have he : (∑ j ∈ old i, mean i j) / n - base i = (∑ j ∈ old i, v j) / n := by
    simp only [v, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    change _ = ((∑ j ∈ old i, mean i j) - n * base i) / n
    field_simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (old i) (fun _ : L i => (1 : ℝ)) v
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  change (∑ j ∈ old i, v j)^2 ≤ n * ∑ j ∈ old i, (v j)^2 at hcs
  have hn2 : n ≤ n^2 := by nlinarith only [mul_nonneg hn.le (sub_nonneg.mpr hn1)]
  have hsum : 0 ≤ ∑ j ∈ old i, (v j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change (((∑ j ∈ old i, mean i j) / n - base i)^2) ≤ _
  rw [he, div_pow, div_le_iff₀ (sq_pos_of_pos hn)]
  have hf : (∑ j ∈ old i, (v j)^2) ≤ ∑ j, (v j)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  exact hcs.trans ((mul_le_mul_of_nonneg_right hn2 hsum).trans (by
    rw [mul_comm (n^2)]; exact mul_le_mul_of_nonneg_right hf (sq_nonneg n)))

namespace CutVolume

variable {d B : ℕ}

/-- Old complete lines retain their values on the post-cut core
restriction. This summed comparison handles the change from any
nonempty old family of complete lines to the post-cut cell mean. -/
theorem actualRestrictedCellMeans_energy (V : CutVolume d) (ω : Environment d)
    (mark : Site d → Bool) (c : C → Site d) (inj : Function.Injective c)
    (corners : Finset (Site d)) (mem : ∀ i, c i ∈ corners)
    (hcell : ∀ x ∈ corners, cellSites x B ⊆ V.sites)
    (disjoint : ∀ x ∈ corners, ∀ y ∈ corners, x ≠ y →
      Disjoint (cellSites x B) (cellSites y B))
    (line : ∀ i, L i → CellLine d B) (unique : ∀ i, Function.Injective (line i))
    (complete : ∀ i j, V.CompleteLine ω (hcell (c i) (mem i)) (line i j))
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (m : ∀ i, L i → ℕ) (hcard : ∀ i j, (lineMarks (c := c i) (line i j) mark).card = m i j + 1)
    (M : ℕ) (hm : ∀ i j, m i j ≤ M)
    (O : V.Orientation ω (V.retainedCore ω mark corners hcell))
    (u : V.Interior ω (V.retainedCore ω mark corners hcell) → ℝ) {h : ℝ} (hh : 0 < h)
    (old : ∀ i, Finset (L i)) (hne : ∀ i, (old i).Nonempty) :
    let point := fun i j => (lineMarks (c := c i) (line i j) mark).orderEmbOfFin (hcard i j)
    let E := fun i => MarkedContact (fun _ => c i) (line i) (fun j => point i j)
    let _ : ∀ i, Fintype (E i) := fun _ => Fintype.ofFinite _
    let value := fun i j k => u (V.markedLineVertex ω mark corners hcell (mem i) (line i j)
      (complete i j) (point i j k) (lineMarks_isMarked (line i j) mark (hcard i j) k))
    let mean := fun i j => (∑ k, value i j k) / (m i j + 1 : ℝ)
    let cellMean := fun i => (∑ j, mean i j) / Fintype.card (L i)
    (∀ i (S : Finset (L i)), 2 * S.card ≤ Fintype.card (L i) →
      h * (S.card : ℝ) ≤ (contactBoundary (fun e : E i => e.val.1.1) (fun e : E i => e.val.2.1) S).card) →
    (∑ i, ((∑ j ∈ old i, mean i j) / (old i).card - cellMean i)^2) ≤
      (64 * (d : ℝ)^2 * M * (M + 1)^2 / h^2) *
        (V.directed ω (V.retainedCore ω mark corners hcell) O).energy u := by
  classical
  intro point E inst value mean cellMean expand
  have hv := actualCellMeans_variance_sum V ω mark c inj corners mem hcell disjoint line unique
    complete blank m hcard M hm O u hh.le expand
  refine (restrictedCellMeans_sq_le old hne mean cellMean).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hh), mul_comm]
  exact hv

end CutVolume

end LorentzMirror.Moments
