import LorentzMirror.Moments.ActualCellVariance
import LorentzMirror.Moments.GroundedLineMeans

open scoped BigOperators

namespace LorentzMirror.Moments.CutVolume

variable {d B : ℕ} {C : Type*} [Fintype C] {L : C → Type*} [∀ i, Fintype (L i)]

/-- On any family of disjoint cells whose selected bonds are cut,
the squared means of the specified complete lines are collectively
controlled by the post-cut energy. The contact test is the expansion
test of the specified family of lines in each cell. In particular one
can keep the old families of lines on post-cut cells. -/
theorem chosenCut_cellMeans_energy (V : CutVolume d) (ω : Environment d)
    (mark : Site d → Bool) (c : C → Site d) (inj : Function.Injective c)
    (corners : Finset (Site d)) (mem : ∀ i, c i ∈ corners)
    (hcell : ∀ x ∈ corners, cellSites x B ⊆ V.sites)
    (disjoint : ∀ x ∈ corners, ∀ y ∈ corners, x ≠ y →
      Disjoint (cellSites x B) (cellSites y B))
    (line : ∀ i, L i → CellLine d B) (unique : ∀ i, Function.Injective (line i))
    (complete : ∀ i j, V.CompleteLine ω (hcell (c i) (mem i)) (line i j))
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (m : ∀ i, L i → ℕ) (hcard : ∀ i j, (lineMarks (c := c i) (line i j) mark).card = m i j + 1)
    (M : ℕ) (hm : ∀ i j, m i j ≤ M) (pick : ∀ i, L i) (chosen : ∀ i, Fin (m i (pick i) + 1))
    (flag : ∀ i, V.cut (markedLineGroundBond (corner := c i) (line i (pick i))
      (((lineMarks (c := c i) (line i (pick i)) mark).orderEmbOfFin (hcard i (pick i))) (chosen i))) = true)
    (O : V.Orientation ω (V.retainedCore ω mark corners hcell))
    (u : V.Interior ω (V.retainedCore ω mark corners hcell) → ℝ) {h : ℝ} (hh : 0 < h) :
    let point := fun i j => (lineMarks (c := c i) (line i j) mark).orderEmbOfFin (hcard i j)
    let E := fun i => MarkedContact (fun _ => c i) (line i) (fun j => point i j)
    let _ : ∀ i, Fintype (E i) := fun _ => Fintype.ofFinite _
    let value := fun i j k => u (V.markedLineVertex ω mark corners hcell (mem i) (line i j)
      (complete i j) (point i j k) (lineMarks_isMarked (line i j) mark (hcard i j) k))
    let mean := fun i j => (∑ k, value i j k) / (m i j + 1 : ℝ)
    let cellMean := fun i => (∑ j, mean i j) / Fintype.card (L i)
    let _ : Fintype (V.Arrow ω (V.retainedCore ω mark corners hcell) O) :=
      V.instFintypeArrow ω (V.retainedCore ω mark corners hcell) O
    (∀ i (S : Finset (L i)), 2 * S.card ≤ Fintype.card (L i) →
      h * (S.card : ℝ) ≤ (contactBoundary (fun e : E i => e.val.1.1) (fun e : E i => e.val.2.1) S).card) →
    (∑ i, (cellMean i)^2) ≤
      (16 * (M : ℝ) + 8 + (128 * (d : ℝ) ^ 2 * M * (M + 1 : ℝ) ^ 2) / h ^ 2) *
        (V.directed ω (V.retainedCore ω mark corners hcell) O).energy u := by
  classical
  intro point E inst value mean cellMean fin expand
  let _ : Fintype (V.Arrow ω (V.retainedCore ω mark corners hcell) O) := fin
  let energy := (V.directed ω (V.retainedCore ω mark corners hcell) O).energy u
  have hg := chosenCut_lineMeans_energy V ω mark corners hcell c mem inj disjoint
    (fun i => line i (pick i)) (fun i => complete i (pick i)) blank (fun i => m i (pick i))
    (fun i => hcard i (pick i)) M (fun i => hm i (pick i)) chosen flag O u
  change (∑ i, (mean i (pick i))^2) ≤ (8 * (M : ℝ) + 4) * energy at hg
  have hv := actualCellMeans_variance_sum V ω mark c inj corners mem hcell disjoint line unique
    complete blank m hcard M hm O u hh.le expand
  let K : ℝ := 64 * (d : ℝ) ^ 2 * M * (M + 1 : ℝ) ^ 2
  change h^2 * (∑ i, ∑ j, (mean i j - cellMean i)^2) ≤ K * energy at hv
  have hd : (∑ i, (mean i (pick i) - cellMean i)^2) ≤
      ∑ i, ∑ j, (mean i j - cellMean i)^2 := by
    apply Finset.sum_le_sum
    intro i _
    exact Finset.single_le_sum (fun j _ => sq_nonneg (mean i j - cellMean i))
      (Finset.mem_univ (pick i))
  have hde := (mul_le_mul_of_nonneg_left hd (sq_nonneg h)).trans hv
  have hd' : (∑ i, (mean i (pick i) - cellMean i)^2) ≤ K / h^2 * energy := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    simpa only [mul_comm] using hde
  calc
    _ ≤ ∑ i, (2 * (mean i (pick i))^2 + 2 * (mean i (pick i) - cellMean i)^2) := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith only [sq_nonneg (2 * mean i (pick i) - cellMean i)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      calc
        _ ≤ 2 * ((8 * (M : ℝ) + 4) * energy) + 2 * (K / h^2 * energy) :=
          add_le_add (mul_le_mul_of_nonneg_left hg (by norm_num))
            (mul_le_mul_of_nonneg_left hd' (by norm_num))
        _ = _ := by change _ = _ * energy; dsimp only [K]; ring

end LorentzMirror.Moments.CutVolume
