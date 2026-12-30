import LorentzMirror.Moments.CellGroundingBond
import LorentzMirror.Moments.LineMeanCongestion

open scoped BigOperators

namespace LorentzMirror.Moments.CutVolume

variable {d B : ℕ} {F : Type*} [Fintype F]

/-- When every selected cell has its chosen cut, the selected
complete-line means have a single summed energy bound. Disjoint
cells allow the mark contacts and the interval drops to be charged
to the common jump graph with bounded multiplicity. -/
theorem chosenCut_lineMeans_energy (V : CutVolume d) (ω : Environment d)
    (mark : Site d → Bool) (corners : Finset (Site d))
    (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
    (c : F → Site d) (mem : ∀ i, c i ∈ corners) (inj : Function.Injective c)
    (disjoint : ∀ x ∈ corners, ∀ y ∈ corners, x ≠ y →
      Disjoint (cellSites x B) (cellSites y B))
    (line : F → CellLine d B)
    (complete : ∀ i, V.CompleteLine ω (hcell _ (mem i)) (line i))
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (m : F → ℕ) (hcard : ∀ i, (lineMarks (c := c i) (line i) mark).card = m i + 1)
    (M : ℕ) (hm : ∀ i, m i ≤ M) (chosen : ∀ i, Fin (m i + 1))
    (flag : ∀ i, V.cut (markedLineGroundBond (corner := c i) (line i)
      (((lineMarks (c := c i) (line i) mark).orderEmbOfFin (hcard i)) (chosen i))) = true) :
    let core := V.retainedCore ω mark corners hcell
    ∀ (O : V.Orientation ω core) (u : V.Interior ω core → ℝ),
      let _ : Fintype (V.Arrow ω core O) := V.instFintypeArrow ω core O
      let point := fun i => (lineMarks (c := c i) (line i) mark).orderEmbOfFin (hcard i)
      let value := fun i j => u (V.markedLineVertex ω mark corners hcell (mem i) (line i)
        (complete i) (point i j) (lineMarks_isMarked (line i) mark (hcard i) j))
      (∑ i, ((∑ k, value i k) / (m i + 1 : ℝ))^2) ≤
        (8 * (M : ℝ) + 4) * (V.directed ω core O).energy u := by
  classical
  intro core O u fin point value
  let _ : Fintype (V.Arrow ω core O) := fin
  have hd := V.actualLineSelectedMeans_comparison_sum ω mark corners hcell
    c mem disjoint line (fun _ _ h => inj (congrArg Prod.fst h)) complete blank m hcard M hm chosen O u
  have hg := cellGrounding_selected_marks_energy V ω mark corners hcell
    c mem (fun i j h => disjoint _ (mem i) _ (mem j) (fun he => h (inj he))) line
    (fun i => point i (chosen i)) complete
    (fun i => lineMarks_isMarked (line i) mark (hcard i) (chosen i)) flag O u
  let avg (i : F) := (∑ k, value i k) / (m i + 1 : ℝ)
  change (∑ i, (value i (chosen i) - avg i)^2) ≤
    4 * (M : ℝ) * (V.directed ω core O).energy u at hd
  change (∑ i, (value i (chosen i))^2) ≤ 2 * (V.directed ω core O).energy u at hg
  change (∑ i, (avg i)^2) ≤ _
  calc
    _ ≤ ∑ i, (2 * (value i (chosen i))^2 + 2 * (value i (chosen i) - avg i)^2) := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith only [sq_nonneg (2 * value i (chosen i) - avg i)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith only [hd, hg]

end LorentzMirror.Moments.CutVolume
