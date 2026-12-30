import LorentzMirror.Moments.CellMarkDeviation

namespace LorentzMirror.Moments

open scoped BigOperators

/-- Extend a selected mark on a subfamily of distinct line labels
to one selected mark on every line. The same squared deviation
budget bounds the original subfamily. -/
theorem selectedMarks_charge_le {A S : Type*} [Fintype A] [Fintype S]
    {m : S → ℕ} (tag : A ↪ S) (pick : ∀ a, Fin (m (tag a) + 1))
    (value : ∀ i : S, Fin (m i + 1) → ℝ) (mean : S → ℝ) :
    ∃ all : ∀ i : S, Fin (m i + 1),
      (∀ a, all (tag a) = pick a) ∧
      (∑ a, (value (tag a) (pick a) - mean (tag a))^2) ≤
        ∑ i, (value i (all i) - mean i)^2 := by
  classical
  let all (i : S) : Fin (m i + 1) :=
    if hi : ∃ a, tag a = i then
      Fin.cast (congrArg (fun j => m j + 1) hi.choose_spec) (pick hi.choose)
    else 0
  have hsame (a : A) : all (tag a) = pick a := by
    have h : ∃ j, tag j = tag a := ⟨a, rfl⟩
    rw [show all (tag a) = _ from dite_eq_left h]
    have ha := tag.injective h.choose_spec
    exact Fin.ext (congrArg (fun q => (pick q).val) ha)
  refine ⟨all, hsame, ?_⟩
  let cost (i : S) := (value i (all i) - mean i)^2
  calc
    _ = ∑ a, cost (tag a) := Finset.sum_congr rfl (fun a _ => by simp only [cost, hsame])
    _ = ∑ i ∈ Finset.univ.image tag, cost i :=
      (Finset.sum_image (fun _ _ _ _ h => tag.injective h)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

namespace CutVolume

variable {d B : ℕ} {C : Type*} [Fintype C] {L : C → Type*} [∀ i, Fintype (L i)]

/-- The nearest marks on one family of signed face ports use the same
summed cell variance as all complete lines, provided the physical
line occurrences in the family are distinct. -/
theorem actualFaceMarkSubset_charge {A : Type*} [Fintype A] (V : CutVolume d) (ω : Environment d)
    (mark : Site d → Bool) (c : C → Site d) (inj : Function.Injective c)
    (corners : Finset (Site d)) (mem : ∀ i, c i ∈ corners)
    (hcell : ∀ x ∈ corners, cellSites x B ⊆ V.sites)
    (disjoint : ∀ x ∈ corners, ∀ y ∈ corners, x ≠ y →
      Disjoint (cellSites x B) (cellSites y B))
    (line : ∀ i, L i → CellLine d B) (unique : ∀ i, Function.Injective (line i))
    (complete : ∀ i j, V.CompleteLine ω (hcell (c i) (mem i)) (line i j))
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (m : ∀ i, L i → ℕ) (hcard : ∀ i j, (lineMarks (c := c i) (line i j) mark).card = m i j + 1)
    (M : ℕ) (hm : ∀ i j, m i j ≤ M) (tag : A ↪ (Σ i, L i)) (pick : ∀ a, Fin (m (tag a).1 (tag a).2 + 1))
    (u : V.Interior ω (V.retainedCore ω mark corners hcell) → ℝ) {C₀ : ℝ}
    (budget : V.LineJumpBudget ω mark corners hcell u C₀) {h : ℝ} (hh : 0 < h) :
    let point := fun i j => (lineMarks (c := c i) (line i j) mark).orderEmbOfFin (hcard i j)
    let E := fun i => MarkedContact (fun _ => c i) (line i) (fun j => point i j)
    let _ : ∀ i, Fintype (E i) := fun _ => Fintype.ofFinite _
    let value := fun i j k => u (V.markedLineVertex ω mark corners hcell (mem i) (line i j)
      (complete i j) (point i j k) (lineMarks_isMarked (line i j) mark (hcard i j) k))
    let mean := fun i j => (∑ k, value i j k) / (m i j + 1 : ℝ)
    let cellMean := fun i => (∑ j, mean i j) / Fintype.card (L i)
    (∀ i (S : Finset (L i)), 2 * S.card ≤ Fintype.card (L i) →
      h * (S.card : ℝ) ≤ (contactBoundary (fun e : E i => e.val.1.1) (fun e : E i => e.val.2.1) S).card) →
    (∑ a, (value (tag a).1 (tag a).2 (pick a) - cellMean (tag a).1)^2) ≤
      (8 * (M : ℝ) + 128 * (d : ℝ)^2 * M * (M + 1)^2 / h^2) *
        C₀ := by
  classical
  intro point E inst value mean cellMean expand
  obtain ⟨all, _, hsub⟩ := selectedMarks_charge_le tag pick
    (fun a : (Σ i, L i) => value a.1 a.2) (fun a => cellMean a.1)
  rw [Fintype.sum_sigma] at hsub
  exact hsub.trans (actualSelectedCellMarks_charge V ω mark c inj corners mem hcell disjoint
    line unique complete blank m hcard M hm (fun i j => all ⟨i,j⟩) u budget hh expand)

/-- The same bound with the full physical jump energy. -/
theorem actualFaceMarkSubset_energy {A : Type*} [Fintype A] (V : CutVolume d) (ω : Environment d)
    (mark : Site d → Bool) (c : C → Site d) (inj : Function.Injective c)
    (corners : Finset (Site d)) (mem : ∀ i, c i ∈ corners)
    (hcell : ∀ x ∈ corners, cellSites x B ⊆ V.sites)
    (disjoint : ∀ x ∈ corners, ∀ y ∈ corners, x ≠ y →
      Disjoint (cellSites x B) (cellSites y B))
    (line : ∀ i, L i → CellLine d B) (unique : ∀ i, Function.Injective (line i))
    (complete : ∀ i j, V.CompleteLine ω (hcell (c i) (mem i)) (line i j))
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (m : ∀ i, L i → ℕ) (hcard : ∀ i j, (lineMarks (c := c i) (line i j) mark).card = m i j + 1)
    (M : ℕ) (hm : ∀ i j, m i j ≤ M) (tag : A ↪ (Σ i, L i)) (pick : ∀ a, Fin (m (tag a).1 (tag a).2 + 1))
    (O : V.Orientation ω (V.retainedCore ω mark corners hcell))
    (u : V.Interior ω (V.retainedCore ω mark corners hcell) → ℝ) {h : ℝ} (hh : 0 < h) :
    let point := fun i j => (lineMarks (c := c i) (line i j) mark).orderEmbOfFin (hcard i j)
    let E := fun i => MarkedContact (fun _ => c i) (line i) (fun j => point i j)
    let _ : ∀ i, Fintype (E i) := fun _ => Fintype.ofFinite _
    let value := fun i j k => u (V.markedLineVertex ω mark corners hcell (mem i) (line i j)
      (complete i j) (point i j k) (lineMarks_isMarked (line i j) mark (hcard i j) k))
    let mean := fun i j => (∑ k, value i j k) / (m i j + 1 : ℝ)
    let cellMean := fun i => (∑ j, mean i j) / Fintype.card (L i)
    (∀ i (S : Finset (L i)), 2 * S.card ≤ Fintype.card (L i) →
      h * (S.card : ℝ) ≤ (contactBoundary (fun e : E i => e.val.1.1) (fun e : E i => e.val.2.1) S).card) →
    (∑ a, (value (tag a).1 (tag a).2 (pick a) - cellMean (tag a).1)^2) ≤
      (8 * (M : ℝ) + 128 * (d : ℝ)^2 * M * (M + 1)^2 / h^2) *
        (V.directed ω (V.retainedCore ω mark corners hcell) O).energy u := by
  exact actualFaceMarkSubset_charge V ω mark c inj corners mem hcell disjoint line unique complete blank m hcard M hm tag pick u
    (V.totalLineJumpBudget ω mark corners hcell O u) hh

end CutVolume

end LorentzMirror.Moments
