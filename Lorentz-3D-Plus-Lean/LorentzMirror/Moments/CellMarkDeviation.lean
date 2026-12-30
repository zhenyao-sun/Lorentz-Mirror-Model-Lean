import LorentzMirror.Moments.ActualCellVariance

open scoped BigOperators

namespace LorentzMirror.Moments.CutVolume

variable {d B : ℕ} {C : Type*} [Fintype C] {L : C → Type*} [∀ i, Fintype (L i)]

/-- The marked incidences of all complete lines can be compared to
their own cell means using the actual common jump energy. Counting
all incidences also bounds any choice of one incidence per core site. -/
theorem actualCellMarkDeviations_energy (V : CutVolume d) (ω : Environment d)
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
    (∑ i, ∑ j, ∑ k, (value i j k - cellMean i)^2) ≤
      (8 * (M : ℝ) * (M + 1) + 128 * (d : ℝ)^2 * M * (M + 1)^3 / h^2) *
        (V.directed ω (V.retainedCore ω mark corners hcell) O).energy u := by
  classical
  intro point E inst value mean cellMean expand
  let energy := (V.directed ω (V.retainedCore ω mark corners hcell) O).energy u
  let S := Σ i, L i
  have hu : Function.Injective (fun a : S => (c a.1, line a.1 a.2)) := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ he
    have hh' : i = i' := inj (congrArg Prod.fst he)
    subst i'
    exact congrArg (Sigma.mk i) (unique i (congrArg Prod.snd he))
  have hd := V.actualLineMeans_comparison_sum ω mark corners hcell
    (fun a : S => c a.1) (fun a => mem a.1) disjoint (fun a => line a.1 a.2) hu
    (fun a => complete a.1 a.2) blank (fun a => m a.1 a.2) (fun a => hcard a.1 a.2)
    M (fun a => hm a.1 a.2) O u
  change (∑ a : S, ∑ k, (value a.1 a.2 k - mean a.1 a.2)^2) ≤
    4 * (M : ℝ) * (M + 1) * energy at hd
  rw [Fintype.sum_sigma] at hd
  have hv := actualCellMeans_variance_sum V ω mark c inj corners mem hcell disjoint line unique
    complete blank m hcard M hm O u hh.le expand
  let K : ℝ := 64 * (d : ℝ)^2 * M * (M + 1)^2
  change h^2 * (∑ i, ∑ j, (mean i j - cellMean i)^2) ≤ K * energy at hv
  have hv' : (∑ i, ∑ j, (mean i j - cellMean i)^2) ≤ K / h^2 * energy := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    simpa only [mul_comm] using hv
  have hr : (∑ i, ∑ j : L i, ∑ _ : Fin (m i j + 1), (mean i j - cellMean i)^2) ≤
      (M + 1 : ℝ) * (K / h^2 * energy) := by
    calc
      _ ≤ ∑ i, ∑ j, (M + 1 : ℝ) * (mean i j - cellMean i)^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right (hm i j) 1)
          (sq_nonneg _)
      _ ≤ _ := by
        simp only [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hv' (by positivity)
  calc
    _ ≤ ∑ i, ∑ j, ∑ k, (2 * (value i j k - mean i j)^2 + 2 * (mean i j - cellMean i)^2) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
      nlinarith only [sq_nonneg ((value i j k - mean i j) - (mean i j - cellMean i))]
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      calc
        _ ≤ 2 * (4 * (M : ℝ) * (M + 1) * energy) + 2 * ((M + 1 : ℝ) * (K / h^2 * energy)) :=
          add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num))
            (mul_le_mul_of_nonneg_left hr (by norm_num))
        _ = _ := by change _ = _ * energy; dsimp only [K]; ring

/-- Choosing one marked endpoint per complete line gives the linear
mark-count cost used for the shared and exterior face averages. -/
theorem actualSelectedCellMarks_charge (V : CutVolume d) (ω : Environment d)
    (mark : Site d → Bool) (c : C → Site d) (inj : Function.Injective c)
    (corners : Finset (Site d)) (mem : ∀ i, c i ∈ corners)
    (hcell : ∀ x ∈ corners, cellSites x B ⊆ V.sites)
    (disjoint : ∀ x ∈ corners, ∀ y ∈ corners, x ≠ y →
      Disjoint (cellSites x B) (cellSites y B))
    (line : ∀ i, L i → CellLine d B) (unique : ∀ i, Function.Injective (line i))
    (complete : ∀ i j, V.CompleteLine ω (hcell (c i) (mem i)) (line i j))
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (m : ∀ i, L i → ℕ) (hcard : ∀ i j, (lineMarks (c := c i) (line i j) mark).card = m i j + 1)
    (M : ℕ) (hm : ∀ i j, m i j ≤ M) (pick : ∀ i j, Fin (m i j + 1))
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
    (∑ i, ∑ j, (value i j (pick i j) - cellMean i)^2) ≤
      (8 * (M : ℝ) + 128 * (d : ℝ)^2 * M * (M + 1)^2 / h^2) *
        C₀ := by
  classical
  intro point E inst value mean cellMean expand
  let energy := C₀
  let S := Σ i, L i
  have hu : Function.Injective (fun a : S => (c a.1, line a.1 a.2)) := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ he
    have hh' : i = i' := inj (congrArg Prod.fst he)
    subst i'
    exact congrArg (Sigma.mk i) (unique i (congrArg Prod.snd he))
  have hd := V.actualLineSelectedMeans_charge ω mark corners hcell
    (fun a : S => c a.1) (fun a => mem a.1) disjoint (fun a => line a.1 a.2) hu
    (fun a => complete a.1 a.2) blank (fun a => m a.1 a.2) (fun a => hcard a.1 a.2)
    M (fun a => hm a.1 a.2) (fun a => pick a.1 a.2) u budget
  change (∑ a : S, (value a.1 a.2 (pick a.1 a.2) - mean a.1 a.2)^2) ≤
    4 * (M : ℝ) * energy at hd
  rw [Fintype.sum_sigma] at hd
  have hv := actualCellMeans_variance_charge V ω mark c inj corners mem hcell disjoint line unique
    complete blank m hcard M hm u budget hh.le expand
  let K : ℝ := 64 * (d : ℝ)^2 * M * (M + 1)^2
  change h^2 * (∑ i, ∑ j, (mean i j - cellMean i)^2) ≤ K * energy at hv
  have hv' : (∑ i, ∑ j, (mean i j - cellMean i)^2) ≤ K / h^2 * energy := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    simpa only [mul_comm] using hv
  calc
    _ ≤ ∑ i, ∑ j, (2 * (value i j (pick i j) - mean i j)^2 + 2 * (mean i j - cellMean i)^2) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      nlinarith only [sq_nonneg ((value i j (pick i j) - mean i j) - (mean i j - cellMean i))]
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      calc
        _ ≤ 2 * (4 * (M : ℝ) * energy) + 2 * (K / h^2 * energy) :=
          add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num))
            (mul_le_mul_of_nonneg_left hv' (by norm_num))
        _ = _ := by change _ = _ * energy; dsimp only [K]; ring

/-- The same bound with the full physical jump energy. -/
theorem actualSelectedCellMarks_energy (V : CutVolume d) (ω : Environment d)
    (mark : Site d → Bool) (c : C → Site d) (inj : Function.Injective c)
    (corners : Finset (Site d)) (mem : ∀ i, c i ∈ corners)
    (hcell : ∀ x ∈ corners, cellSites x B ⊆ V.sites)
    (disjoint : ∀ x ∈ corners, ∀ y ∈ corners, x ≠ y →
      Disjoint (cellSites x B) (cellSites y B))
    (line : ∀ i, L i → CellLine d B) (unique : ∀ i, Function.Injective (line i))
    (complete : ∀ i j, V.CompleteLine ω (hcell (c i) (mem i)) (line i j))
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (m : ∀ i, L i → ℕ) (hcard : ∀ i j, (lineMarks (c := c i) (line i j) mark).card = m i j + 1)
    (M : ℕ) (hm : ∀ i j, m i j ≤ M) (pick : ∀ i j, Fin (m i j + 1))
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
    (∑ i, ∑ j, (value i j (pick i j) - cellMean i)^2) ≤
      (8 * (M : ℝ) + 128 * (d : ℝ)^2 * M * (M + 1)^2 / h^2) *
        (V.directed ω (V.retainedCore ω mark corners hcell) O).energy u := by
  exact actualSelectedCellMarks_charge V ω mark c inj corners mem hcell disjoint line unique complete blank m hcard M hm pick u
    (V.totalLineJumpBudget ω mark corners hcell O u) hh

end LorentzMirror.Moments.CutVolume
