import LorentzMirror.Moments.OldPhysicalGrounding
import LorentzMirror.Moments.CellMeanRestriction

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open scoped BigOperators Classical
variable {d B : ℕ} [NeZero B] {V : CutVolume d} {ω : Environment d} {mark : Site d → Bool}
    {real : Finset (Site d)} (X : PhysicalCellMeans V ω mark B real)

/-- A line mean computed using its actual finite set of marks. -/
noncomputable def physicalLineMean (u : V.Interior ω X.core → ℝ) (i : real) (L : X.Lines i) : ℝ :=
  (∑ k ∈ lineMarks (c := X.corner i) L.val mark,
    if hk : mark (L.val.site (X.corner i) k) = true then u (X.vertex i L k hk) else 0) /
      (lineMarks (c := X.corner i) L.val mark).card

theorem physicalLineMean_eq (u : V.Interior ω X.core → ℝ) (i : real) (L : X.Lines i) :
    X.physicalLineMean u i L =
      (∑ j, u (X.vertex i L (X.point L j)
        (lineMarks_isMarked L.val mark (X.marks i L.val L.property) j))) /
        (X.markCount i L.val L.property + 1 : ℝ) := by
  classical
  let S := lineMarks (c := X.corner i) L.val mark
  let f (k : Fin B) := if hk : mark (L.val.site (X.corner i) k) = true then u (X.vertex i L k hk) else 0
  have he : (Finset.univ.image (X.point L)) = S := Finset.image_orderEmbOfFin_univ _ _
  have hsum : (∑ k ∈ S, f k) = ∑ j, u (X.vertex i L (X.point L j)
      (lineMarks_isMarked L.val mark (X.marks i L.val L.property) j)) := by
    rw [← he, Finset.sum_image (fun _ _ _ _ hx => (X.point L).injective hx)]
    apply Finset.sum_congr rfl
    intro j _
    exact dite_eq_left (lineMarks_isMarked L.val mark (X.marks i L.val L.property) j)
  have hc : (S.card : ℝ) = X.markCount i L.val L.property + 1 := by
    exact_mod_cast X.marks i L.val L.property
  change (∑ k ∈ S, f k) / (S.card : ℝ) = _
  rw [hsum, hc]

theorem mean_eq_physicalLineMean (u : V.Interior ω X.core → ℝ) (i : real) :
    X.mean u i = (∑ L, X.physicalLineMean u i L) / Fintype.card (X.Lines i) := by
  simp only [mean, physicalLineMean_eq]

/-- Replacing the mean of any nonempty embedded subfamily of complete
lines by the full physical cell mean costs the sum of its cell
contact variances. -/
theorem embeddedLineMeans_energy {C : Type*} [Fintype C] {L : C → Type*}
    [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (cell : C ↪ real) (row : ∀ i, L i ↪ X.Lines (cell i))
    (O : V.Orientation ω X.core) (u : V.Interior ω X.core → ℝ) {h : ℝ} (hh : 0 < h)
    (expand : X.Expands h) :
    (∑ i, ((∑ j, X.physicalLineMean u (cell i) (row i j)) / Fintype.card (L i) - X.mean u (cell i))^2) ≤
      (64 * (d : ℝ)^2 * X.maxMarks * (X.maxMarks + 1 : ℝ)^2 / h^2) *
        (V.directed ω X.core O).energy u := by
  classical
  have hv := actualCellMeans_variance_sum V ω mark X.corner X.corner_injective X.corners X.corner_mem
    X.corners_inside X.corners_disjoint (fun _ (L : X.Lines _) => L.val)
    (fun _ _ _ => Subtype.ext) (fun _ L => L.property) X.blank
    (fun i L => X.markCount i L.val L.property) (fun i L => X.marks i L.val L.property)
    X.maxMarks (fun i L => X.count_le i L.val L.property) O u hh.le expand
  let t (i : real) (L : X.Lines i) := (X.physicalLineMean u i L - X.mean u i)^2
  have hv' : h^2 * (∑ i, ∑ j, t i j) ≤
      64 * (d : ℝ)^2 * X.maxMarks * (X.maxMarks + 1 : ℝ)^2 * (V.directed ω X.core O).energy u := by
    simpa only [t, physicalLineMean_eq, mean, point, vertex] using hv
  have hs (i : C) : ((∑ j, X.physicalLineMean u (cell i) (row i j)) / Fintype.card (L i) -
      X.mean u (cell i))^2 ≤ ∑ j, t (cell i) j := by
    let f (j : L i) := X.physicalLineMean u (cell i) (row i j) - X.mean u (cell i)
    let N : ℝ := Fintype.card (L i)
    have hN : 1 ≤ N := by
      dsimp only [N]
      exact_mod_cast (show 1 ≤ Fintype.card (L i) from Fintype.card_pos)
    have hpos : 0 < N := by linarith
    have hsum : (∑ j, X.physicalLineMean u (cell i) (row i j)) / N -
        X.mean u (cell i) = (∑ j, f j) / N := by
      simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change _ = ((∑ j, X.physicalLineMean u (cell i) (row i j)) - N * X.mean u (cell i)) / N
      field_simp
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : L i => (1 : ℝ)) f
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    have hnn : N ≤ N^2 := by nlinarith only [mul_nonneg hpos.le (sub_nonneg.mpr hN)]
    have ht : (∑ j, f j^2) ≤ ∑ j, t (cell i) j := by
      calc
        _ = ∑ j ∈ Finset.univ.image (row i), t (cell i) j :=
          (Finset.sum_image (fun _ _ _ _ he => (row i).injective he)).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => sq_nonneg _)
    change (((∑ j, X.physicalLineMean u (cell i) (row i j)) / N - X.mean u (cell i))^2) ≤ _
    rw [hsum, div_pow, div_le_iff₀ (sq_pos_of_pos hpos)]
    exact hcs.trans ((mul_le_mul_of_nonneg_right hnn (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (by
      rw [mul_comm (N^2)]; exact mul_le_mul_of_nonneg_right ht (sq_nonneg N)))
  have htot := Finset.sum_le_sum (s := (Finset.univ : Finset C)) fun i _ => hs i
  have hsub : (∑ i : C, ∑ j, t (cell i) j) ≤ ∑ i, ∑ j, t i j := by
    calc
      _ = ∑ i ∈ Finset.univ.image cell, ∑ j, t i j :=
        (Finset.sum_image (fun _ _ _ _ he => cell.injective he)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
        Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hh), mul_comm]
  exact (mul_le_mul_of_nonneg_left (htot.trans hsub) (sq_nonneg h)).trans hv'

theorem corners_mono_aligned {W : CutVolume d} {real' : Finset (Site d)}
    (Y : PhysicalCellMeans W ω mark B real') (hincl : real ⊆ real') (horigin : X.origin = Y.origin) :
    X.corners ⊆ Y.corners := by
  unfold corners
  rw [horigin]
  exact Finset.image_subset_image hincl

set_option maxHeartbeats 800000 in
/-- The old physical line family embeds in the post-cut complete
family. Its old mean on the restricted potential uses exactly the
same physical marked values, so the subset variance bound applies
to the actual old-to-new mean replacement. -/
theorem actualOldFamilyMeans_energy
    (sites : Finset (Site d)) (ω : Environment d) (mark : Site d → Bool)
    (oldCut newCut : PhysicalBond d → Bool)
    (hcut : ∀ b, oldCut b = true → newCut b = true)
    (old new : Finset (Site d)) (incl : old ⊆ new)
    (X₀ : PhysicalCellMeans (CutVolume.mk sites oldCut) ω mark B old)
    (X₁ : PhysicalCellMeans (CutVolume.mk sites newCut) ω mark B new)
    (origin : X₀.origin = X₁.origin) [∀ i, Nonempty (X₀.Lines i)]
    (O : (CutVolume.mk sites newCut).Orientation ω X₁.core)
    (u : (CutVolume.mk sites newCut).Interior ω X₁.core → ℝ)
    {h : ℝ} (hh : 0 < h) (expand : X₁.Expands h) :
    let j : old ↪ new := ⟨fun i => ⟨i.val,incl i.property⟩, fun _ _ he =>
      Subtype.ext (congrArg (fun z : new => z.val) he)⟩
    let u₀ := u ∘ oldCoreVertexEmbedding sites ω mark oldCut newCut hcut X₀.corners X₁.corners
      (X₀.corners_mono_aligned X₁ incl origin) X₀.corners_inside X₁.corners_inside
    let _ : Fintype ((CutVolume.mk sites newCut).Arrow ω X₁.core O) :=
      (CutVolume.mk sites newCut).instFintypeArrow ω X₁.core O
    (∑ i : old, (X₀.mean u₀ i - X₁.mean u (j i))^2) ≤
      (64 * (d : ℝ)^2 * X₁.maxMarks * (X₁.maxMarks + 1 : ℝ)^2 / h^2) *
        ((CutVolume.mk sites newCut).directed ω X₁.core O).energy u := by
  classical
  intro j u₀ fin
  let _ : Fintype ((CutVolume.mk sites newCut).Arrow ω X₁.core O) := fin
  have ha (i : old) : X₁.corner (j i) = X₀.corner i :=
    congrArg (fun o => scaledCellCorner o B i.val) origin.symm
  let lift (i : old) (L : X₀.Lines i) : X₁.Lines (j i) := ⟨L.val, by
    have hp := completeLine_mono_cuts sites ω oldCut newCut hcut (X₀.inside i) L.val L.property
    simpa only [ha] using hp⟩
  let row (i : old) : X₀.Lines i ↪ X₁.Lines (j i) :=
    ⟨lift i, fun _ _ he => Subtype.ext (congrArg (fun z : X₁.Lines (j i) => z.val) he)⟩
  have he (i : old) (L : X₀.Lines i) :
      X₀.physicalLineMean u₀ i L = X₁.physicalLineMean u (j i) (row i L) := by
    have hs : lineMarks (c := X₀.corner i) L.val mark =
        lineMarks (c := X₁.corner (j i)) (row i L).val mark := by
      change _ = lineMarks (c := X₁.corner (j i)) L.val mark
      rw [ha]
    have hu (k : Fin B) (hk₀ : mark (L.val.site (X₀.corner i) k) = true)
        (hk₁ : mark ((row i L).val.site (X₁.corner (j i)) k) = true) :
        u₀ (X₀.vertex i L k hk₀) = u (X₁.vertex (j i) (row i L) k hk₁) := by
      apply congrArg u
      apply Subtype.ext
      apply Subtype.ext
      change L.val.site (X₀.corner i) k = L.val.site (X₁.corner (j i)) k
      rw [ha]
    let S₀ := lineMarks (c := X₀.corner i) L.val mark
    let S₁ := lineMarks (c := X₁.corner (j i)) (row i L).val mark
    let f₀ (k : Fin B) := if hk : mark (L.val.site (X₀.corner i) k) = true
      then u₀ (X₀.vertex i L k hk) else 0
    let f₁ (k : Fin B) := if hk : mark ((row i L).val.site (X₁.corner (j i)) k) = true
      then u (X₁.vertex (j i) (row i L) k hk) else 0
    have hsum : (∑ k ∈ S₀, f₀ k) = ∑ k ∈ S₁, f₁ k := by
      refine Finset.sum_congr hs (fun k hk => ?_)
      have hmem : k ∈ S₀ := by rw [show S₀ = S₁ from hs]; exact hk
      have hk₀ := (mem_lineMarks (c := X₀.corner i) L.val mark k).mp hmem
      have hk₁ := (mem_lineMarks (c := X₁.corner (j i)) (row i L).val mark k).mp hk
      simp only [f₀, f₁, dite_eq_left hk₀, dite_eq_left hk₁]
      exact hu k hk₀ hk₁
    change (∑ k ∈ S₀, f₀ k) / (S₀.card : ℝ) = (∑ k ∈ S₁, f₁ k) / (S₁.card : ℝ)
    have hn : S₀.card = S₁.card := congrArg Finset.card hs
    rw [hsum, hn]
  have he' (i : old) : X₀.mean u₀ i = (∑ L, X₁.physicalLineMean u (j i) (row i L)) /
      Fintype.card (X₀.Lines i) := by
    rw [mean_eq_physicalLineMean]
    exact congrArg (fun z : ℝ => z / Fintype.card (X₀.Lines i))
      (Finset.sum_congr rfl (fun L _ => he i L))
  refine (le_of_eq ?_).trans (X₁.embeddedLineMeans_energy j row O u hh expand)
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun z : ℝ => (z - X₁.mean u (j i))^2) (he' i)

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans
