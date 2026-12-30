import LorentzMirror.Moments.PhysicalCellMeans
import LorentzMirror.Moments.GroundedCellMeans
import LorentzMirror.Moments.OldGroundingDual

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open MeasureTheory
open scoped BigOperators Classical unitInterval
variable {d B : ℕ} [NeZero B]

/-- Fix the old lines, marked contacts, and selected bonds before the
extra cuts. Their selected old means, evaluated on the actual post-cut
potential, obey one summed energy bound. -/
theorem oldPhysicalMeans_selected_energy (sites : Finset (Site d)) (ω : Environment d)
    (mark : Site d → Bool) (oldCut newCut : PhysicalBond d → Bool)
    (hcut : ∀ e, oldCut e = true → newCut e = true)
    (real : Finset (Site d)) (X : PhysicalCellMeans (CutVolume.mk sites oldCut) ω mark B real)
    (corners : Finset (Site d)) (hold : X.corners ⊆ corners)
    (hcell : ∀ x ∈ corners, cellSites x B ⊆ sites)
    (disjoint : ∀ x ∈ corners, ∀ y ∈ corners, x ≠ y →
      Disjoint (cellSites x B) (cellSites y B))
    (line : ∀ i, X.Lines i) (pick : ∀ i, Fin (X.markCount i (line i).val (line i).property + 1))
    {h : ℝ} (hh : 0 < h) (expand : X.Expands h) :
    let V := CutVolume.mk sites newCut
    let core := V.retainedCore ω mark corners hcell
    let bond := fun i => markedLineGroundBond (corner := X.corner i) (line i).val (X.point (line i) (pick i))
    ∀ (O : V.Orientation ω core) (u : V.Interior ω core → ℝ),
    let u₀ := u ∘ oldCoreVertexEmbedding sites ω mark oldCut newCut hcut X.corners corners hold
      X.corners_inside hcell
    let _ : Fintype (V.Arrow ω core O) := V.instFintypeArrow ω core O
    (∑ i, (if newCut (bond i) then X.mean u₀ i else 0)^2) ≤
      (16 * (X.maxMarks : ℝ) + 8 + 128 * (d : ℝ)^2 * X.maxMarks *
        (X.maxMarks + 1 : ℝ)^2 / h^2) * (V.directed ω core O).energy u := by
  classical
  intro V core bond O u u₀ inst
  let _ : Fintype (V.Arrow ω core O) := inst
  let A := {i : real // newCut (bond i) = true}
  let L (i : A) := X.Lines i.val
  let complete (i : A) (j : L i) :
      V.CompleteLine ω (hcell _ (hold (X.corner_mem i.val))) j.val :=
    completeLine_mono_cuts sites ω oldCut newCut hcut _ j.val j.property
  have hflag (i : A) : V.cut (markedLineGroundBond (corner := X.corner i.val) (line i.val).val
      (X.point (line i.val) (pick i.val))) = true := i.property
  have he := chosenCut_cellMeans_energy V ω mark (fun i : A => X.corner i.val)
    (fun _ _ he => Subtype.ext (X.corner_injective he)) corners (fun i => hold (X.corner_mem i.val))
    hcell disjoint (fun i (j : L i) => j.val) (fun _ _ _ => Subtype.ext)
    complete X.blank (fun i j => X.markCount i.val j.val j.property)
    (fun i j => X.marks i.val j.val j.property) X.maxMarks (fun i j => X.count_le i.val j.val j.property)
    (fun i => line i.val) (fun i => pick i.val) hflag O u hh (fun i => expand i.val)
  have hver (i : A) (j : L i) (k : Fin (X.markCount i.val j.val j.property + 1)) :
      u₀ (X.vertex i.val j (X.point j k) (lineMarks_isMarked j.val mark (X.marks _ _ _) k)) =
        u (V.markedLineVertex ω mark corners hcell (hold (X.corner_mem i.val))
          j.val (complete i j) (X.point j k) (lineMarks_isMarked j.val mark (X.marks _ _ _) k)) :=
    congrArg u (oldCoreVertexEmbedding_markedLine sites ω mark oldCut newCut hcut X.corners corners
      hold X.corners_inside hcell (X.corner i.val) (X.corner_mem i.val) j.val j.property _ _)
  let postMean (i : A) : ℝ :=
    (∑ j : L i, (∑ k, u (V.markedLineVertex ω mark corners hcell (hold (X.corner_mem i.val))
      j.val (complete i j) (X.point j k) (lineMarks_isMarked j.val mark (X.marks _ _ _) k))) /
        (X.markCount i.val j.val j.property + 1 : ℝ)) / Fintype.card (L i)
  have hmean (i : A) : X.mean u₀ i.val = postMean i := by
    unfold mean postMean
    rfl
  have he' : (∑ i : A, (X.mean u₀ i.val)^2) ≤
      (16 * (X.maxMarks : ℝ) + 8 + 128 * (d : ℝ)^2 * X.maxMarks *
        (X.maxMarks + 1 : ℝ)^2 / h^2) * (V.directed ω core O).energy u := by
    change (∑ i : A, (postMean i)^2) ≤ _ at he
    rw [show (∑ i : A, (X.mean u₀ i.val)^2) = ∑ i : A, (postMean i)^2 from
      Finset.sum_congr rfl (fun i _ => congrArg (fun z : ℝ => z^2) (hmean i))]
    exact he
  calc
    _ = ∑ i ∈ Finset.univ.filter (fun i : real => newCut (bond i) = true), (X.mean u₀ i)^2 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : newCut (bond i) = true <;> simp [hi]
    _ = ∑ i : A, (X.mean u₀ i.val)^2 :=
      Finset.sum_subtype _ (fun _ => Finset.mem_filter_univ _) _
    _ ≤ _ := he'

noncomputable def meanLinear {V : CutVolume d} {ω : Environment d} {mark : Site d → Bool}
    {real : Finset (Site d)} (X : PhysicalCellMeans V ω mark B real) (i : real) :
    (V.Interior ω X.core → ℝ) →ₗ[ℝ] ℝ where
  toFun u := X.mean u i
  map_add' := by
    intro u v
    simp only [mean, Pi.add_apply, Finset.sum_add_distrib, add_div]
  map_smul' := by
    intro a u
    simp only [mean, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_div_assoc, Finset.mul_sum]

/-- A representer fixed on the old physical straight subnetwork,
combined with the actual selected-cut cell means, pays the entire
pointwise grounding budget. -/
theorem oldPhysicalMeans_grounding_budget (sites : Finset (Site d)) (ω : Environment d)
    (mark : Site d → Bool) (oldCut newCut : PhysicalBond d → Bool)
    (hcut : ∀ e, oldCut e = true → newCut e = true)
    (real : Finset (Site d)) (X : PhysicalCellMeans (CutVolume.mk sites oldCut) ω mark B real)
    (corners : Finset (Site d)) (hold : X.corners ⊆ corners)
    (hcell : ∀ x ∈ corners, cellSites x B ⊆ sites)
    (disjoint : ∀ x ∈ corners, ∀ y ∈ corners, x ≠ y →
      Disjoint (cellSites x B) (cellSites y B))
    (line : ∀ i, X.Lines i) (pick : ∀ i, Fin (X.markCount i (line i).val (line i).property + 1))
    {h : ℝ} (hh : 0 < h) (expand : X.Expands h) :
    let V₀ := CutVolume.mk sites oldCut
    let V₁ := CutVolume.mk sites newCut
    let core := V₁.retainedCore ω mark corners hcell
    let bond := fun i => markedLineGroundBond (corner := X.corner i) (line i).val (X.point (line i) (pick i))
    ∀ (O₀ : V₀.Orientation ω X.core) (O₁ : V₁.Orientation ω core)
      (edge : Finset (V₀.Arrow ω X.core O₀))
      (_hgeom : ∀ e ∈ edge, OldSubnetworkEdge mark e.val)
      (r : real → edge → ℝ)
      (_hrep : ∀ i v, X.mean v i = ∑ e : edge, r i e *
        (V₀.directed ω X.core O₀).gradient (DirectedNetwork.zeroExtend v) e.val)
      (rate : Set.Icc (0 : ℝ) 1) (mass : real → ℝ)
      (u : V₁.Interior ω core → ℝ),
    let u₀ := u ∘ oldCoreVertexEmbedding sites ω mark oldCut newCut hcut X.corners corners hold
      X.corners_inside hcell
    let _ : Fintype (V₁.Arrow ω core O₁) := V₁.instFintypeArrow ω core O₁
    let K : ℝ := 16 * (X.maxMarks : ℝ) + 8 + 128 * (d : ℝ)^2 * X.maxMarks *
        (X.maxMarks + 1 : ℝ)^2 / h^2
    (∑ i, mass i * X.mean u₀ i)^2 ≤
      groundingBudget rate mass r (fun i => newCut (bond i)) K * (V₁.directed ω core O₁).energy u := by
  intro V₀ V₁ core bond O₀ O₁ edge hgeom r hrep rate mass u u₀ inst K
  have hs := oldPhysicalMeans_selected_energy sites ω mark oldCut newCut hcut real X corners hold
    hcell disjoint line pick hh expand O₁ u
  exact oldCell_grounding_dual sites ω mark oldCut newCut hcut X.corners corners hold
    X.corners_inside hcell O₀ O₁ edge hgeom X.blank (X.meanLinear) r hrep rate mass bond K u hs

/-- The first mark on any chosen old complete line with a successor
provides an internal bond. One such bond per physical cell gives
the inverse-rate expected budget under the actual lattice cut law. -/
theorem actualCellGrounding_firstMark_budget {V : CutVolume d} {ω : Environment d}
    {mark : Site d → Bool} {real : Finset (Site d)}
    (X : PhysicalCellMeans V ω mark B real)
    (line : ∀ i, X.Lines i) (many : ∀ i, 0 < X.markCount i (line i).val (line i).property)
    {E : Type*} [Fintype E] :
    let pick := fun i => (⟨0, Nat.zero_lt_succ _⟩ : Fin (X.markCount i (line i).val (line i).property + 1))
    let bond := fun i => markedLineGroundBond (corner := X.corner i) (line i).val (X.point (line i) (pick i))
    Function.Injective bond ∧
      ∀ (rate : I) (hr : 0 < (rate : ℝ)) (mass : real → ℝ) (r : real → E → ℝ)
        (K R : ℝ), (∀ i, ∑ e, (r i e)^2 ≤ R) →
      (∫ cuts, groundingBudget rate mass r (fun i => cuts (bond i)) K ∂latticeCutLaw d rate) ≤
        (8 * max R 0 + 2 * K) * (∑ i, (mass i)^2) / rate := by
  classical
  intro pick bond
  have hi (i : real) :
      (line i).val.site (X.corner i) (X.point (line i) (pick i)) +
        Port.displacement ((line i).val.axis,true) ∈ cellSites (X.corner i) B := by
    obtain ⟨_, _, _, hs⟩ := markedLineGroundBond_exists (corner := X.corner i) (line i).val mark
      (many i) (X.marks i (line i).val (line i).property)
    exact hs
  have hb : Function.Injective bond := by
    intro i j he
    by_contra! hn
    exact chosen_cell_bond_ne (line i).val (line j).val
      (X.point (line i) (pick i)) (X.point (line j) (pick j))
      (X.corners_disjoint _ (X.corner_mem i) _ (X.corner_mem j) (fun hc => hn (X.corner_injective hc)))
      (hi i) he
  refine ⟨hb, ?_⟩
  intro rate hr mass r K R hR
  exact integral_groundingBudget_lattice_le rate hr bond hb mass r K R hR

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans
