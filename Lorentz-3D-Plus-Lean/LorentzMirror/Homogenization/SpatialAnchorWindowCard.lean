import LorentzMirror.Homogenization.SpatialAnchorHeightSlices

open MeasureTheory
open scoped Classical ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero B]

/-- The physical comparison window translates by the exact elementary
cell offset. Its cardinality is independent of the spatial cell. -/
theorem anchorWindowSites_card_eq_at_zero (q : Site d) (R : ℕ) :
    (anchorWindowSites B q R).card = (anchorWindowSites B (0 : Site d) R).card := by
  let X := cellOffset B q
  let e : Site d ↪ Site d := ⟨fun x => X+x,fun _ _ h => add_left_cancel h⟩
  have he : (anchorWindowSites B (0 : Site d) R).map e = anchorWindowSites B q R := by
    have hc (a : Site d) : gridCellCorner B (q+a) = X + gridCellCorner B a := by
      ext j
      simp [X,cellOffset,gridCellCorner,Pi.add_apply,mul_add]
    ext y
    simp only [Finset.mem_map,anchorWindowSites,Finset.mem_biUnion,zero_add,CutVolume.cellSites,Finset.mem_image,
      Finset.mem_univ,true_and,hc]
    constructor
    · rintro ⟨x,⟨a,ha,t,rfl⟩,rfl⟩
      exact ⟨a,ha,t,by funext j; exact add_assoc _ _ _⟩
    · rintro ⟨a,ha,t,rfl⟩
      exact ⟨gridCellCorner B a + _,⟨a,ha,t,rfl⟩,by funext j; exact (add_assoc _ _ _).symm⟩
  rw [← he,Finset.card_map]

/-- The summable high-route cost holds uniformly over all physical
observation cells with the same deterministic tail majorant. -/
theorem neighborAnchorHeightBudget_eq_at_zero (q : Site d) (r : ℝ≥0∞) (j : ℕ) :
    neighborAnchorHeightBudget (B := B) (b := b) q r j =
      neighborAnchorHeightBudget (B := B) (b := b) (0 : Site d) r j := by
  simp [neighborAnchorHeightBudget,anchorWindowSites_card_eq_at_zero]

end LorentzMirror.Homogenization
