import LorentzMirror.Affine.SliceFaceLoss
import LorentzMirror.Affine.RetainedDefectCount

open scoped Classical BigOperators

namespace LorentzMirror.Affine.Raw

open Moments CutVolume

variable {d B : ℕ} [NeZero B] {V : CutVolume d} {ω : Environment d} {corner : Site d}

/-- Charge the actual incomplete lines to the exact transverse face
labels, with one copy for each of the coordinate axes. -/
theorem incompleteLines_card_le_face_loss (hcell : cellSites corner B ⊆ V.sites)
    (loss : ℕ) (hface : ∀ a : Fin d, (Finset.univ \ V.completeFacePorts ω hcell a).card ≤ loss) :
    (incompleteLines ω hcell).card ≤ d*loss := by
  let bad := incompleteLines ω hcell
  rw [Finset.card_eq_sum_card_fiberwise (s := bad) (t := (Finset.univ : Finset (Fin d)))
    (f := CellLine.axis) (fun _ _ => Finset.mem_univ _)]
  calc
    _ ≤ ∑ _a : Fin d, loss := by
      apply Finset.sum_le_sum
      intro a _
      apply le_trans _ (hface a)
      apply Finset.card_le_card_of_injOn
        (fun L : CellLine d B => if ha : L.axis = a then
          (⟨L,ha⟩ : FacePort a B) else ⟨CellLine.atOffset a (fun _ => 0),rfl⟩)
      · intro L hL
        obtain ⟨hb,ha⟩ := Finset.mem_filter.mp hL
        simp only [dif_pos ha]
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
        rw [V.mem_completeFacePorts ω hcell]
        exact (Finset.mem_filter.mp hb).2
      · intro L hL R hR he
        simp only [dif_pos (Finset.mem_filter.mp hL).2, dif_pos (Finset.mem_filter.mp hR).2] at he
        exact congrArg Subtype.val he
    _ = _ := by simp

/-- The physical good-cell defect count used in the exterior failure
budget, with the same mark cap on complete and incomplete lines.
The upper bound has face order even when one mark is charged by
several incomplete axes. -/
theorem retained_defect_card_of_slices
    (mark : Site d → Bool) (corners : Finset (Site d))
    (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites) (hc : corner ∈ corners)
    (haxis : Nonempty (Fin d)) [Nontrivial (Fin d)]
    (sliceCap markCap : ℕ)
    (hslice : ∀ axis tangent : Fin d, axis ≠ tangent →
      ∀ L : CellLine d B, L.axis = tangent →
      (Finset.univ.filter (fun k : Fin B =>
        ¬ V.CompleteLine ω (hcell corner hc)
          (CellLine.atOffset axis (Function.update L.base tangent k)))).card ≤ sliceCap)
    (hcap : ∀ L : CellLine d B, (markedLineSites mark L corner).card ≤ markCap) :
    (retainedDefects ω mark corners hcell corner).card ≤ d*(sliceCap*B^(d-2))*markCap := by
  have hface (a : Fin d) : (Finset.univ \ V.completeFacePorts ω (hcell corner hc) a).card ≤
      sliceCap*B^(d-2) := by
    obtain ⟨t,ht⟩ := exists_ne a
    exact incompleteFacePorts_card_of_slices (hcell corner hc) a t ht.symm sliceCap (hslice a t ht.symm)
  exact (retained_defect_card ω mark corners hcell hc haxis.some markCap (fun L _ => hcap L)).trans
    (Nat.mul_le_mul_right _ (incompleteLines_card_le_face_loss (hcell corner hc) _ hface))

end LorentzMirror.Affine.Raw
