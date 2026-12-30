import LorentzMirror.Affine.RetainedFaceSize
import LorentzMirror.Moments.FullBoxPhysicalCells

open scoped Classical BigOperators

namespace LorentzMirror.Affine.Raw

open Moments Retention
open _root_.LorentzMirror.Moments.CutVolume.RouteSection

variable {d B b top : ℕ} [NeZero B]

private theorem site_mem_tileLower_index (anchor x : Site d) :
    x ∈ CutVolume.cellSites (tileLower anchor B (latticeCellIndex anchor B x)) B := by
  have hb : (0 : ℤ) < B := by exact_mod_cast NeZero.pos B
  let r (i : Fin d) := (x i - anchor i) % (B : ℤ)
  have hr (i : Fin d) : 0 ≤ r i := Int.emod_nonneg _ hb.ne'
  let t (i : Fin d) : Fin B := ⟨(r i).toNat, by
    have hh := Int.emod_lt_of_pos (x i - anchor i) hb
    have he := Int.toNat_of_nonneg (hr i)
    exact_mod_cast (show ((r i).toNat : ℤ) < B by rw [he]; exact hh)⟩
  refine Finset.mem_image.mpr ⟨t,Finset.mem_univ _,?_⟩
  funext i
  simp only [tileLower,latticeCellIndex,t]
  rw [Int.toNat_of_nonneg (hr i)]
  have he := Int.emod_add_mul_ediv (x i - anchor i) B
  dsimp [r]
  linarith

private theorem fullBox_bottom_for_site (anchor : Site d)
    {x : Site d} (hx : x ∈ CutVolume.cellSites anchor (B*b^top)) :
    (tileParent b)^[top] (latticeCellIndex anchor B x) ∈ ({0} : Finset (Site d)) := by
  rw [latticeCellIndex_iterate_parent, latticeCellIndex_fullBox_top anchor B b top hx]
  exact Finset.mem_singleton_self _

/-- Use precisely the genuine bottom cells in the bounded index
envelope. Interior face windows are covered with a count polynomial
in the depth, independent of the physical box size. -/
theorem fullBox_faceInspection_cell_cover {R : Type*} [Fintype R] (root : R → Site d)
    (anchor center : Site d) (K cutoff : ℕ) (hcutoff : cutoff ≤ B)
    (hroot : ∀ r, root r ∈ CutVolume.cellSites (tileLower anchor B center) B)
    (hint : faceInspectionRegion root ((K+1)*cutoff+1) ⊆ CutVolume.cellSites anchor (B*b^top)) :
    ∃ cells : Finset (FullBottom b top ({0} : Finset (Site d))),
      cells.card ≤ (2*(K+3)+1)^d ∧
      ∀ x ∈ faceInspectionRegion root ((K+1)*cutoff+1),
        ∃ c ∈ cells.image (fun j => tileLower anchor B j.val), x ∈ CutVolume.cellSites c B := by
  let S := (inspectionBox center (K+3)).filter fun c => (tileParent b)^[top] c ∈ ({0} : Finset (Site d))
  let e : S ↪ FullBottom b top ({0} : Finset (Site d)) :=
    ⟨fun x => ⟨x.val,(Finset.mem_filter.mp x.property).2⟩,
      fun _ _ h => Subtype.ext (congrArg (fun x : FullBottom b top ({0} : Finset (Site d)) => x.val) h)⟩
  refine ⟨S.attach.map e, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_attach]
    exact (Finset.card_filter_le _ _).trans (inspectionBox_card center (K+3))
  · intro x hx
    let j := latticeCellIndex anchor B x
    have hm : x ∈ CutVolume.cellSites (tileLower anchor B j) B := site_mem_tileLower_index anchor x
    have hj : j ∈ inspectionBox center (K+3) := by
      exact faceInspection_cells (NeZero.pos B) root anchor center K cutoff hcutoff
        (fun r => by simpa only [scaledCellCorner_eq_tileLower] using hroot r) hx
        (by simpa only [scaledCellCorner_eq_tileLower] using hm)
    have hS : j ∈ S := Finset.mem_filter.mpr ⟨hj,fullBox_bottom_for_site anchor (hint hx)⟩
    exact ⟨tileLower anchor B j,Finset.mem_image.mpr
      ⟨e ⟨j,hS⟩,Finset.mem_map.mpr ⟨⟨j,hS⟩,Finset.mem_attach _ _,rfl⟩,rfl⟩,hm⟩

end LorentzMirror.Affine.Raw
