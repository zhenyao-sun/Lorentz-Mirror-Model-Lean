import LorentzMirror.Affine.BoxRoutedFaceAction
import LorentzMirror.Affine.PhysicalProjectedTrace

open scoped Classical BigOperators

namespace LorentzMirror.Affine.Raw

open Moments Retention DirectedNetwork
open _root_.LorentzMirror.Moments.CutVolume
open _root_.LorentzMirror.Affine.CutVolume

noncomputable section

private theorem gridCell_eq_of_cellSites {d B : ℕ} [NeZero B] (origin cell x : Site d)
    (hx : x ∈ cellSites (scaledCellCorner origin B cell) B) : gridCell origin (B : ℤ) x = cell := by
  have hB : (0 : ℤ) < B := by exact_mod_cast NeZero.pos B
  funext i
  have ⟨hlo,hup⟩ := (mem_cellSites_iff_coordinates.mp hx) i
  change origin i + (B : ℤ)*cell i ≤ x i at hlo
  change x i < origin i + (B : ℤ)*cell i + B at hup
  apply le_antisymm
  · have h : (x i-origin i) / (B : ℤ) < cell i+1 :=
      (Int.ediv_lt_iff_lt_mul hB).mpr (by nlinarith only [hup])
    change (x i-origin i) / (B : ℤ) ≤ cell i
    omega
  · exact (Int.le_ediv_iff_mul_le hB).mpr (by nlinarith only [hlo])

/-- The reference cell projection on an unsigned report agrees with
the actual row test at every outcome vertex. The unsigned equivalence
retains its exact site. -/
theorem markedCellProjection_boxTest {d B b top : ℕ} [NeZero B]
    (hb : 0 < b) (hs : 3 ≤ b^d) (base : Site d → Prop) (roots : Finset (Site d))
    (hgood : ∀ t ∈ roots, physicalTileGood b base top t)
    {V : Moments.CutVolume d} {ω η : Environment d} {mark : Site d → Bool}
    (X : V.PhysicalCellMeans ω mark B (physicalTileFrontier b top base roots top))
    (H : SameUnsignedExposure V ω η X.core)
    (cell : V.Interior ω X.core → physicalTileFrontier b top base roots top)
    (hmem : ∀ x, x.val.val ∈ cellSites (X.corner (cell x)) B)
    (t : V.Interior η X.core → ℝ) (x : V.Interior η X.core) :
    let q := retainedProjection hb hs base roots hgood
    let D := fun y : Site d =>
      if hy : (tileParent b)^[top] y ∈ roots then X.mean (t ∘ H.interiorEquiv) (q ⟨y,hy⟩).target else 0
    markedCellProjection X cell (t ∘ H.interiorEquiv) (H.interiorEquiv.symm x) =
      D (gridCell X.origin (B : ℤ) x.val.val) := by
  intro q D
  let y := H.interiorEquiv.symm x
  have hl : y.val.val = x.val.val := rfl
  have hg := gridCell_eq_of_cellSites X.origin (cell y).val y.val.val (hmem y)
  rw [hl] at hg
  have ha : (tileParent b)^[top] (cell y).val ∈ roots := by
    apply frontier_ancestor hb base roots 0 top
    simpa only [Nat.zero_add] using (cell y).property
  have hq : (q ⟨(cell y).val,ha⟩).target = cell y :=
    Subtype.ext ((q ⟨(cell y).val,ha⟩).eq_on_retained (cell y).property)
  rw [hg]
  change X.mean (t ∘ H.interiorEquiv) (cell y) = D (cell y).val
  rw [show D (cell y).val = _ from dite_eq_left ha,hq]

end
end LorentzMirror.Affine.Raw
