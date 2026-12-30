import LorentzMirror.Moments.ProjectionFaceSplit
import LorentzMirror.Moments.PhysicalFacePorts

namespace LorentzMirror.Moments

open LorentzMirror.Retention LorentzMirror.Retention.CurrentLevel SimpleGraph SimpleGraphCurrent
open scoped Classical BigOperators

variable {d : ℕ}

/-- The physical corner of a grid cell with lattice index `x`. -/
def scaledCellCorner (origin : Site d) (B : ℕ) (x : Site d) : Site d :=
  fun i => origin i + (B : ℤ) * x i

theorem scaledCellCorner_injective (origin : Site d) {B : ℕ} (hB : 0 < B) :
    Function.Injective (scaledCellCorner origin B) := by
  intro x y h
  funext i
  have hb : (B : ℤ) ≠ 0 := by exact_mod_cast hB.ne'
  exact mul_left_cancel₀ hb (add_left_cancel (congrFun h i))

theorem scaledCellCorner_positive_neighbor (origin : Site d) (B : ℕ)
    (x : Site d) (i : Fin d) :
    scaledCellCorner origin B (x + Port.displacement (i, true)) =
      CutVolume.faceNeighbor (scaledCellCorner origin B x) i B := by
  funext j
  by_cases hj : j = i <;> simp [scaledCellCorner, CutVolume.faceNeighbor,
    Port.displacement, Pi.add_apply, hj, mul_add, add_assoc]

theorem scaledCellCorner_disjoint (origin : Site d) {B : ℕ} (hB : 0 < B)
    {x y : Site d} (hne : x ≠ y) :
    Disjoint (CutVolume.cellSites (scaledCellCorner origin B x) B)
      (CutVolume.cellSites (scaledCellCorner origin B y) B) := by
  classical
  apply Finset.disjoint_left.mpr
  intro z hx hy
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hx
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hy
  apply hne
  funext i
  have h := congrFun (hu.trans hv.symm) i
  change origin i + (B : ℤ) * x i + (u i : ℤ) =
    origin i + (B : ℤ) * y i + (v i : ℤ) at h
  have hb : 0 < (B : ℤ) := by exact_mod_cast hB
  have hu' : 0 ≤ (u i : ℤ) := by exact_mod_cast (Nat.zero_le (u i).val)
  have hv' : 0 ≤ (v i : ℤ) := by exact_mod_cast (Nat.zero_le (v i).val)
  have huB : (u i : ℤ) < B := by exact_mod_cast (u i).isLt
  have hvB : (v i : ℤ) < B := by exact_mod_cast (v i).isLt
  apply le_antisymm
  · by_contra! hlt
    have hm := mul_le_mul_of_nonneg_left (show y i + 1 ≤ x i by omega) hb.le
    rw [mul_add, mul_one] at hm
    linarith
  · by_contra! hlt
    have hm := mul_le_mul_of_nonneg_left (show x i + 1 ≤ y i by omega) hb.le
    rw [mul_add, mul_one] at hm
    linarith

/-- A positive coordinate face identifies both endpoints of any grid edge. -/
theorem gridEdge_exists_positive {s : Finset (Site d)} (e : (tileCurrentLevel s).Edge) :
    ∃ (x : Site d) (i : Fin d),
      ((tileCurrentLevel s).tail e).val = x ∧
        ((tileCurrentLevel s).head e).val = GridLink.head (x, (i, true)) ∨
      ((tileCurrentLevel s).head e).val = x ∧
        ((tileCurrentLevel s).tail e).val = GridLink.head (x, (i, true)) := by
  let G := finiteTileGrid s
  have ha : (tileGrid d).Adj (edgeTail G e).val (edgeHead G e).val := by
    have he := e.property
    rw [← edge_mk_tail_head G e] at he
    exact he
  obtain ⟨⟨i, side⟩, hi⟩ := (tileGrid_adj_iff_port _ _).mp ha
  cases side with
  | true => exact ⟨_, i, Or.inl ⟨rfl, hi⟩⟩
  | false =>
    refine ⟨_, i, Or.inr ⟨rfl, ?_⟩⟩
    change (edgeTail G e).val = (edgeHead G e).val + Port.displacement (i, true)
    rw [hi, show Port.displacement (i, false) = -Port.displacement (i, true) from
      Port.displacement_opposite (i, true), neg_add_cancel_right]

noncomputable def gridEdgePositive {s : Finset (Site d)} (e : (tileCurrentLevel s).Edge) :
    Site d × Fin d :=
  ⟨(gridEdge_exists_positive e).choose, (gridEdge_exists_positive e).choose_spec.choose⟩

theorem gridEdgePositive_injective (s : Finset (Site d)) :
    Function.Injective (gridEdgePositive (s := s)) := by
  intro e f h
  let G := finiteTileGrid s
  let a := (gridEdgePositive e).1
  let z := GridLink.head (a, ((gridEdgePositive e).2, true))
  have ends (g : (tileCurrentLevel s).Edge) (hg : gridEdgePositive g = gridEdgePositive e) :
      ((edgeTail G g).val = a ∧ (edgeHead G g).val = z) ∨
        ((edgeHead G g).val = a ∧ (edgeTail G g).val = z) := by
    have hg' := (gridEdge_exists_positive g).choose_spec.choose_spec
    change ((edgeTail G g).val = (gridEdgePositive g).1 ∧
      (edgeHead G g).val = GridLink.head ((gridEdgePositive g).1, ((gridEdgePositive g).2, true))) ∨
      ((edgeHead G g).val = (gridEdgePositive g).1 ∧
      (edgeTail G g).val = GridLink.head ((gridEdgePositive g).1, ((gridEdgePositive g).2, true))) at hg'
    rw [hg] at hg'
    exact hg'
  apply Subtype.ext
  rw [← edge_mk_tail_head G e, ← edge_mk_tail_head G f]
  rcases ends e rfl with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
    rcases ends f h.symm with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩
  · exact Sym2.mk_eq_mk_iff.mpr (Or.inl (Prod.ext (Subtype.ext (h₁.trans h₃.symm)) (Subtype.ext (h₂.trans h₄.symm))))
  · exact Sym2.mk_eq_mk_iff.mpr (Or.inr (Prod.ext (Subtype.ext (h₁.trans h₃.symm)) (Subtype.ext (h₂.trans h₄.symm))))
  · exact Sym2.mk_eq_mk_iff.mpr (Or.inr (Prod.ext (Subtype.ext (h₂.trans h₄.symm)) (Subtype.ext (h₁.trans h₃.symm))))
  · exact Sym2.mk_eq_mk_iff.mpr (Or.inl (Prod.ext (Subtype.ext (h₂.trans h₄.symm)) (Subtype.ext (h₁.trans h₃.symm))))

theorem gridEdgePositive_ends {s : Finset (Site d)} (e : (tileCurrentLevel s).Edge) :
    let x := (gridEdgePositive e).1
    let y := GridLink.head (x, ((gridEdgePositive e).2, true))
    ((tileCurrentLevel s).tail e).val = x ∧ ((tileCurrentLevel s).head e).val = y ∨
      ((tileCurrentLevel s).head e).val = x ∧ ((tileCurrentLevel s).tail e).val = y :=
  (gridEdge_exists_positive e).choose_spec.choose_spec

theorem projectionGround_exterior_root {b top : ℕ} {roots real : Finset (Site d)} {x : Site d}
    (hx : x ∈ projectionGroundSites b top roots real) (hr : x ∉ real) :
    (tileParent b)^[top] x ∉ roots :=
  (Finset.mem_filter.mp ((Finset.mem_union.mp hx).resolve_left hr)).2

namespace CutVolume

/-- The dart beyond a signed cell face lies in the cell indexed by
the adjacent grid point, on either sign of the physical direction. -/
theorem scaledFace_step_in_neighbor (origin : Site d) {B : ℕ} [NeZero B]
    (x : Site d) (L : CellLine d B) (k : Fin B) (side : Bool)
    (hk : if side then k.val + 1 = B else k.val = 0) :
    L.site (scaledCellCorner origin B x) k + Port.displacement (L.axis, side) ∈
      cellSites (scaledCellCorner origin B (GridLink.head (x,(L.axis,side)))) B := by
  cases side with
  | true =>
    change k.val + 1 = B at hk
    have hz := L.across_sites_adjacent (scaledCellCorner origin B x) k (0 : Fin B) hk rfl
    rw [hz]
    change L.site (faceNeighbor (scaledCellCorner origin B x) L.axis B) 0 ∈ _
    rw [← scaledCellCorner_positive_neighbor]
    exact L.site_mem_cell _ 0
  | false =>
    change k.val = 0 at hk
    let y := GridLink.head (x,(L.axis,false))
    have hy : y + Port.displacement (L.axis,true) = x := by
      change x + Port.displacement (L.axis,false) + Port.displacement (L.axis,true) = x
      rw [show Port.displacement (L.axis,false) = -Port.displacement (L.axis,true) from
        Port.displacement_opposite (L.axis,true), neg_add_cancel_right]
    let last : Fin B := ⟨B-1, by have := NeZero.pos B; omega⟩
    have hlast : last.val + 1 = B := by dsimp [last]; have := NeZero.pos B; omega
    have hz := L.across_sites_adjacent (scaledCellCorner origin B y) last k hlast hk
    change _ = L.site (faceNeighbor (scaledCellCorner origin B y) L.axis B) k at hz
    rw [← scaledCellCorner_positive_neighbor, hy] at hz
    rw [← hz, show Port.displacement (L.axis,false) = -Port.displacement (L.axis,true) from
      Port.displacement_opposite (L.axis,true), add_neg_cancel_right]
    exact L.site_mem_cell _ last

/-- If the finite volume occupies only cells inside the prescribed
roots, the outward port across a link to the exterior terminates
in the actual cut graph. -/
theorem scaledExteriorFace_terminates (V : CutVolume d) (origin : Site d)
    {B : ℕ} [NeZero B] (b top : ℕ) (roots : Finset (Site d))
    (volume : ∀ z ∈ V.sites, ∃ x : Site d, (tileParent b)^[top] x ∈ roots ∧
      z ∈ cellSites (scaledCellCorner origin B x) B)
    (x : Site d) (L : CellLine d B) (k : Fin B) (side : Bool)
    (hx : cellSites (scaledCellCorner origin B x) B ⊆ V.sites)
    (hk : if side then k.val + 1 = B else k.val = 0)
    (hext : (tileParent b)^[top] (GridLink.head (x,(L.axis,side))) ∉ roots) :
    V.IsTerminated (V.lineDart hx L k side) := by
  left
  intro hin
  let z := L.site (scaledCellCorner origin B x) k + Port.displacement (L.axis,side)
  change z ∈ V.sites at hin
  obtain ⟨y, hy, hz⟩ := volume z hin
  have hne : y ≠ GridLink.head (x,(L.axis,side)) := fun he => hext (he ▸ hy)
  exact Finset.disjoint_left.mp (scaledCellCorner_disjoint origin (NeZero.pos B) hne)
    hz (scaledFace_step_in_neighbor origin x L k side hk)

end CutVolume

end LorentzMirror.Moments
