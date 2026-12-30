import LorentzMirror.Escape.Retention.PhysicalWitnessMass

namespace LorentzMirror.Retention

open CurrentLevel
open scoped Classical BigOperators

/-- Actual one-generation route from the good child to its good
parent. Both terms of its divergence are written as ambient fine
masses so adjacent levels cancel after embedding. -/
theorem physicalRetainedAncestor_current (b n h : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (parent child : Site (n+3))
    (hchild : child ∈ goodChildren b parent (physicalTileGood b base h))
    (hhole : ((physicalChildren b parent).filter fun x => ¬physicalTileGood b base h x).card ≤ 1) :
    let roots := goodChildren b parent (physicalTileGood b base h)
    let L := positiveTileLevel (physicalTileFrontier b h base roots h)
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    ∃ J : L.Edge → ℝ,
      (∀ x : L.Vertex, L.divergence J x =
        physicalTileMass b h base child h x.val -
          physicalTileMass b (h+1) base parent (h+1) x.val) ∧
      L.energy J ≤ η^h*((b^(n+3) : ℕ) : ℝ) := by
  intro roots L η
  obtain ⟨J,hJ,hE⟩ := physicalGoodChildren_current_down b n h hb base parent child hchild hhole h
  refine ⟨J,?_,hE⟩
  intro x
  have hstart (y : ↥roots) :
      (if y.val = child then 1 else 0) - 1/(roots.card : ℝ) =
        (if y.val = child then 1 else 0) -
          physicalDescendantWeight b (h+1) base (fun z => if z = parent then 1 else 0) 1 y.val := by
    rw [physicalDescendantWeight_point_first (by omega)]
    simp only [roots] at y
    rw [ite_eq_left y.property]
  have hshift := physicalDescendantWeight_from_child_level b h base
    (fun z => if z = parent then 1 else 0) h le_rfl x.val
  have hambient := descendantWeights_eq_physicalDescendantWeight (by omega : 0 < b) base roots
    (fun y => (if y = child then 1 else 0) -
      physicalDescendantWeight b (h+1) base (fun z => if z = parent then 1 else 0) 1 y) h x
  unfold physicalTileMass
  rw [hshift,← physicalDescendantWeight_sub,← hambient]
  have hx := congrFun hJ x
  refine hx.trans ?_
  congr 1
  funext y
  exact hstart y

end LorentzMirror.Retention
