import LorentzMirror.Moments.OldProjectionRoute
import LorentzMirror.Moments.PhysicalProjectionSubgraph

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open LorentzMirror.Retention LorentzMirror.Retention.CurrentLevel
open scoped BigOperators Classical

/-- The old projection transfer in the actual post-cut jump energy.
Each route starts at its retained post-cut cell, and uses only the
post-cut descendants of the first old retained ancestor. -/
theorem physicalOldProjection_dual (b n top : ℕ) (hb : 3 ≤ b)
    {old new : Site (n+3) → Prop} (hbase : ∀ x, old x → new x) (roots : Finset (Site (n+3)))
    (hgood : ∀ x ∈ roots, physicalTileGood b old top x)
    {B : ℕ} [NeZero B] {V : CutVolume (n+3)} {ω : Environment (n+3)} {mark : Site (n+3) → Bool}
    (X : PhysicalCellMeans V ω mark B (physicalTileFrontier b top new roots top))
    (volume : ∀ z ∈ V.sites, ∃ x : Site (n+3), (tileParent b)^[top] x ∈ roots ∧
      z ∈ cellSites (scaledCellCorner X.origin B x) B)
    (K : ℝ) (hK : 0 < K)
    (shared : ∀ (i j : ↥(physicalTileFrontier b top new roots top)) a,
      j.val = GridLink.head (i.val,(a,true)) → K ≤ (X.sharedPorts i j a).card)
    (outer : ∀ (i : ↥(physicalTileFrontier b top new roots top)) (v : Port (n+3)),
      (tileParent b)^[top] (GridLink.head (i.val,v)) ∉ roots →
      K ≤ (V.completeFacePorts ω (X.inside i) v.1).card)
    (O : V.Orientation ω X.core) (u : V.Interior ω X.core → ℝ) {h : ℝ} (hh : 0 < h)
    (expand : X.Expands h) :
    let s := physicalTileFrontier b top new roots top
    let x : s → FullBottom b top roots := fun i => ⟨i.val, by
      have hx := frontier_ancestor (by omega : 0 < b) new roots 0 top
        (by simpa only [Nat.zero_add] using i.property)
      exact hx⟩
    let q := fun i => retainedProjection (show 0 < b by omega)
      (show 3 ≤ b^(n+3) from hb.trans (by
        simpa using Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ n+3 by omega)))
      old roots hgood (x i)
    let y : s → s := fun i => ⟨(q i).target.val,
      physicalTileFrontier_mono_base (by omega : 0 < b) hbase roots top (q i).target.property⟩
    let Q : ℝ := 8 * (X.maxMarks : ℝ) + 128 * ((n+3 : ℕ) : ℝ)^2 *
      X.maxMarks * (X.maxMarks + 1 : ℝ)^2 / h^2
    ∀ flow : s → ℝ,
      (∑ i, flow i * (X.mean u i - X.mean u (y i)))^2 ≤
        (2 * (((10 * Q + 20) / K) * (V.directed ω X.core O).energy u)) *
          ∑ i, (b : ℝ)^((2*(n+3)+1)*(q i).level) * (flow i)^2 := by
  intro s x q y Q flow
  have hr := oldToNew_projection_dual b n top hb hbase roots hgood (X.mean u) flow
  have hs := retainedGrid_energy_le_grounded b top roots s (X.mean u)
  have he := X.physicalProjection_comparison_energy b top roots volume K hK shared outer O u hh expand
  let W := ∑ i, (b : ℝ)^((2*(n+3)+1)*(q i).level) * (flow i)^2
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => by positivity
  exact hr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs.trans he) (by norm_num)) hW)

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans
