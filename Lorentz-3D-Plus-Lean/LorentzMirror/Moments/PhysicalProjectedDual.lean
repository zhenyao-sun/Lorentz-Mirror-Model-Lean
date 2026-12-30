import LorentzMirror.Moments.PhysicalProjectionEnergy

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open LorentzMirror.Retention LorentzMirror.Retention.CurrentLevel
open scoped BigOperators Classical

/-- Projected cell-mean gradients tested against a grid flow are
controlled by the actual cut network. The minimum number of
complete ports enters the comparison through its reciprocal. -/
theorem physicalProjected_dual (b n top : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (roots : Finset (Site (n+3)))
    (hgood : ∀ x ∈ roots, physicalTileGood b base top x)
    (links : Finset (GridLink (n+3))) (hl : ∀ f ∈ links, (tileParent b)^[top] f.1 ∈ roots)
    {B : ℕ} [NeZero B] {V : CutVolume (n+3)} {ω : Environment (n+3)} {mark : Site (n+3) → Bool}
    (X : PhysicalCellMeans V ω mark B (physicalTileFrontier b top base roots top))
    (volume : ∀ z ∈ V.sites, ∃ x : Site (n+3), (tileParent b)^[top] x ∈ roots ∧
      z ∈ cellSites (scaledCellCorner X.origin B x) B)
    (K : ℝ) (hK : 0 < K)
    (shared : ∀ (i j : ↥(physicalTileFrontier b top base roots top)) a,
      j.val = GridLink.head (i.val,(a,true)) → K ≤ (X.sharedPorts i j a).card)
    (outer : ∀ (i : ↥(physicalTileFrontier b top base roots top)) (v : Port (n+3)),
      (tileParent b)^[top] (GridLink.head (i.val,v)) ∉ roots →
      K ≤ (V.completeFacePorts ω (X.inside i) v.1).card)
    (O : V.Orientation ω X.core) (u : V.Interior ω X.core → ℝ) {h : ℝ} (hh : 0 < h)
    (expand : X.Expands h) (flow : links → ℝ) :
    let q := retainedProjection (show 0 < b by omega)
      (show 3 ≤ b^(n+3) from hb.trans (by
        simpa using Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ n+3 by omega)))
      base roots hgood
    let level := fun f : links =>
      let left := (q ⟨f.val.1, hl _ f.property⟩).level
      if hy : (tileParent b)^[top] f.val.head ∈ roots then
        max left (q ⟨f.val.head, hy⟩).level
      else left
    let D := fun x : Site (n+3) =>
      if hx : (tileParent b)^[top] x ∈ roots then X.mean u (q ⟨x, hx⟩).target else 0
    let Q : ℝ := 8 * (X.maxMarks : ℝ) + 128 * ((n+3 : ℕ) : ℝ)^2 *
      X.maxMarks * (X.maxMarks + 1 : ℝ)^2 / h^2
    (∑ f : links, flow f * (D f.val.head - D f.val.1))^2 ≤
      (16 * (n+3 : ℝ) * ((10 * Q + 20) / K) * (V.directed ω X.core O).energy u) *
        ∑ f : links, (b : ℝ)^((2 * (n+3) + 1) * level f) * (flow f)^2 := by
  classical
  intro q level D Q
  have hroute := retainedProjection_grounded_dual b n top hb base roots hgood links hl (X.mean u) flow
  have ha := X.physicalProjection_comparison_energy b top roots volume K hK shared outer O u hh expand
  let M := tileCurrentLevel (projectionGroundSites b top roots (physicalTileFrontier b top base roots top))
  let v := projectionZeroExtend (X.mean u)
  let E := (V.directed ω X.core O).energy u
  let W := ∑ f : links, (b : ℝ)^((2 * (n+3) + 1) * level f) * (flow f)^2
  have hW : 0 ≤ W := Finset.sum_nonneg (fun _ _ => by positivity)
  change _ ≤ (16 * (n+3 : ℝ) * ∑ e : M.Edge, (v (M.tail e).val - v (M.head e).val)^2) * W at hroute
  change (∑ e : M.Edge, (v (M.tail e).val - v (M.head e).val)^2) ≤ ((10 * Q + 20) / K) * E at ha
  refine hroute.trans ?_
  have hf : 0 ≤ 16 * (n+3 : ℝ) := by positivity
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hf) hW

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans
