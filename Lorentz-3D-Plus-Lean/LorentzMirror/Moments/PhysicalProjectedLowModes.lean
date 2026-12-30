import LorentzMirror.Moments.PhysicalProjectedDual
import LorentzMirror.Moments.PhysicalCoreCharges
import LorentzMirror.Moments.OldPhysicalGrounding
import LorentzMirror.Moments.ProjectedLowModes

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open LorentzMirror.Retention
open scoped Classical BigOperators

variable {d B : ℕ} [NeZero B] {V : CutVolume d} {ω : Environment d} {mark : Site d → Bool}
    {real : Finset (Site d)} (X : PhysicalCellMeans V ω mark B real)

/-- Quantitative control of the actual core squared mass by the
cut energy and the squared physical retained-cell means. -/
theorem coreMass_le_cellMean (O : V.Orientation ω X.core)
    {h : ℝ} (hh : 0 < h) (expand : X.Expands h) (u : V.Interior ω X.core → ℝ) :
    sqMass u ≤
      2 * (8 * (X.maxMarks : ℝ) * (X.maxMarks + 1) + 128 * (d : ℝ)^2 *
        X.maxMarks * (X.maxMarks + 1)^3 / h^2) * (V.directed ω X.core O).energy u +
      (2 * (B : ℝ)^d) * ∑ i, (X.mean u i)^2 := by
  classical
  obtain ⟨cell, _, hcount, hcharge⟩ := X.coreCellCharges O hh expand
  let f (x : V.Interior ω X.core) := u x - X.mean u (cell x)
  let E := (V.directed ω X.core O).energy u
  let C := 8 * (X.maxMarks : ℝ) * (X.maxMarks + 1) + 128 * (d : ℝ)^2 *
        X.maxMarks * (X.maxMarks + 1)^3 / h^2
  have hs : (∑ x, (f x)^2) ≤ C * E := by
    have hz := hcharge u f
    change (∑ x, f x * f x)^2 ≤ (∑ x, (f x)^2) * (C * E) at hz
    simp only [← sq] at hz
    rcases (Finset.sum_nonneg (s := Finset.univ) fun x _ => sq_nonneg (f x)).eq_or_lt with hzero | hpos
    · rw [← hzero]
      exact mul_nonneg (by dsimp [C]; positivity) ((V.directed ω X.core O).energy_nonneg _)
    · exact le_of_mul_le_mul_left (by simpa only [pow_two] using hz) hpos
  have hm : (∑ x, (X.mean u (cell x))^2) ≤ (B : ℝ)^d * ∑ i, (X.mean u i)^2 := by
    rw [← Finset.sum_fiberwise Finset.univ cell, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := hcount i
    calc
      _ = ∑ _x ∈ (Finset.univ.filter fun x => cell x = i), (X.mean u i)^2 := by
        exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
      _ = ((Finset.univ.filter fun x => cell x = i).card : ℝ) * (X.mean u i)^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (sq_nonneg _)
  calc
    sqMass u ≤ ∑ x, (2 * (f x)^2 + 2 * (X.mean u (cell x))^2) := by
      apply Finset.sum_le_sum
      intro x _
      dsimp [f]
      nlinarith only [sq_nonneg (u x - 2 * X.mean u (cell x))]
    _ = 2 * (∑ x, (f x)^2) + 2 * (∑ x, (X.mean u (cell x))^2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := by nlinarith only [hs, hm]

section Projected

variable {n b top : ℕ} (hb : 3 ≤ b) (base : Site (n+3) → Prop) (roots : Finset (Site (n+3)))
    (hgood : ∀ x ∈ roots, physicalTileGood b base top x)
    {V' : CutVolume (n+3)} {ω' : Environment (n+3)} {mark' : Site (n+3) → Bool}
    (Y : PhysicalCellMeans V' ω' mark' B (physicalTileFrontier b top base roots top))

/-- The exact physical projection viewed as a linear map on
post-cut interior potentials. -/
noncomputable def physicalProjectLinear :
    (V'.Interior ω' Y.core → ℝ) →ₗ[ℝ] (Site (n+3) → ℝ) :=
  LinearMap.pi fun x =>
    if hx : (tileParent b)^[top] x ∈ roots then
      let q := retainedProjection (b := b) (by omega : 0 < b)
        (hb.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < b) (show 1 ≤ n+3 by omega)))
        base roots hgood
      Y.meanLinear (q ⟨x,hx⟩).target
    else 0

/-- On an actual retained cell the projection is its own physical mean. -/
theorem physicalProjectLinear_retained (u : V'.Interior ω' Y.core → ℝ)
    (i : physicalTileFrontier b top base roots top) :
    Y.physicalProjectLinear hb base roots hgood u i.val = Y.mean u i := by
  have hi : (tileParent b)^[top] i.val ∈ roots := by
    apply frontier_ancestor (by omega : 0 < b) base roots 0 top
    simpa only [Nat.zero_add] using i.property
  rw [physicalProjectLinear, LinearMap.pi_apply, dite_eq_left hi]
  change Y.mean u _ = _
  congr 1
  exact Subtype.ext (RetainedProjection.eq_on_retained _ i.property)

/-- The actual retained-cell projected energy supplies the spectral
comparison for any proved grid block Poincaré estimate. Each heavy
link imposes at most two additional constraints. -/
theorem physicalProjectedLowCount
    (links : Finset (GridLink (n+3))) (hl : ∀ f ∈ links, (tileParent b)^[top] f.1 ∈ roots)
    (cells : Finset (Site (n+3))) (hcontains : physicalTileFrontier b top base roots top ⊆ cells)
    (volume : ∀ z ∈ V'.sites, ∃ x : Site (n+3), (tileParent b)^[top] x ∈ roots ∧
      z ∈ cellSites (scaledCellCorner Y.origin B x) B)
    (K : ℝ) (hK : 0 < K)
    (shared : ∀ (i j : ↥(physicalTileFrontier b top base roots top)) a,
      j.val = GridLink.head (i.val,(a,true)) → K ≤ (Y.sharedPorts i j a).card)
    (outer : ∀ (i : ↥(physicalTileFrontier b top base roots top)) (v : Port (n+3)),
      (tileParent b)^[top] (GridLink.head (i.val,v)) ∉ roots →
      K ≤ (V'.completeFacePorts ω' (Y.inside i) v.1).card)
    (O : V'.Orientation ω' Y.core) {h : ℝ} (hh : 0 < h) (expand : Y.Expands h)
    {Rects : Type*} [Fintype Rects] (rectangle : Rects → Finset (Site (n+3)))
    (L : ℝ) (hL : 0 ≤ L)
    (hpoincare : ∀ v : Site (n+3) → ℝ,
      (∀ x, (tileParent b)^[top] x ∉ roots → v x = 0) →
      (∀ rect, ∑ x ∈ rectangle rect, v x = 0) →
      (∑ x ∈ cells, (v x)^2) ≤ L * ∑ f : links, (v f.val.head - v f.val.1)^2)
    {R : ℝ} (hR : 0 ≤ R) {α : ℝ} :
    let q := retainedProjection (show 0 < b by omega)
      (show 3 ≤ b^(n+3) from hb.trans (by
        simpa using Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ n+3 by omega)))
      base roots hgood
    let level := fun f : links =>
      let left := (q ⟨f.val.1, hl _ f.property⟩).level
      if hy : (tileParent b)^[top] f.val.head ∈ roots then max left (q ⟨f.val.head, hy⟩).level
      else left
    let W := fun f : links => (b : ℝ)^((2 * (n+3) + 1) * level f)
    let Q : ℝ := 8 * (Y.maxMarks : ℝ) + 128 * ((n+3 : ℕ) : ℝ)^2 *
      Y.maxMarks * (Y.maxMarks + 1 : ℝ)^2 / h^2
    let cmp := 16 * (n+3 : ℝ) * ((10 * Q + 20) / K)
    let err := 2 * (8 * (Y.maxMarks : ℝ) * (Y.maxMarks + 1) + 128 * ((n+3 : ℕ) : ℝ)^2 *
      Y.maxMarks * (Y.maxMarks + 1)^3 / h^2)
    (err + (2 * (B : ℝ)^(n+3)) * L * cmp * R) * α < 1 →
    lowCount (V'.directed ω' Y.core O).groundedEigenvalues α ≤
      2 * (Finset.univ.filter fun f : links => R < W f).card + Fintype.card Rects := by
  intro q level W Q cmp err hsmall
  let P := Y.physicalProjectLinear hb base roots hgood
  have hcmp : 0 ≤ cmp := by dsimp [cmp,Q]; positivity
  have herr : 0 ≤ err := by dsimp [err]; positivity
  have hP (u : V'.Interior ω' Y.core → ℝ) (x : Site (n+3)) :
      P u x = if hx : (tileParent b)^[top] x ∈ roots then Y.mean u (q ⟨x,hx⟩).target else 0 := by
    change Y.physicalProjectLinear hb base roots hgood u x = _
    rw [physicalProjectLinear, LinearMap.pi_apply]
    split <;> rfl
  have hdual (u : V'.Interior ω' Y.core → ℝ) (flow : links → ℝ) :
      (∑ e : links, flow e * (P u e.val.head - P u e.val.1))^2 ≤
        (cmp * (V'.directed ω' Y.core O).energy u) * ∑ e, W e * (flow e)^2 := by
    simp only [hP]
    exact Y.physicalProjected_dual b n top hb base roots hgood links hl volume K hK
      shared outer O u hh expand flow
  apply (V'.directed ω' Y.core O).groundedLowCount_projected_on_range links W hR P cells rectangle
    cmp err (2 * (B : ℝ)^(n+3)) L hcmp herr (by positivity) hL
      hdual (fun u => hpoincare (P u) (fun x hx => by rw [hP,dite_eq_right hx])) ?_ hsmall
  intro u
  refine (Y.coreMass_le_cellMean O hh expand u).trans (add_le_add le_rfl ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    (∑ i, (Y.mean u i)^2) = ∑ i : physicalTileFrontier b top base roots top, (P u i.val)^2 := by
      exact Finset.sum_congr rfl fun i _ => by rw [Y.physicalProjectLinear_retained hb base roots hgood]
    _ = ∑ i ∈ physicalTileFrontier b top base roots top, (P u i)^2 := by
      exact Finset.sum_coe_sort (physicalTileFrontier b top base roots top) (fun i => (P u i)^2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hcontains (fun _ _ _ => sq_nonneg _)

end Projected

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans
