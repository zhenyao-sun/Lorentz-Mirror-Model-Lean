import LorentzMirror.Moments.PhysicalProjectionEnergy

namespace LorentzMirror.Moments

open LorentzMirror.Retention LorentzMirror.Retention.CurrentLevel
open scoped BigOperators Classical

/-- A current with the assigned divergence on retained real cells
tests their means against the actual comparison energy. Exterior
divergence does not enter because the potential is zero there. -/
theorem projected_current_test {d : ℕ} (b top : ℕ) (roots real : Finset (Site d))
    (U mass : real → ℝ) :
    let s := projectionGroundSites b top roots real
    let M := tileCurrentLevel s
    let v := projectionZeroExtend U
    ∀ J : M.Edge → ℝ,
      (∀ (x : M.Vertex) (hx : x.val ∈ real), M.divergence J x = mass ⟨x.val,hx⟩) →
    (∑ x, mass x * U x)^2 ≤ M.energy J *
      ∑ e, (v (M.tail e).val - v (M.head e).val)^2 := by
  classical
  intro s M v J hJ
  let emb (x : real) : M.Vertex := ⟨x.val, mem_projectionGroundSites_of_real b top roots real x.property⟩
  have hEmb : Function.Injective emb := fun _ _ he => Subtype.ext (congrArg (fun z : M.Vertex => z.val) he)
  have hx (x : M.Vertex) : M.divergence J x * v x.val =
      ∑ i : real, if emb i = x then mass i * U i else 0 := by
    by_cases hm : x.val ∈ real
    · let i : real := ⟨x.val,hm⟩
      have hi : emb i = x := Subtype.ext rfl
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left hi, hJ x hm]
        simp only [v, projectionZeroExtend, dite_eq_left hm, i]
      · intro j _ hj
        rw [ite_eq_right (fun h => hj (hEmb (h.trans hi.symm)))]
      · simp
    · have hn (i : real) : emb i ≠ x := fun he => hm ((congrArg Subtype.val he) ▸ i.property)
      simp [v, projectionZeroExtend, hm, hn]
  have hs : (∑ x, M.divergence J x * v x.val) = ∑ x, mass x * U x := by
    simp_rw [hx]
    rw [Finset.sum_comm]
    simp
  have ht := sum_currentDivergence_mul M.tail M.head J (fun x => v x.val)
  change (∑ x, M.divergence J x * v x.val) =
    ∑ e, J e * (v (M.tail e).val - v (M.head e).val) at ht
  rw [hs] at ht
  rw [ht]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ J
    (fun e => v (M.tail e).val - v (M.head e).val)

namespace CutVolume.PhysicalCellMeans

variable {d B : ℕ} [NeZero B] {V : CutVolume d} {ω : Environment d} {mark : Site d → Bool}
    {real : Finset (Site d)} (X : PhysicalCellMeans V ω mark B real)

/-- Transfer any physical retained-cell ground current to a test of
actual cell means. The current may carry a single source or the
refined uniform mass of an ancestor. -/
theorem physicalGroundCurrent_mean_bound (b top : ℕ) (roots : Finset (Site d))
    (volume : ∀ z ∈ V.sites, ∃ x : Site d, (tileParent b)^[top] x ∈ roots ∧
      z ∈ cellSites (scaledCellCorner X.origin B x) B)
    (K : ℝ) (hK : 0 < K)
    (shared : ∀ (i j : real) a, j.val = GridLink.head (i.val,(a,true)) →
      K ≤ (X.sharedPorts i j a).card)
    (outer : ∀ (i : real) (v : Port d), (tileParent b)^[top] (GridLink.head (i.val,v)) ∉ roots →
      K ≤ (V.completeFacePorts ω (X.inside i) v.1).card)
    (O : V.Orientation ω X.core) (u : V.Interior ω X.core → ℝ) {h : ℝ} (hh : 0 < h)
    (expand : X.Expands h) (mass : real → ℝ) :
    let M := tileCurrentLevel (projectionGroundSites b top roots real)
    let Q : ℝ := 8 * (X.maxMarks : ℝ) + 128 * (d : ℝ)^2 *
      X.maxMarks * (X.maxMarks + 1 : ℝ)^2 / h^2
    ∀ J : M.Edge → ℝ,
      (∀ (x : M.Vertex) (hx : x.val ∈ real), M.divergence J x = mass ⟨x.val,hx⟩) →
      (∑ x, mass x * X.mean u x)^2 ≤ M.energy J *
        (((10 * Q + 20) / K) * (V.directed ω X.core O).energy u) := by
  intro M Q J hJ
  have henergy := X.physicalProjection_comparison_energy b top roots volume K hK shared outer O u hh expand
  exact (projected_current_test b top roots real (X.mean u) mass J hJ).trans
    (mul_le_mul_of_nonneg_left henergy (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end CutVolume.PhysicalCellMeans
end LorentzMirror.Moments
