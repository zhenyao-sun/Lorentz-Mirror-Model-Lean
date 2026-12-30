import LorentzMirror.Moments.PhysicalGroundedDual

namespace LorentzMirror.Moments

open LorentzMirror.Retention LorentzMirror.Retention.CurrentLevel SimpleGraph
open scoped BigOperators Classical

/-- A ground current can use a whole exterior copy. Edges of that
copy with two zero endpoints do not charge the physical potential.
Every edge with a real endpoint is charged once to the common
comparison graph of real cells and exterior neighbors. -/
theorem augmentedGrid_energy_le_comparison {d : ℕ} (b top : ℕ)
    (roots real points : Finset (Site d))
    (outside : ∀ x ∈ points, x ∉ real → (tileParent b)^[top] x ∉ roots)
    (U : real → ℝ) :
    let G := tileCurrentLevel points
    let M := tileCurrentLevel (projectionGroundSites b top roots real)
    let v := projectionZeroExtend U
    (∑ e : G.Edge, (v (G.tail e).val - v (G.head e).val)^2) ≤
      ∑ e : M.Edge, (v (M.tail e).val - v (M.head e).val)^2 := by
  classical
  intro G M v
  let s := projectionGroundSites b top roots real
  let used (e : G.Edge) := (G.tail e).val ∈ real ∨ (G.head e).val ∈ real
  let A := {e : G.Edge // used e}
  have hadj (e : G.Edge) : (tileGrid d).Adj (G.tail e).val (G.head e).val := by
    have he := e.property
    rw [← SimpleGraphCurrent.edge_mk_tail_head (finiteTileGrid points) e] at he
    exact he
  have endpoints (e : A) : (G.tail e.val).val ∈ s ∧ (G.head e.val).val ∈ s := by
    rcases e.property with hl | hr
    · refine ⟨mem_projectionGroundSites_of_real b top roots real hl, ?_⟩
      by_cases hh : (G.head e.val).val ∈ real
      · exact mem_projectionGroundSites_of_real b top roots real hh
      · exact mem_projectionGroundSites_of_exterior b top roots real hl (hadj e.val)
          (outside _ (G.head e.val).property hh)
    · refine ⟨?_,mem_projectionGroundSites_of_real b top roots real hr⟩
      by_cases hh : (G.tail e.val).val ∈ real
      · exact mem_projectionGroundSites_of_real b top roots real hh
      · exact mem_projectionGroundSites_of_exterior b top roots real hr (hadj e.val).symm
          (outside _ (G.tail e.val).property hh)
  let left (e : A) : s := ⟨(G.tail e.val).val,(endpoints e).1⟩
  let right (e : A) : s := ⟨(G.head e.val).val,(endpoints e).2⟩
  let tag (e : A) : M.Edge :=
    ⟨s(left e,right e), hadj e.val⟩
  have hg (e : A) : (s(G.tail e.val,G.head e.val)) = e.val.val :=
    SimpleGraphCurrent.edge_mk_tail_head (finiteTileGrid points) e.val
  have hinj : Function.Injective tag := by
    intro e f he
    have he' := congrArg (fun x : M.Edge => x.val) he
    change s(left e,right e) = s(left f,right f) at he'
    apply Subtype.ext
    apply Subtype.ext
    rw [← hg, ← hg]
    rcases Sym2.mk_eq_mk_iff (p := (left e,right e)) (q := (left f,right f)) |>.mp he' with hs | hs
    · exact Sym2.mk_eq_mk_iff.mpr (Or.inl (Prod.ext
        (Subtype.ext (congrArg (fun x : s × s => x.1.val) hs))
        (Subtype.ext (congrArg (fun x : s × s => x.2.val) hs))))
    · exact Sym2.mk_eq_mk_iff.mpr (Or.inr (Prod.ext
        (Subtype.ext (congrArg (fun x : s × s => x.1.val) hs))
        (Subtype.ext (congrArg (fun x : s × s => x.2.val) hs))))
  let cost (e : M.Edge) := (v (M.tail e).val - v (M.head e).val)^2
  let costG (e : G.Edge) := (v (G.tail e).val - v (G.head e).val)^2
  have heq (e : A) : costG e.val = cost (tag e) := by
    have he : s(M.tail (tag e),M.head (tag e)) = s(left e,right e) :=
      SimpleGraphCurrent.edge_mk_tail_head (finiteTileGrid s) (tag e)
    rcases (Sym2.mk_eq_mk_iff (p := (M.tail (tag e),M.head (tag e))) (q := (left e,right e))).mp he with h | h
    · exact (congrArg (fun z : s × s => (v z.1.val - v z.2.val)^2) h).symm
    · exact (sub_sq_comm (v (left e).val) (v (right e).val)).trans
        (congrArg (fun z : s × s => (v z.1.val - v z.2.val)^2) h).symm
  calc
    _ = ∑ e : G.Edge, if used e then costG e else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : used e
      · exact (ite_eq_left h).symm
      · rw [ite_eq_right h]
        change ¬ ((G.tail e).val ∈ real ∨ (G.head e).val ∈ real) at h
        simp [costG, v, projectionZeroExtend, show (G.tail e).val ∉ real from fun k => h (Or.inl k),
          show (G.head e).val ∉ real from fun k => h (Or.inr k)]
    _ = ∑ e : A, costG e.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (fun _ => Finset.mem_filter_univ _) _
    _ = ∑ e : A, cost (tag e) := Finset.sum_congr rfl fun e _ => heq e
    _ = ∑ e ∈ Finset.univ.image tag, cost e :=
      (Finset.sum_image (fun _ _ _ _ he => hinj he)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- Reorienting the edges of the augmented support leaves the same
drop energy and the same comparison against the physical graph. -/
theorem augmentedPositiveGrid_energy_le_comparison {d : ℕ} (b top : ℕ)
    (roots real points : Finset (Site d))
    (outside : ∀ x ∈ points, x ∉ real → (tileParent b)^[top] x ∉ roots)
    (U : real → ℝ) :
    let A := positiveTileLevel points
    let M := tileCurrentLevel (projectionGroundSites b top roots real)
    let v := projectionZeroExtend U
    (∑ e : A.Edge, (v (A.tail e).val - v (A.head e).val)^2) ≤
      ∑ e : M.Edge, (v (M.tail e).val - v (M.head e).val)^2 := by
  classical
  intro A M v
  apply le_trans _ (augmentedGrid_energy_le_comparison b top roots real points outside U)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro e _
  change (v ((if physicalTileFlip points e then (tileCurrentLevel points).head e
    else (tileCurrentLevel points).tail e) : points).val -
    v ((if physicalTileFlip points e then (tileCurrentLevel points).tail e
    else (tileCurrentLevel points).head e) : points).val)^2 = _
  cases hs : physicalTileFlip points e
  · simp [hs, v]
  · simpa [hs, v] using sub_sq_comm (v ((tileCurrentLevel points).head e).val) (v ((tileCurrentLevel points).tail e).val)

end LorentzMirror.Moments
