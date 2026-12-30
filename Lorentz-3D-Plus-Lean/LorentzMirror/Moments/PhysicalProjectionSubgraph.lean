import LorentzMirror.Moments.PhysicalProjectionEnergy

namespace LorentzMirror.Moments

open LorentzMirror.Retention LorentzMirror.Retention.CurrentLevel SimpleGraph
open scoped BigOperators Classical

/-- Adding exterior vertices and their zero potentials can only
increase the real retained grid's energy. The actual simple edges
embed without identifying two real faces. -/
theorem retainedGrid_energy_le_grounded {d : ℕ} (b top : ℕ)
    (roots real : Finset (Site d)) (U : real → ℝ) :
    let L := tileCurrentLevel real
    let M := tileCurrentLevel (projectionGroundSites b top roots real)
    let v := projectionZeroExtend U
    (∑ e : L.Edge, (U (L.tail e) - U (L.head e))^2) ≤
      ∑ e : M.Edge, (v (M.tail e).val - v (M.head e).val)^2 := by
  classical
  intro L M v
  let s := projectionGroundSites b top roots real
  let hom : finiteTileGrid real →g finiteTileGrid s :=
    { toFun := fun w => ⟨w.val, mem_projectionGroundSites_of_real b top roots real w.property⟩
      map_rel' := fun {_ _} he => he }
  let emb : EdgeEmbedding L M := EdgeEmbedding.ofGraphHom hom
    (fun _ _ he => Subtype.ext (congrArg (fun w : s => w.val) he))
  let D (e : M.Edge) := (v (M.tail e).val - v (M.head e).val)^2
  have hEmb (x : L.Vertex) : (emb.vertex x).val = x.val := rfl
  have hv (x : L.Vertex) : v (emb.vertex x).val = U x := by
    rw [hEmb]
    simp only [v, projectionZeroExtend, dite_eq_left x.property]
    rfl
  have hsq (e : L.Edge) : (U (L.tail e) - U (L.head e))^2 = D (emb.edge e) := by
    dsimp only [D]
    rw [emb.tail_eq, emb.head_eq]
    cases h : emb.aligned e
    · simpa only [h, Bool.false_eq_true, ite_false, hv] using sub_sq_comm (U (L.tail e)) (U (L.head e))
    · simp only [h, ite_true, hv]
  calc
    _ = ∑ e : L.Edge, D (emb.edge e) := Finset.sum_congr rfl fun e _ => hsq e
    _ = ∑ e ∈ Finset.univ.image emb.edge, D e :=
      (Finset.sum_image (fun _ _ _ _ he => emb.edge.injective he)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)

end LorentzMirror.Moments
