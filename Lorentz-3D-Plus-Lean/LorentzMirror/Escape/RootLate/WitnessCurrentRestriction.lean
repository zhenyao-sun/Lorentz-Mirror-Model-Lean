import LorentzMirror.Escape.RootLate.WitnessGoodCurrent
import LorentzMirror.Moments.AugmentedGroundEnergy

namespace LorentzMirror.Retention

open CurrentLevel SimpleGraph
open scoped Classical BigOperators

private theorem positiveTile_edge_endpoints {d : ℕ} (s : Finset (Site d))
    (e : (positiveTileLevel s).Edge) :
    s((positiveTileLevel s).tail e,(positiveTileLevel s).head e) = e.val := by
  have h : s((tileCurrentLevel s).tail e,(tileCurrentLevel s).head e) = e.val :=
    SimpleGraphCurrent.edge_mk_tail_head (finiteTileGrid s) e
  change s((if physicalTileFlip s e then (tileCurrentLevel s).head e else (tileCurrentLevel s).tail e),
    (if physicalTileFlip s e then (tileCurrentLevel s).tail e else (tileCurrentLevel s).head e)) = e.val
  cases hf : physicalTileFlip s e
  · exact h
  · exact (Sym2.eq_swap).trans h

/-- The induced physical subgraph contains every edge whose endpoints
are both in the smaller set. -/
theorem positiveTileEmbedding_edge_range {d : ℕ} {s t : Finset (Site d)} (hst : s ⊆ t)
    (e : (positiveTileLevel t).Edge) (ht : ((positiveTileLevel t).tail e).val ∈ s)
    (hh : ((positiveTileLevel t).head e).val ∈ s) :
    e ∈ Set.range (positiveTileEmbedding hst).edge := by
  let a : s := ⟨((positiveTileLevel t).tail e).val,ht⟩
  let b : s := ⟨((positiveTileLevel t).head e).val,hh⟩
  have hadj : (finiteTileGrid s).Adj a b := by
    change (tileGrid d).Adj a.val b.val
    have he := e.property
    rw [← positiveTile_edge_endpoints t e] at he
    exact he
  let f : (positiveTileLevel s).Edge := ⟨s(a,b),hadj⟩
  refine ⟨f,Subtype.ext ?_⟩
  let inc : ↥s → ↥t := fun x => ⟨x.val,hst x.property⟩
  change Sym2.map inc s(a,b) = e.val
  rw [Sym2.map_mk]
  exact positiveTile_edge_endpoints t e

/-- Restrict a good-edge current to the induced good subgraph,
preserving its squared norm and divergence at each surviving vertex. -/
theorem GoodEdgeSupport.restrict {d : ℕ} {s : Finset (Site d)} {base : Site d → Prop}
    {J : (positiveTileLevel s).Edge → ℝ} (h : GoodEdgeSupport s base J) :
    let t := s.filter base
    let e := positiveTileEmbedding (Finset.filter_subset base s)
    ∃ K : (positiveTileLevel t).Edge → ℝ, e.extend K = J ∧
      (positiveTileLevel t).energy K = (positiveTileLevel s).energy J ∧
      ∀ x, (positiveTileLevel t).divergence K x = (positiveTileLevel s).divergence J (e.vertex x) := by
  intro t e
  let K (a : (positiveTileLevel t).Edge) :=
    if e.aligned a then J (e.edge a) else -(J (e.edge a))
  have he : e.extend K = J := by
    funext a
    by_cases ha : a ∈ Set.range e.edge
    · obtain ⟨u,rfl⟩ := ha
      rw [e.extend_at_edge]
      change (if e.aligned u then K u else -K u) = J (e.edge u)
      cases hu : e.aligned u <;> simp [K,hu]
    · rw [e.extend_eq_zero_outside K a ha]
      by_contra hn
      have hp := h a (Ne.symm hn)
      exact ha (positiveTileEmbedding_edge_range (Finset.filter_subset base s) a
        (Finset.mem_filter.mpr ⟨((positiveTileLevel s).tail a).property,hp.1⟩)
        (Finset.mem_filter.mpr ⟨((positiveTileLevel s).head a).property,hp.2⟩))
  refine ⟨K,he,?_,?_⟩
  · rw [← e.energy_extend K,he]
  · intro x
    rw [← e.divergence_extend_at K x,he]

end LorentzMirror.Retention

namespace LorentzMirror.Moments

open LorentzMirror.Retention LorentzMirror.Retention.CurrentLevel
open scoped Classical BigOperators

/-- Compare the actual witness current with the grounded projection
graph using only its good-supported edges. Interior bad cells retain
zero current and are never counted as artificial ground. -/
theorem goodEdgeWitness_mean_bound {d : ℕ} (b top : ℕ)
    (roots real points leafs : Finset (Site d)) (good : Site d → Prop)
    (outside : ∀ x ∈ points, good x → x ∉ real → (tileParent b)^[top] x ∉ roots)
    (hleaf : leafs ⊆ points.filter good) (hreal : leafs ⊆ real)
    (U : real → ℝ) (Gnd : Site d → ℝ) (hground : ∀ x ∈ real, Gnd x = 0)
    (J : (positiveTileLevel points).Edge → ℝ) (hgood : GoodEdgeSupport points good J)
    (hdiv : ∀ x : (positiveTileLevel points).Vertex, x.val ∈ real →
      (positiveTileLevel points).divergence J x = (if x.val ∈ leafs then 1 else 0) - Gnd x.val) :
    let M := tileCurrentLevel (projectionGroundSites b top roots real)
    let v := projectionZeroExtend U
    (∑ x : leafs, U ⟨x.val,hreal x.property⟩)^2 ≤ (positiveTileLevel points).energy J *
      ∑ e : M.Edge, (v (M.tail e).val - v (M.head e).val)^2 := by
  intro M v
  let active := points.filter good
  let A := positiveTileLevel active
  obtain ⟨K,_,hK,hdivK⟩ := hgood.restrict
  have hv (x : A.Vertex) : A.divergence K x * v x.val =
      if x.val ∈ leafs then v x.val else 0 := by
    by_cases hm : x.val ∈ real
    · rw [hdivK x,hdiv _ hm]
      change ((if x.val ∈ leafs then 1 else 0) - Gnd x.val) * v x.val = _
      rw [hground _ hm,sub_zero]
      split <;> simp_all
    · simp [v,projectionZeroExtend,hm]
  let f : leafs ↪ A.Vertex := ⟨fun x => ⟨x.val,hleaf x.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun z : A.Vertex => z.val) he)⟩
  have hsum : (∑ x : A.Vertex, A.divergence K x * v x.val) =
      ∑ x : leafs, U ⟨x.val,hreal x.property⟩ := by
    simp_rw [hv]
    rw [← Finset.sum_filter]
    have he : Finset.univ.filter (fun x : A.Vertex => x.val ∈ leafs) = Finset.univ.map f := by
      ext x
      constructor
      · intro h
        let y : leafs := ⟨x.val,(Finset.mem_filter.mp h).2⟩
        exact Finset.mem_map.mpr ⟨y,Finset.mem_univ _,Subtype.ext rfl⟩
      · rintro h
        obtain ⟨y,_,hy⟩ := Finset.mem_map.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy ▸ y.property⟩
    rw [he,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro x _
    exact dite_eq_left (hreal x.property)
  have ht := sum_currentDivergence_mul A.tail A.head K (fun x => v x.val)
  change (∑ x, A.divergence K x * v x.val) =
    ∑ e, K e * (v (A.tail e).val - v (A.head e).val) at ht
  rw [hsum] at ht
  rw [ht]
  have hdrop := augmentedPositiveGrid_energy_le_comparison b top roots real active
    (fun x hx => outside x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2) U
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ K
    (fun e => v (A.tail e).val - v (A.head e).val)).trans
    (hK ▸ mul_le_mul_of_nonneg_left hdrop (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end LorentzMirror.Moments
