import LorentzMirror.Escape.Retention.HierarchyCurrent
import LorentzMirror.Escape.Retention.GridDetourCurrent
import Mathlib.Combinatorics.SimpleGraph.Maps

namespace LorentzMirror.Retention.CurrentLevel

open scoped Classical BigOperators

/-- A local current graph embedded in a finer graph. The orientation
of each edge can be reversed by the embedding. -/
structure EdgeEmbedding (L M : CurrentLevel) where
  vertex : L.Vertex ↪ M.Vertex
  edge : L.Edge ↪ M.Edge
  aligned : L.Edge → Bool
  tail_eq : ∀ e, M.tail (edge e) = vertex (if aligned e then L.tail e else L.head e)
  head_eq : ∀ e, M.head (edge e) = vertex (if aligned e then L.head e else L.tail e)

namespace EdgeEmbedding

variable {L M : CurrentLevel} (emb : EdgeEmbedding L M)

private noncomputable def signed (J : L.Edge → ℝ) (e : L.Edge) : ℝ :=
  if emb.aligned e then J e else -J e

/-- Transport a current along its edge embedding and extend by zero
away from the embedded local graph. -/
noncomputable def extend (J : L.Edge → ℝ) (f : M.Edge) : ℝ :=
  ∑ e, if emb.edge e = f then emb.signed J e else 0

theorem extend_at_edge (J : L.Edge → ℝ) (e : L.Edge) :
    emb.extend J (emb.edge e) = emb.signed J e := by
  simp only [extend,emb.edge.injective.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem extend_at_edge_eq_zero_iff (J : L.Edge → ℝ) (e : L.Edge) :
    emb.extend J (emb.edge e) = 0 ↔ J e = 0 := by
  rw [emb.extend_at_edge]
  cases h : emb.aligned e <;> simp [signed,h]

theorem extend_eq_zero_outside (J : L.Edge → ℝ) (f : M.Edge)
    (hf : f ∉ Set.range emb.edge) : emb.extend J f = 0 := by
  have hn (e : L.Edge) : emb.edge e ≠ f := fun he => hf ⟨e,he⟩
  simp [extend,hn]

/-- Extending a current on an embedded local graph preserves its
squared norm even when the chosen orientations differ. -/
theorem energy_extend (J : L.Edge → ℝ) : M.energy (emb.extend J) = L.energy J := by
  unfold energy
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb.edge))
    (f := fun f => (emb.extend J f)^2)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [emb.extend_at_edge]
    simp only [signed]
    split <;> simp
  · intro f _ hf
    rw [emb.extend_eq_zero_outside J f]
    · simp
    · simpa using hf

/-- At a global vertex, the extended divergence is the signed sum of
the embedded endpoint masses. Edges outside the image contribute zero. -/
theorem divergence_extend (J : L.Edge → ℝ) (x : M.Vertex) :
    M.divergence (emb.extend J) x =
      (∑ e, if emb.vertex (L.tail e) = x then J e else 0) -
        ∑ e, if emb.vertex (L.head e) = x then J e else 0 := by
  change currentDivergence M.tail M.head (emb.extend J) x = _
  unfold extend
  rw [currentDivergence_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold currentDivergence
  have hsing (endpt : M.Edge → M.Vertex) :
      (∑ f, if endpt f = x then (if emb.edge e = f then emb.signed J e else 0) else 0) =
        if endpt (emb.edge e) = x then emb.signed J e else 0 := by
    simp_rw [← ite_and, and_comm (a := _ = x), ite_and]
    simp
  rw [hsing M.tail,hsing M.head,emb.tail_eq,emb.head_eq]
  cases h : emb.aligned e <;> simp only [h,Bool.false_eq_true,ite_false,ite_true,signed]
  · by_cases ht : emb.vertex (L.tail e) = x <;> by_cases hh : emb.vertex (L.head e) = x <;>
      simp [ht,hh]

theorem divergence_extend_at (J : L.Edge → ℝ) (x : L.Vertex) :
    M.divergence (emb.extend J) (emb.vertex x) = L.divergence J x := by
  rw [emb.divergence_extend]
  simp [currentDivergence,emb.vertex.injective.eq_iff]

theorem divergence_extend_outside (J : L.Edge → ℝ) (x : M.Vertex)
    (hx : x ∉ Set.range emb.vertex) : M.divergence (emb.extend J) x = 0 := by
  have hn (v : L.Vertex) : emb.vertex v ≠ x := fun h => hx ⟨v,h⟩
  simp [emb.divergence_extend,hn]

end EdgeEmbedding

open SimpleGraph SimpleGraphCurrent

/-- Use the chosen orientation of every edge of a finite simple graph. -/
noncomputable def ofGraph {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    CurrentLevel where
  Vertex := V
  Edge := G.edgeSet
  finiteVertex := inferInstance
  finiteEdge := inferInstance
  tail := edgeTail G
  head := edgeHead G

/-- A graph homomorphism with injective vertex map gives an actual
signed current embedding. This includes the inclusion of an induced
two-parent rectangle in a finer retained grid. -/
noncomputable def EdgeEmbedding.ofGraphHom {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [Fintype G.edgeSet] [Fintype H.edgeSet]
    (f : G →g H) (hinj : Function.Injective f) :
    EdgeEmbedding (ofGraph G) (ofGraph H) := by
  classical
  let ee : G.edgeSet ↪ H.edgeSet :=
    ⟨f.mapEdgeSet,SimpleGraph.Hom.mapEdgeSet.injective f hinj⟩
  have hends (e : G.edgeSet) : (edgeTail H (ee e),edgeHead H (ee e)) =
      (f (edgeTail G e), f (edgeHead G e)) ∨
       (edgeTail H (ee e),edgeHead H (ee e)) =
      (f (edgeHead G e), f (edgeTail G e)) := by
    apply (Sym2.mk_eq_mk_iff).mp
    rw [edge_mk_tail_head]
    change Sym2.map f e.val = s(f (edgeTail G e), f (edgeHead G e))
    exact congrArg (Sym2.map f) (edge_mk_tail_head G e).symm
  let a (e : G.edgeSet) := decide ((edgeTail H (ee e),edgeHead H (ee e)) =
    (f (edgeTail G e), f (edgeHead G e)))
  refine ⟨⟨f,hinj⟩,ee,a,?_,?_⟩
  · intro e
    change edgeTail H (ee e) = f (if a e then edgeTail G e else edgeHead G e)
    by_cases he : (edgeTail H (ee e),edgeHead H (ee e)) = (f (edgeTail G e), f (edgeHead G e))
    · rw [show a e = true from decide_eq_true he]
      exact congrArg Prod.fst he
    · rw [show a e = false from decide_eq_false_iff_not.mpr he]
      exact congrArg Prod.fst ((hends e).resolve_left he)
  · intro e
    change edgeHead H (ee e) = f (if a e then edgeHead G e else edgeTail G e)
    by_cases he : (edgeTail H (ee e),edgeHead H (ee e)) = (f (edgeTail G e), f (edgeHead G e))
    · rw [show a e = true from decide_eq_true he]
      exact congrArg Prod.snd he
    · rw [show a e = false from decide_eq_false_iff_not.mpr he]
      exact congrArg Prod.snd ((hends e).resolve_left he)

end LorentzMirror.Retention.CurrentLevel
