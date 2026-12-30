import LorentzMirror.Escape.Coefficient.AxisTrailDeficit
import LorentzMirror.Escape.Coefficient.PhysicalEars
import LorentzMirror.Escape.Coefficient.RareCompressed

open SimpleGraph

namespace LorentzMirror.Escape.Coefficient

noncomputable section

private theorem mem_fold_earVertices {G : SimpleGraph (Site d)} (A : Finset (Site d))
    (es : List (EarWalk G)) (x : Site d) :
    x ∈ es.foldl addEarVertices A ↔ x ∈ A ∨ ∃ e ∈ es, x ∈ e.2.2.val.support := by
  classical
  induction es generalizing A with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, ih]
    simp only [addEarVertices, Finset.mem_union, List.mem_toFinset, List.mem_cons]
    constructor
    · rintro ((ha | he) | ⟨f,hf,hx⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨e,Or.inl rfl,he⟩
      · exact Or.inr ⟨f,Or.inr hf,hx⟩
    · rintro (ha | ⟨f,rfl | hf,hx⟩)
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr hx)
      · exact Or.inr ⟨f,hf,hx⟩

private theorem mem_sum_earEdges {G : SimpleGraph (Site d)} (es : List (EarWalk G))
    (a : Sym2 (Site d)) :
    a ∈ (es.map earEdges).sum ↔ ∃ e ∈ es, a ∈ e.2.2.val.edges := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.map_cons, List.sum_cons, Multiset.mem_add, ih]
    simp only [earEdges, Multiset.mem_coe, List.mem_cons]
    constructor
    · rintro (he | ⟨f,hf,hx⟩)
      · exact ⟨e,Or.inl rfl,he⟩
      · exact ⟨f,Or.inr hf,hx⟩
    · rintro ⟨f,rfl | hf,hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨f,hf,hx⟩

theorem support_eq_fold_of_ear_edges {G : SimpleGraph (Site d)} {u v : Site d}
    (w : G.Walk u v) (hn : ¬w.Nil) (c : RootedCycle G) (es : List (EarWalk G))
    (he : (w.edges : Multiset (Sym2 (Site d))) = cycleEdges c + (es.map earEdges).sum) :
    w.support.toFinset = es.foldl addEarVertices c.2.val.support.toFinset := by
  classical
  have hc : ¬c.2.val.Nil := by
    rw [← Walk.length_eq_zero_iff]
    have := c.2.property.three_le_length
    omega
  have hf (e : EarWalk G) : ¬e.2.2.val.Nil := by
    rw [← Walk.length_eq_zero_iff]
    exact e.2.2.property.1.ne'
  have hm (a : Sym2 (Site d)) :
      a ∈ w.edges ↔ a ∈ c.2.val.edges ∨ ∃ e ∈ es, a ∈ e.2.2.val.edges := by
    have h := congrArg (fun s : Multiset (Sym2 (Site d)) => a ∈ s) he
    rw [Multiset.mem_add, mem_sum_earEdges] at h
    exact Iff.of_eq h
  ext x
  rw [List.mem_toFinset, mem_fold_earVertices, List.mem_toFinset]
  rw [Walk.mem_support_iff_exists_mem_edges_of_not_nil hn,
      Walk.mem_support_iff_exists_mem_edges_of_not_nil hc]
  constructor
  · rintro ⟨a,ha,hx⟩
    rcases (hm a).mp ha with hl | ⟨e,he',hr⟩
    · exact Or.inl ⟨a,hl,hx⟩
    · exact Or.inr ⟨e,he',(Walk.mem_support_iff_exists_mem_edges_of_not_nil (hf e)).mpr ⟨a,hr,hx⟩⟩
  · rintro (⟨a,ha,hx⟩ | ⟨e,he',hx⟩)
    · exact ⟨a,(hm a).mpr (Or.inl ha),hx⟩
    · obtain ⟨a,ha,hx⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil (hf e)).mp hx
      exact ⟨a,(hm a).mpr (Or.inr ⟨e,he',ha⟩),hx⟩

theorem compressedGraph_axisAligned {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    (hη : ValidMarks η) : AxisAligned (compressedGraph s η N) := by
  intro u v h
  rw [compressedGraph, SimpleGraph.fromEdgeSet_adj] at h
  obtain ⟨⟨j,hj,he⟩,_⟩ := h
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨_, fun i hi => compressedPoint_axial hη hj hi⟩
  · exact ⟨_, fun i hi => (compressedPoint_axial hη hj hi).symm⟩

theorem compressedWalk_support {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    (hη : ValidMarks η) :
    (compressedWalk s η N hη).support.toFinset =
      visited (compressedPoint s η N) (compressedLength s η N) := by
  classical
  unfold compressedWalk
  rw [Walk.support_copy, indexedWalk_support]
  ext x
  rw [List.mem_toFinset, mem_visited, List.mem_map]
  simp only [List.mem_range', Nat.zero_add, Nat.one_mul, Nat.lt_succ_iff]
  aesop

theorem compressedWalk_deficit_le_two {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    (hη : ValidMarks η)
    (hm : (coincidences (compressedPoint s η N) (compressedAxis s η N)
      (compressedLength s η N)).card ≤ 1) :
    deficit (compressedWalk s η N hη).support.toFinset ≤ 2 := by
  rw [compressedWalk_support, deficit]
  have h := coincidence_count (compressedPoint s η N) (compressedAxis s η N)
    (compressedLength s η N) (fun _ hj _ hi => compressedPoint_axial hη hj hi)
  omega

/-- For a closed physical trace with at most one coincidence, the total
deficit budget is two and controls the axes of its cycle and ears. -/
theorem compressedReturn_small_deficit {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    (hη : ValidMarks η) (hN : 0 < N) (hret : walk s η N = s)
    (hfirst : ∀ j, 0 < j → j < N → walk s η j ≠ s) (hd : 0 < d)
    (hm : (coincidences (compressedPoint s η N) (compressedAxis s η N)
      (compressedLength s η N)).card ≤ 1) :
    ∃ c : RootedCycle (compressedGraph s η N),
      c.2.val.edges.head? = (compressedWalk s η N hη).edges.head? ∧
      ∃ es : List (EarWalk (compressedGraph s η N)), AttachedEars _ (cycleVertices c) es ∧
        ((compressedWalk s η N hη).edges : Multiset (Sym2 (Site d))) =
          cycleEdges c + (es.map earEdges).sum ∧
        (2 ≤ (axesOf c.2.val (compressedGraph_axisAligned hη) hd).card →
          (axesOf c.2.val (compressedGraph_axisAligned hη) hd).card = 2 ∧
          deficit c.2.val.support.toFinset = 2 ∧
          ∀ e ∈ es, (axesOf e.2.2.val (compressedGraph_axisAligned hη) hd).card = 1) := by
  obtain ⟨c,hc,es,ha,he⟩ := compressedReturn_cycle_and_ears hη hN hret hfirst
  refine ⟨c,hc,es,ha,he,fun haxes => ?_⟩
  have hn : ¬(compressedWalk s η N hη).Nil := by
    rw [← Walk.length_eq_zero_iff]
    have hlen := congrArg List.length (indexedWalk_edges (compressedPoint s η N)
      (compressedLength s η N) (fun j hj => compressedGraph_adj hη hj) 0
      (compressedLength s η N) (by omega))
    have hw : (compressedWalk s η N hη).length = compressedLength s η N := by
      simpa [compressedWalk] using hlen
    rw [hw]
    exact (compressed_length_pos hN).ne'
  have hs := support_eq_fold_of_ear_edges _ hn c es he
  exact small_deficit_cycle_axes c es ha (compressedGraph_axisAligned hη) hd haxes
    (hs ▸ compressedWalk_deficit_le_two hη hm)

end

end LorentzMirror.Escape.Coefficient
