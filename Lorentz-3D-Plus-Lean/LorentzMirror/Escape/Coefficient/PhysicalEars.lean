import LorentzMirror.Escape.Coefficient.SegmentEdges

open SimpleGraph

namespace LorentzMirror.Escape.Coefficient

noncomputable section

/-- Build a walk directly from the successive vertices and step proofs of a
finite indexed trace. -/
def indexedWalk {V : Type*} {G : SimpleGraph V} (v : ℕ → V) (L : ℕ)
    (hs : ∀ j < L, G.Adj (v j) (v (j+1))) :
    (j n : ℕ) → j+n ≤ L → G.Walk (v j) (v (j+n))
  | j, 0, _ => .nil
  | j, n+1, h =>
    (Walk.cons (hs j (by omega)) (indexedWalk v L hs (j+1) n (by omega))).copy rfl
      (congrArg v (by omega))

theorem indexedWalk_edges {V : Type*} {G : SimpleGraph V} (v : ℕ → V) (L : ℕ)
    (hs : ∀ j < L, G.Adj (v j) (v (j+1))) (j n : ℕ) (h : j+n ≤ L) :
    (indexedWalk v L hs j n h).edges =
      (List.range' j n).map (fun k => s(v k,v (k+1))) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [indexedWalk, Walk.edges_copy, Walk.edges_cons, List.range'_succ, List.map_cons]
    rw [ih]

theorem indexedWalk_support {V : Type*} {G : SimpleGraph V} (v : ℕ → V) (L : ℕ)
    (hs : ∀ j < L, G.Adj (v j) (v (j+1))) (j n : ℕ) (h : j+n ≤ L) :
    (indexedWalk v L hs j n h).support = (List.range' j (n+1)).map v := by
  induction n generalizing j with
  | zero => simp [indexedWalk, List.range'_succ]
  | succ n ih =>
    simp only [indexedWalk, Walk.support_copy, Walk.support_cons, List.range'_succ, List.map_cons]
    rw [ih]
    simp [List.range'_succ]

def compressedGraph (s : State d) (η : MarkedEnvironment d) (N : ℕ) : SimpleGraph (Site d) :=
  SimpleGraph.fromEdgeSet {e | ∃ j < compressedLength s η N,
    e = s(compressedPoint s η N j, compressedPoint s η N (j+1))}

theorem compressedGraph_adj {s : State d} {η : MarkedEnvironment d} {N j : ℕ}
    (hη : ValidMarks η) (hj : j < compressedLength s η N) :
    (compressedGraph s η N).Adj (compressedPoint s η N j) (compressedPoint s η N (j+1)) :=
  by
  unfold compressedGraph
  rw [SimpleGraph.fromEdgeSet_adj]
  exact ⟨⟨j,hj,rfl⟩,(compressedPoint_ne hη hj).symm⟩

def compressedWalk (s : State d) (η : MarkedEnvironment d) (N : ℕ) (hη : ValidMarks η) :
    (compressedGraph s η N).Walk (compressedPoint s η N 0)
      (compressedPoint s η N (compressedLength s η N)) :=
  (indexedWalk (compressedPoint s η N) (compressedLength s η N)
    (fun j hj => compressedGraph_adj hη hj) 0 (compressedLength s η N) (by omega)).copy rfl
      (congrArg _ (Nat.zero_add _))

theorem compressedWalk_isTrail {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    (hη : ValidMarks η) (hfirst : ∀ j, 0 < j → j < N → walk s η j ≠ s) :
    (compressedWalk s η N hη).IsTrail := by
  unfold compressedWalk
  rw [Walk.isTrail_def, Walk.edges_copy, indexedWalk_edges]
  apply List.Nodup.map_on
  · intro a ha b hb he
    exact compressed_edges_inj hη hfirst
      (Finset.mem_range.mpr (by simpa using ha))
      (Finset.mem_range.mpr (by simpa using hb)) he
  · exact List.nodup_range'

theorem compressed_length_pos {s : State d} {η : MarkedEnvironment d} {N : ℕ} (hN : 0 < N) :
    0 < compressedLength s η N := by
  have hc : 1 < (separators s η N).card := Finset.one_lt_card_iff.mpr
    ⟨0,N,zero_mem_separators s η N,end_mem_separators s η N,hN.ne⟩
  unfold compressedLength
  omega

/-- The actual compressed return can be split into a simple first-edge cycle
and attached ears, preserving each undirected segment exactly once. -/
theorem compressedReturn_cycle_and_ears {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    (hη : ValidMarks η) (hN : 0 < N) (hret : walk s η N = s)
    (hfirst : ∀ j, 0 < j → j < N → walk s η j ≠ s) :
    ∃ c : RootedCycle (compressedGraph s η N),
      c.2.val.edges.head? = (compressedWalk s η N hη).edges.head? ∧
      ∃ es : List (EarWalk (compressedGraph s η N)), AttachedEars _ (cycleVertices c) es ∧
        ((compressedWalk s η N hη).edges : Multiset (Sym2 (Site d))) =
          cycleEdges c + (es.map earEdges).sum := by
  classical
  have he : compressedPoint s η N (compressedLength s η N) = compressedPoint s η N 0 := by
    unfold compressedPoint
    rw [compressedTime_last, compressedTime_zero,hret]
    rfl
  let w := (compressedWalk s η N hη).copy rfl he
  have ht : w.IsTrail := by simpa [w] using compressedWalk_isTrail hη hfirst
  have hn : ¬w.Nil := by
    rw [← Walk.length_eq_zero_iff]
    intro he'
    have hlen := congrArg List.length (indexedWalk_edges (compressedPoint s η N)
      (compressedLength s η N) (fun j hj => compressedGraph_adj hη hj) 0
      (compressedLength s η N) (by omega))
    have hw : w.length = compressedLength s η N := by simpa [w,compressedWalk] using hlen
    exact (compressed_length_pos hN).ne' (hw ▸ he')
  obtain ⟨c,hc,es,hes,he'⟩ := closedTrail_cycle_and_ears w ⟨ht,fun h => hn (h ▸ (by simp : (Walk.nil : (compressedGraph s η N).Walk _ _).Nil))⟩
  exact ⟨c, by simpa [w] using hc, es,hes,by simpa [w] using he'⟩

end

end LorentzMirror.Escape.Coefficient
