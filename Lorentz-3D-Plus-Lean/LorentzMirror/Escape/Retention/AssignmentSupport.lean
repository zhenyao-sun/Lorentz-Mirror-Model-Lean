import LorentzMirror.Escape.Retention.SplitCount

namespace LorentzMirror.Retention.ArrowGraph

open scoped Classical

variable {V E : Type*} [DecidableEq V] (G : ArrowGraph V E)

/-- Sites that cannot occur as an interior tail. A feasible assignment
also rules them out as interior heads. -/
def emptySites : Set V := {v | ∀ a, G.tail a ≠ some v}

abbrev OccupiedSite := KeptVertex G.emptySites

/-- Keep the unchanged labelled arrows and index only the sites with a
departure. -/
noncomputable def supportGraph : ArrowGraph G.OccupiedSite E :=
  G.splitReducedGraph G.emptySites

private theorem not_empty_tail (a : E) (v : V) (h : G.tail a = some v) :
    v ∉ G.emptySites := fun hv => hv a h

private theorem not_empty_head (P : G.DirectedAssignment) (a : E) (v : V) (h : G.head a = some v) :
    v ∉ G.emptySites := by
  have hn : G.head a ≠ none := h.trans_ne (Option.some_ne_none _)
  exact G.not_empty_tail _ v ((P.atVertex ⟨a,hn⟩).trans h)

private theorem split_emptySites_eq (P : G.DirectedAssignment) :
    G.splitVertices G.emptySites = G := by
  have ht : (G.splitVertices G.emptySites).tail = G.tail := by
    funext a
    cases h : G.tail a with
    | none => simp [splitVertices, detach, h]
    | some v =>
      have hv := G.not_empty_tail a v h
      simp [splitVertices, detach, h, hv]
  have hh : (G.splitVertices G.emptySites).head = G.head := by
    funext a
    cases h : G.head a with
    | none => simp [splitVertices, detach, h]
    | some v =>
      have hv := G.not_empty_head P a v h
      simp [splitVertices, detach, h, hv]
  cases G
  simp only [splitVertices] at ht hh ⊢
  rw [ht, hh]

/-- Reindexing by the occupied sites preserves all acyclic assignments.
An arbitrary feasible assignment witnesses that no label was discarded. -/
noncomputable def supportAcyclicEquiv (P : G.DirectedAssignment) :
    {Q : G.DirectedAssignment // Q.Acyclic G} ≃
      {Q : G.supportGraph.DirectedAssignment // Q.Acyclic G.supportGraph} :=
  (Equiv.cast (congrArg (fun H : ArrowGraph V E =>
      {Q : H.DirectedAssignment // Q.Acyclic H}) (G.split_emptySites_eq P).symm)).trans
    (G.splitReducedAcyclicEquiv G.emptySites)

private theorem exists_departure_at (v : G.OccupiedSite) : ∃ a, G.tail a = some v.val := by
  exact not_forall_not.mp v.property

noncomputable instance [Finite E] : Fintype G.OccupiedSite := by
  let f : G.OccupiedSite → E := fun v => (G.exists_departure_at v).choose
  have h (v : G.OccupiedSite) : G.tail (f v) = some v.val := (G.exists_departure_at v).choose_spec
  let _ : Finite G.OccupiedSite := Finite.of_injective f fun a b hab => Subtype.ext
    (Option.some.inj ((h a).symm.trans ((congrArg G.tail hab).trans (h b))))
  exact Fintype.ofFinite _

theorem support_has_exit (v : G.OccupiedSite) : Nonempty (G.supportGraph.ExitArrow v) := by
  obtain ⟨a,ha⟩ := G.exists_departure_at v
  exact ⟨⟨a,(keepVertex_some_iff G.emptySites (G.tail a) v).mpr ha⟩⟩



theorem supportAcyclic_next (P : G.DirectedAssignment)
    (Q : {Q : G.DirectedAssignment // Q.Acyclic G}) :
    (G.supportAcyclicEquiv P Q).val.next G.supportGraph = Q.val.next G := by
  let H := G.splitVertices G.emptySites
  have hG : H = G := G.split_emptySites_eq P
  let R := Equiv.cast (congrArg (fun J : ArrowGraph V E => {q : J.DirectedAssignment // q.Acyclic J})
    hG.symm) Q
  have castNext {J K : ArrowGraph V E} (h : J = K)
      (q : {q : K.DirectedAssignment // q.Acyclic K}) :
      ((Equiv.cast (congrArg (fun L : ArrowGraph V E =>
        {q : L.DirectedAssignment // q.Acyclic L}) h.symm) q).val.next J) = q.val.next K := by
    cases h
    rfl
  have hcast : R.val.next H = Q.val.next G := castNext hG Q

  exact (G.splitReduced_next G.emptySites R.val).trans hcast

theorem support_head_iff (a : E) (v : G.OccupiedSite) :
    G.supportGraph.head a = some v ↔ G.head a = some v.val :=
  keepVertex_some_iff G.emptySites (G.head a) v

theorem support_tail_iff (a : E) (v : G.OccupiedSite) :
    G.supportGraph.tail a = some v ↔ G.tail a = some v.val :=
  keepVertex_some_iff G.emptySites (G.tail a) v

variable [Fintype E] [DecidableEq E]

/-- Incidence balance is forced by an actual assignment at each interior
vertex, independently of feasibility of the forest count. -/
theorem balanced_of_assignment (P : G.DirectedAssignment) (v : V) :
    (G.outgoing Finset.univ (some v)).card = (G.incoming Finset.univ (some v)).card := by
  let f : {a : E // G.head a = some v} ≃ G.ExitArrow v :=
    { toFun a :=
        let b : G.Arrival := ⟨a.val,a.property.trans_ne (Option.some_ne_none _)⟩
        ⟨(P.pair b).val,(P.atVertex b).trans a.property⟩
      invFun a :=
        let b : G.Departure := ⟨a.val,a.property.trans_ne (Option.some_ne_none _)⟩
        ⟨(P.pair.symm b).val,by
          have h := P.atVertex (P.pair.symm b)
          rw [Equiv.apply_symm_apply] at h
          exact h.symm.trans a.property⟩
      left_inv a := by
        apply Subtype.ext
        exact congrArg (fun x : G.Arrival => x.val) (P.pair.symm_apply_apply
          (⟨a.val,a.property.trans_ne (Option.some_ne_none _)⟩ : G.Arrival))
      right_inv a := by
        apply Subtype.ext
        exact congrArg (fun x : G.Departure => x.val) (P.pair.apply_symm_apply
          (⟨a.val,a.property.trans_ne (Option.some_ne_none _)⟩ : G.Departure)) }
  have h := Fintype.card_congr f
  simpa only [Fintype.card_subtype, outgoing,incoming] using h.symm

end LorentzMirror.Retention.ArrowGraph
