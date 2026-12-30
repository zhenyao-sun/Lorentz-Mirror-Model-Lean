import LorentzMirror.Escape.Retention.DirectedAssignment

namespace LorentzMirror.Retention.ArrowGraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (G : ArrowGraph V E)

namespace DirectedAssignment

variable (P : G.DirectedAssignment)

/-- Unfold each interior vertex into one vertex per matched arrival. A path
through this graph is forced to respect the specified assignment. -/
def pathGraph : ArrowGraph G.Arrival E where
  tail a := if h : G.tail a = none then none else some (P.pair.symm ⟨a, h⟩)
  head a := if h : G.head a = none then none else some ⟨a, h⟩

@[simp] theorem pathGraph_head_none (a : E) : (P.pathGraph G).head a = none ↔ G.head a = none := by
  simp [pathGraph]

@[simp] theorem pathGraph_tail_none (a : E) : (P.pathGraph G).tail a = none ↔ G.tail a = none := by
  simp [pathGraph]

theorem pathGraph_head_some (a : E) (x : G.Arrival) :
    (P.pathGraph G).head a = some x ↔ a = x.val := by
  constructor
  · simp only [pathGraph]
    split
    · intro h; contradiction
    · intro h
      exact congrArg Subtype.val (Option.some.inj h)
  · rintro rfl
    simp [pathGraph, x.property]

theorem pathGraph_tail_some (a : E) (x : G.Arrival) :
    (P.pathGraph G).tail a = some x ↔ a = (P.pair x).val := by
  constructor
  · simp only [pathGraph]
    split
    · intro h; contradiction
    · intro h
      exact congrArg Subtype.val (P.pair.symm_apply_eq.mp (Option.some.inj h))
  · intro h
    subst a
    simp [pathGraph, (P.pair x).property]

private def projectPathVertex (u : Option G.Arrival) : Option V :=
  u.bind fun a => G.head a.val

private theorem head_projectPathVertex (a : E) :
    projectPathVertex G ((P.pathGraph G).head a) = G.head a := by
  simp only [pathGraph, projectPathVertex]
  split <;> simp_all

private theorem tail_projectPathVertex (a : E) :
    projectPathVertex G ((P.pathGraph G).tail a) = G.tail a := by
  simp only [pathGraph, projectPathVertex]
  split
  · simp_all
  · rename_i h
    simpa using (P.atVertex (P.pair.symm ⟨a, h⟩)).symm

theorem pathGraph_walk_project {x y : Option G.Arrival} {xs : List E}
    (h : (P.pathGraph G).Walk x y xs) :
    G.Walk (projectPathVertex G x) (projectPathVertex G y) xs := by
  induction h with
  | nil => exact .nil _
  | @cons x y a xs ht _ ih =>
    have ha := congrArg (projectPathVertex G) ht
    rw [P.tail_projectPathVertex G] at ha
    rw [P.head_projectPathVertex G] at ih
    exact .cons ha ih

private theorem pathGraph_balanced [Fintype E]
    (hb : (G.outgoing Finset.univ none).card = (G.incoming Finset.univ none).card) :
    ∀ v, ((P.pathGraph G).outgoing Finset.univ v).card =
      ((P.pathGraph G).incoming Finset.univ v).card := by
  intro v
  cases v with
  | none => simpa [outgoing, incoming] using hb
  | some x =>
    have ho : (P.pathGraph G).outgoing Finset.univ (some x) = {(P.pair x).val} := by
      ext a
      simp [outgoing, P.pathGraph_tail_some G]
    have hi : (P.pathGraph G).incoming Finset.univ (some x) = {x.val} := by
      ext a
      simp [incoming, P.pathGraph_head_some G]
    simp [ho, hi]

private theorem pathGraph_forest (hP : P.Acyclic G) :
    ∀ a, ReachesSink (fun x : G.Arrival => (P.pathGraph G).head (P.pair x).val) a := by
  let clock (a : G.Arrival) := Nat.find (hP a.val)
  have hs : ∀ n a, clock a = n →
      ReachesSink (fun x : G.Arrival => (P.pathGraph G).head (P.pair x).val) a := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a ha
      cases e : (P.pathGraph G).head (P.pair a).val with
      | none => exact reachesSink_of_exit e
      | some b =>
        have hab : (P.pair a).val = b.val := (P.pathGraph_head_some G _ _).mp e
        have hn : P.next G a.val = some b.val := by simp [next, a.property, hab]
        have hl : clock b < clock a := sinkHeight_lt hP hn
        exact (reachesSink_iff_next e).mpr (ih _ (ha ▸ hl) b rfl)
  exact fun a => hs _ a rfl

/-- Given a full acyclic assignment, read its paths in the prescribed source
order. All arrows are read, and every consecutive interior pair realizes
the original assignment. -/
theorem exists_pathGraph_walk [Fintype E] (hP : P.Acyclic G)
    (hb : (G.outgoing Finset.univ none).card = (G.incoming Finset.univ none).card)
    (sourceRank : E → ℕ)
    (hs : ∀ a b, G.tail a = none → G.tail b = none → sourceRank a = sourceRank b → a = b) :
    ∃ T : (P.pathGraph G).CompleteWalk,
      T.arrows.Pairwise (fun a b => G.tail a = none → G.tail b = none → sourceRank a < sourceRank b) := by
  let Q := P.pathGraph G
  have hlast (a : G.Arrival) : Q.tail (P.pair a).val = some a :=
    (P.pathGraph_tail_some G _ a).mpr rfl
  have hrank : ∀ a b, Q.tail a = Q.tail b → sourceRank a = sourceRank b → a = b := by
    intro a b he hr
    cases hx : Q.tail a with
    | none =>
      exact hs a b ((P.pathGraph_tail_none G a).mp hx)
        ((P.pathGraph_tail_none G b).mp (he.symm.trans hx)) hr
    | some x =>
      exact ((P.pathGraph_tail_some G a x).mp hx).trans
        (((P.pathGraph_tail_some G b x).mp (he.symm.trans hx)).symm)
  have hm (v : G.Arrival) (b : E) (hb : Q.tail b = some v) :
      sourceRank b ≤ sourceRank (P.pair v).val := le_of_eq
    (congrArg sourceRank ((P.pathGraph_tail_some G b v).mp hb))
  obtain ⟨trace, h⟩ := Q.exists_complete_greedyRun (P.pathGraph_balanced G hb) hrank hlast hm
    (P.pathGraph_forest G hP)
  refine ⟨⟨trace.reverse, h.walk Q, List.nodup_reverse.mpr (h.nodup Q), ?_⟩, ?_⟩
  · intro a
    exact List.mem_reverse.mpr ((h.mem_iff_not_remaining Q a).mpr (by simp))
  · apply (h.ordered Q hrank).imp
    intro a b he ha hb'
    exact he (((P.pathGraph_tail_none G a).mpr ha).trans ((P.pathGraph_tail_none G b).mpr hb').symm)

/-- The assignment seen in the projected complete walk is the assignment that
constrained its traversal. -/
theorem completeWalk_assignment_project (T : (P.pathGraph G).CompleteWalk) :
    (show G.CompleteWalk from
      ⟨T.arrows, P.pathGraph_walk_project G T.walk, T.nodup, T.complete⟩).assignment = P := by
  cases P with
  | mk pair atVertex =>
    apply DirectedAssignment.ext_pair
    apply Equiv.ext
    intro a
    apply Subtype.ext
    let T' : G.CompleteWalk := ⟨T.arrows,
      (DirectedAssignment.mk pair atVertex).pathGraph_walk_project G T.walk, T.nodup, T.complete⟩
    change (T'.following a).val = (pair a).val
    have h := T.walk.adjacent (pathGraph G ⟨pair, atVertex⟩) (T'.time a.val) (T'.after_arrival_lt a)
    change (pathGraph G ⟨pair, atVertex⟩).head
      (T'.arrows[T'.time a.val]'(T'.time_lt_length a.val)) =
        (pathGraph G ⟨pair, atVertex⟩).tail (T'.following a).val at h
    rw [T'.at_time, (pathGraph_head_some G ⟨pair, atVertex⟩ _ a).mpr rfl] at h
    exact (pathGraph_tail_some G ⟨pair, atVertex⟩ _ a).mp h.symm

/-- Lifting a complete walk to the graph of its own assignment leaves the
arrow order unchanged. -/
theorem completeWalk_lift (T : G.CompleteWalk) :
    (T.assignment.pathGraph G).Walk none none T.arrows := by
  apply ArrowGraph.Walk.of_positions
  · intro _
    rfl
  · intro hi
    exact (pathGraph_tail_none G T.assignment _).mpr (T.walk.start_eq G hi)
  · intro i hi hlast
    exact (pathGraph_head_none G T.assignment _).mpr (T.walk.end_eq G i hi hlast)
  · intro i hi
    let a := T.arrows[i]'(by omega)
    let b := T.arrows[i + 1]'hi
    have hab : G.head a = G.tail b := T.walk.adjacent G i hi
    by_cases ha : G.head a = none
    · exact ((pathGraph_head_none G T.assignment a).mpr ha).trans
        ((pathGraph_tail_none G T.assignment b).mpr (hab.symm.trans ha)).symm
    · let a' : G.Arrival := ⟨a, ha⟩
      have hb : (T.assignment.pair a').val = b := by
        change T.arrows[T.time a + 1]'(T.after_arrival_lt a') = b
        have he : T.time a = i := T.time_at i (by omega)
        simp only [he]
        rfl
      exact ((pathGraph_head_some G T.assignment a a').mpr rfl).trans
        ((pathGraph_tail_some G T.assignment b a').mpr hb.symm).symm

/-- Source order and the induced assignment determine the entire complete
chronological list. -/
theorem completeWalk_eq_of_same_assignment (T U : G.CompleteWalk)
    (heq : T.assignment = U.assignment) (sourceRank : E → ℕ)
    (hT : T.arrows.Pairwise fun a b => G.tail a = none → G.tail b = none → sourceRank a < sourceRank b)
    (hU : U.arrows.Pairwise fun a b => G.tail a = none → G.tail b = none → sourceRank a < sourceRank b) :
    T.arrows = U.arrows := by
  let Q := T.assignment.pathGraph G
  have hwT : Q.Walk none none T.arrows := completeWalk_lift G T
  have hwU : Q.Walk none none U.arrows := by
    rw [show Q = U.assignment.pathGraph G from congrArg (fun P => P.pathGraph G) heq]
    exact completeWalk_lift G U
  have ho (xs : List E) (hn : xs.Nodup)
      (h : xs.Pairwise fun a b => G.tail a = none → G.tail b = none → sourceRank a < sourceRank b) :
      xs.Pairwise fun a b => Q.tail a = Q.tail b → sourceRank a < sourceRank b := by
    refine (List.Pairwise.and hn h).imp ?_
    intro a b ⟨hne, hr⟩ he
    cases ha : Q.tail a with
    | none =>
      exact hr ((pathGraph_tail_none G T.assignment a).mp ha)
        ((pathGraph_tail_none G T.assignment b).mp (he.symm.trans ha))
    | some x =>
      exact (hne (((pathGraph_tail_some G T.assignment a x).mp ha).trans
        ((pathGraph_tail_some G T.assignment b x).mp (he.symm.trans ha)).symm)).elim
  exact hwT.eq_of_ordered Q hwU T.nodup U.nodup
    (fun a => iff_of_true (T.complete a) (U.complete a)) (ho _ T.nodup hT) (ho _ U.nodup hU)

end DirectedAssignment
end LorentzMirror.Retention.ArrowGraph
