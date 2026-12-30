import LorentzMirror.Escape.RootLate.FaceContactCompression
import LorentzMirror.Escape.Retention.PhysicalCompression

namespace LorentzMirror.Retention.ArrowGraph

open scoped Classical

universe u v

variable {V : Type v} {E : Type u} [DecidableEq V] [DecidableEq E] [Fintype E] (G : ArrowGraph V E)

private theorem pinnedNext_functional {R : G.Reports} (P : G.ReportCompletions R)
    {x y z : E} (hy : G.PinnedNext R x y) (hz : G.PinnedNext R x z) : y = z := by
  obtain ⟨p,hp,hpx,hpy⟩ := hy
  obtain ⟨q,hq,hqx,hqz⟩ := hz
  have h : p.1 = q.1 := Subtype.ext (hpx.trans hqx.symm)
  rw [← hpy,← hqz,← P.property.2 p hp,← P.property.2 q hq,h]

/-- A proposed elementary segment is exactly a compressed route if
both ends are unreported and every interior transition is pinned.
This lets physical interval estimates count each compressed edge
once, including intervals ending at retained face midpoints. -/
theorem route_eq_of_pinned_chain [Finite E] (R : G.Reports)
    (hW : Nonempty (G.ReportCompletions R)) (x y : E) (path : List E)
    (hs : G.IsReportStart R x) (he : G.IsReportEnd R y)
    (hp : path.IsChain (G.PinnedNext R))
    (hx : path.head? = some x) (hy : path.getLast? = some y) :
    ∃ a, (G.compressReports R hW).route a = path := by
  let S := G.compressReports_routeStarts R hW
  let F := G.compressReports_routeFinal R hW
  let a := S.equiv.symm ⟨x,hs⟩
  let P := Classical.choice hW
  have uniqueness (l r : List E) (hl : l.IsChain (G.PinnedNext R))
      (hr : r.IsChain (G.PinnedNext R))
      (hhead : l.head? = r.head?)
      (hlast : ∀ p ∈ l.getLast?, G.IsReportEnd R p)
      (hrlast : ∀ p ∈ r.getLast?, G.IsReportEnd R p) : l = r := by
    induction l generalizing r with
    | nil => exact (List.head?_eq_none_iff.mp hhead.symm).symm
    | cons u l ih =>
      cases r with
      | nil => simp at hhead
      | cons v r =>
        have hu : u = v := Option.some.inj hhead
        subst v
        cases l with
        | nil =>
          cases r with
          | nil => rfl
          | cons z r =>
            obtain ⟨p,hp,hpu,_⟩ := (List.isChain_cons_cons.mp hr).1
            exact False.elim ((hlast u (by simp)) p hp hpu)
        | cons w l =>
          cases r with
          | nil =>
            obtain ⟨p,hp,hpu,_⟩ := (List.isChain_cons_cons.mp hl).1
            exact False.elim ((hrlast u (by simp)) p hp hpu)
          | cons z r =>
            obtain ⟨hl1,hlt⟩ := List.isChain_cons_cons.mp hl
            obtain ⟨hr1,hrt⟩ := List.isChain_cons_cons.mp hr
            have hw := G.pinnedNext_functional P hl1 hr1
            apply congrArg (List.cons u)
            apply ih (z::r) hlt hrt (congrArg some hw)
            · simpa using hlast
            · simpa using hrlast
  refine ⟨a,uniqueness _ _ (G.compressReports_route_chain R hW a) hp ?_ ?_ ?_⟩
  · rw [S.head_eq,hx]
    exact congrArg (fun p : {a // G.IsReportStart R a} => some p.val) (S.equiv.apply_symm_apply _)
  · intro p hp'
    rw [F.last_eq] at hp'
    obtain rfl := Option.some.inj hp'
    exact F.end_unpinned a
  · intro p hp'
    rw [hy] at hp'
    obtain rfl := Option.some.inj hp'
    exact he

/-- Elementary halves on a segment between consecutive contacts.
The endpoints are the departing half of the first contact and the
arriving half of the last contact. -/
def betweenContactHalves (a b : E) (inside : List E) : List (E ⊕ E) :=
  .inr a :: (inside.flatMap fun e => [.inl e,.inr e]) ++ [.inl b]

theorem betweenContactHalves_chain (R : G.Reports) (contacts : Finset E)
    (a b : E) (inside : List E)
    (hi : ∀ e ∈ inside, e ∉ contacts)
    (hchain : (a :: inside ++ [b]).IsChain (G.PinnedNext R)) :
    (betweenContactHalves a b inside).IsChain (G.subdivided.PinnedNext (G.contactReports R contacts)) := by
  induction inside generalizing a with
  | nil =>
    exact List.isChain_pair.mpr (G.pinnedNext_liftReport R contacts (List.isChain_pair.mp hchain))
  | cons e l ih =>
    obtain ⟨ha,hl⟩ := List.isChain_cons_cons.mp hchain
    have hm := G.pinnedNext_midpointReport R contacts (hi e (List.mem_cons_self ..))
    have hr := ih e (fun z hz => hi z (List.mem_cons_of_mem _ hz)) hl
    exact .cons_cons (G.pinnedNext_liftReport R contacts ha) (.cons_cons hm hr)

/-- Whenever all transitions on the candidate route are reported and
there is no other contact in between, the segment is exactly one
edge of the contact graph. Both endpoint coordinates are the actual
contact midpoints, not endpoints of the original compressed arrow. -/
theorem compressed_segment_between_contacts (R : G.Reports) (contacts : Finset E)
    (hR : Nonempty (G.ReportCompletions R)) (a b : ↥contacts) (inside : List E)
    (hi : ∀ e ∈ inside, e ∉ contacts)
    (hchain : (a.val :: inside ++ [b.val]).IsChain (G.PinnedNext R)) :
    let C := G.contactCompression R contacts hR
    ∃ e, C.route e = betweenContactHalves a.val b.val inside ∧
      C.graph.tail e = some (.inr a.val) ∧ C.graph.head e = some (.inr b.val) := by
  intro C
  let W := Nonempty.intro (G.contactAssignmentEquiv R contacts (Classical.choice hR))
  have hfirst : (betweenContactHalves a.val b.val inside).head? = some (.inr a.val) := rfl
  have hlast : (betweenContactHalves a.val b.val inside).getLast? = some (.inl b.val) := by
    apply List.getLast?_eq_some_iff.mpr
    exact ⟨.inr a.val :: inside.flatMap (fun e => [.inl e,.inr e]),rfl⟩
  obtain ⟨e,he⟩ := G.subdivided.route_eq_of_pinned_chain (G.contactReports R contacts) W
    (.inr a.val) (.inl b.val) _ (G.contact_isReportStart R contacts a) (G.contact_isReportEnd R contacts b)
    (G.betweenContactHalves_chain R contacts a.val b.val inside hi hchain) hfirst hlast
  change C.route e = _ at he
  refine ⟨e,he,?_,?_⟩
  · let S := ContactCompression.starts (contacts := contacts) hR
    have hh := S.head_eq e
    rw [he,hfirst] at hh
    exact (S.tail_eq e).trans (congrArg G.subdivided.tail (Option.some.inj hh).symm)
  · let F := ContactCompression.final (contacts := contacts) hR
    have hh := F.last_eq e
    rw [he,hlast] at hh
    exact (F.head_eq e).trans (congrArg G.subdivided.head (Option.some.inj hh).symm)

/-- The two halves of an outer terminal arrow are kept in their
correct places. The outermost edge is a single half-bond. -/
theorem terminal_contact_outer_half (R : G.Reports) (contacts : Finset E)
    (hR : Nonempty (G.ReportCompletions R)) (a : ↥contacts) :
    let C := G.contactCompression R contacts hR
    (G.tail a.val = none → ∃ e, C.route e = [.inl a.val] ∧
      C.graph.tail e = none ∧ C.graph.head e = some (.inr a.val)) ∧
    (G.head a.val = none → ∃ e, C.route e = [.inr a.val] ∧
      C.graph.tail e = some (.inr a.val) ∧ C.graph.head e = none) := by
  intro C
  let A := G.contactReports R contacts
  let W := Nonempty.intro (G.contactAssignmentEquiv R contacts (Classical.choice hR))
  suffices singleton : ∀ (x : E ⊕ E), G.subdivided.IsReportStart A x →
      G.subdivided.IsReportEnd A x → ∃ e, C.route e = [x] ∧ C.graph.tail e = G.subdivided.tail x ∧
        C.graph.head e = G.subdivided.head x by
    constructor
    · intro h
      have hs : G.subdivided.IsReportStart A (.inl a.val) := by
        intro p _ he
        exact p.2.property (by rw [he,G.subdivided_tail_left,h]; rfl)
      simpa only [G.subdivided_tail_left,G.subdivided_head_left,h,Option.map_none] using
        singleton _ hs (G.contact_isReportEnd R contacts a)
    · intro h
      have he : G.subdivided.IsReportEnd A (.inr a.val) := by
        intro p _ he
        exact p.1.property (by rw [he,G.subdivided_head_right,h]; rfl)
      simpa only [G.subdivided_tail_right,G.subdivided_head_right,h,Option.map_none] using
        singleton _ (G.contact_isReportStart R contacts a) he
  intro x hs he
  obtain ⟨e,hr⟩ := G.subdivided.route_eq_of_pinned_chain A W x x [x] hs he
    (List.IsChain.singleton _) rfl rfl
  change C.route e = [x] at hr
  refine ⟨e,hr,?_,?_⟩
  · let S := ContactCompression.starts (contacts := contacts) hR
    have hh := S.head_eq e
    rw [hr] at hh
    exact (S.tail_eq e).trans (congrArg G.subdivided.tail (Option.some.inj hh).symm)
  · let F := ContactCompression.final (contacts := contacts) hR
    have hh := F.last_eq e
    rw [hr] at hh
    exact (F.head_eq e).trans (congrArg G.subdivided.head (Option.some.inj hh).symm)

theorem physicalStart_survives_subdivision (R : G.Reports) (contacts : Finset E) (a : E)
    (ha : G.IsReportStart R a) :
    G.subdivided.IsReportStart (G.contactReports R contacts) (.inl a) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    change Sum.inl q.2.val ≠ Sum.inl a
    exact fun he => ha q hq (Sum.inl.inj he)
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact Sum.inr_ne_inl

theorem physicalEnd_survives_subdivision (R : G.Reports) (contacts : Finset E) (a : E)
    (ha : G.IsReportEnd R a) :
    G.subdivided.IsReportEnd (G.contactReports R contacts) (.inr a) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    change Sum.inr q.1.val ≠ Sum.inr a
    exact fun he => ha q hq (Sum.inr.inj he)
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact Sum.inl_ne_inr

abbrev fullArrowHalves (l : List E) : List (E ⊕ E) :=
  l.flatMap fun e => [.inl e,.inr e]

private theorem fullArrowHalves_chain (R : G.Reports) (contacts : Finset E) (l : List E)
    (hn : ∀ e ∈ l, e ∉ contacts) (h : l.IsChain (G.PinnedNext R)) :
    (fullArrowHalves l).IsChain (G.subdivided.PinnedNext (G.contactReports R contacts)) := by
  induction l with
  | nil => exact List.IsChain.nil
  | cons a l ih =>
    have ha := G.pinnedNext_midpointReport R contacts (hn a (List.mem_cons_self ..))
    cases l with
    | nil => exact List.isChain_pair.mpr ha
    | cons b t =>
      have ⟨hab,hbt⟩ := List.isChain_cons_cons.mp h
      exact .cons_cons ha (.cons_cons (G.pinnedNext_liftReport R contacts hab)
        (ih (fun e he => hn e (List.mem_cons_of_mem _ he)) hbt))

/-- A complete physical interval between unpinned marked ends in
the same cell is one exact refined edge. Adjacent marks, for which
the interval consists of a single physical arrow, are included. -/
theorem compressed_segment_without_contacts (R : G.Reports) (contacts : Finset E)
    (hR : Nonempty (G.ReportCompletions R)) (l : List E) (a b : E)
    (ha : l.head? = some a) (hb : l.getLast? = some b)
    (hn : ∀ e ∈ l, e ∉ contacts) (hchain : l.IsChain (G.PinnedNext R))
    (hs : G.IsReportStart R a) (he : G.IsReportEnd R b) :
    let C := G.contactCompression R contacts hR
    ∃ e, C.route e = fullArrowHalves l ∧
      C.graph.tail e = (G.tail a).map Sum.inl ∧ C.graph.head e = (G.head b).map Sum.inl := by
  intro C
  let W := Nonempty.intro (G.contactAssignmentEquiv R contacts (Classical.choice hR))
  have hf : (fullArrowHalves l).head? = some (.inl a) := by
    cases l with
    | nil => contradiction
    | cons x t =>
      have heq : x = a := Option.some.inj ha
      subst x
      rfl
  have hl : (fullArrowHalves l).getLast? = some (.inr b) := by
    obtain ⟨t,ht⟩ := List.getLast?_eq_some_iff.mp hb
    rw [ht,List.getLast?_eq_some_iff]
    exact ⟨fullArrowHalves t ++ [.inl b],by simp [fullArrowHalves,List.append_assoc]⟩
  obtain ⟨e,her⟩ := G.subdivided.route_eq_of_pinned_chain (G.contactReports R contacts) W
    (.inl a) (.inr b) _ (G.physicalStart_survives_subdivision R contacts a hs)
    (G.physicalEnd_survives_subdivision R contacts b he)
    (G.fullArrowHalves_chain R contacts l hn hchain) hf hl
  change C.route e = _ at her
  refine ⟨e,her,?_,?_⟩
  · let S := ContactCompression.starts (contacts := contacts) hR
    have hh := S.head_eq e
    rw [her,hf] at hh
    exact (S.tail_eq e).trans (congrArg G.subdivided.tail (Option.some.inj hh).symm)
  · let F := ContactCompression.final (contacts := contacts) hR
    have hh := F.last_eq e
    rw [her,hl] at hh
    exact (F.head_eq e).trans (congrArg G.subdivided.head (Option.some.inj hh).symm)

private theorem fullArrowHalves_last (l : List E) (a : E) (h : l.getLast? = some a) :
    (fullArrowHalves l).getLast? = some (.inr a) := by
  obtain ⟨t,ht⟩ := List.getLast?_eq_some_iff.mp h
  rw [ht,List.getLast?_eq_some_iff]
  exact ⟨fullArrowHalves t ++ [.inl a],by simp [fullArrowHalves,List.append_assoc]⟩

/-- The left leg to an actual midpoint retains precisely the final
arriving half of its contact bond. It can consist of that half alone. -/
theorem compressed_leg_to_contact (R : G.Reports) (contacts : Finset E)
    (hR : Nonempty (G.ReportCompletions R)) (c : ↥contacts) (left : List E) (a : E)
    (ha : (left ++ [c.val]).head? = some a)
    (hn : ∀ e ∈ left, e ∉ contacts)
    (hc : (left ++ [c.val]).IsChain (G.PinnedNext R)) (hs : G.IsReportStart R a) :
    let C := G.contactCompression R contacts hR
    ∃ e, C.route e = fullArrowHalves left ++ [.inl c.val] ∧
      C.graph.tail e = (G.tail a).map Sum.inl ∧ C.graph.head e = some (.inr c.val) := by
  intro C
  let route := fullArrowHalves left ++ [.inl c.val]
  have hf : route.head? = some (.inl a) := by
    cases left with
    | nil => exact congrArg (Option.map Sum.inl) ha
    | cons x t =>
      have he : x = a := Option.some.inj ha
      subst x
      rfl
  have hl : route.getLast? = some (.inl c.val) :=
    List.getLast?_eq_some_iff.mpr ⟨fullArrowHalves left,rfl⟩
  have hchain : route.IsChain (G.subdivided.PinnedNext (G.contactReports R contacts)) := by
    apply (G.fullArrowHalves_chain R contacts left hn hc.left_of_append).append (List.IsChain.singleton _)
    intro x hx y hy
    have hy' : .inl c.val = y := by simpa using hy
    subst y
    cases hlast : left.getLast? with
    | none =>
      have he : left = [] := List.getLast?_eq_none_iff.mp hlast
      simp [he,fullArrowHalves] at hx
    | some b =>
      have he := fullArrowHalves_last left b hlast
      rw [he] at hx
      have hb : .inr b = x := by simpa using hx
      subst x
      exact G.pinnedNext_liftReport R contacts ((List.isChain_append.mp hc).2.2 b
        (by simp [hlast]) _ (by simp))
  let W := Nonempty.intro (G.contactAssignmentEquiv R contacts (Classical.choice hR))
  obtain ⟨e,her⟩ := G.subdivided.route_eq_of_pinned_chain (G.contactReports R contacts) W
    (.inl a) (.inl c.val) route (G.physicalStart_survives_subdivision R contacts a hs)
    (G.contact_isReportEnd R contacts c) hchain hf hl
  change C.route e = _ at her
  refine ⟨e,her,?_,?_⟩
  · let S := ContactCompression.starts (contacts := contacts) hR
    have hh := S.head_eq e
    rw [her,hf] at hh
    exact (S.tail_eq e).trans (congrArg G.subdivided.tail (Option.some.inj hh).symm)
  · let F := ContactCompression.final (contacts := contacts) hR
    have hh := F.last_eq e
    rw [her,hl] at hh
    exact (F.head_eq e).trans (congrArg G.subdivided.head (Option.some.inj hh).symm)

/-- The right leg starts on the departing half of the same physical
contact. It can consist solely of that half. -/
theorem compressed_leg_from_contact (R : G.Reports) (contacts : Finset E)
    (hR : Nonempty (G.ReportCompletions R)) (c : ↥contacts) (right : List E) (b : E)
    (hb : (c.val :: right).getLast? = some b)
    (hn : ∀ e ∈ right, e ∉ contacts)
    (hc : (c.val :: right).IsChain (G.PinnedNext R)) (he : G.IsReportEnd R b) :
    let C := G.contactCompression R contacts hR
    ∃ e, C.route e = .inr c.val :: fullArrowHalves right ∧
      C.graph.tail e = some (.inr c.val) ∧ C.graph.head e = (G.head b).map Sum.inl := by
  intro C
  let route := .inr c.val :: fullArrowHalves right
  have hf : route.head? = some (.inr c.val) := rfl
  have hl : route.getLast? = some (.inr b) := by
    cases right with
    | nil => exact congrArg (Option.map Sum.inr) hb
    | cons x t =>
      have h : (x :: t).getLast? = some b := hb
      exact fullArrowHalves_last (x :: t) b h
  have hchain : route.IsChain (G.subdivided.PinnedNext (G.contactReports R contacts)) := by
    cases right with
    | nil => exact List.IsChain.singleton _
    | cons x t =>
      obtain ⟨hx,ht⟩ := List.isChain_cons_cons.mp hc
      exact .cons_cons (G.pinnedNext_liftReport R contacts hx)
        (G.fullArrowHalves_chain R contacts (x :: t) hn ht)
  let W := Nonempty.intro (G.contactAssignmentEquiv R contacts (Classical.choice hR))
  obtain ⟨e,her⟩ := G.subdivided.route_eq_of_pinned_chain (G.contactReports R contacts) W
    (.inr c.val) (.inr b) route (G.contact_isReportStart R contacts c)
    (G.physicalEnd_survives_subdivision R contacts b he) hchain hf hl
  change C.route e = _ at her
  refine ⟨e,her,?_,?_⟩
  · let S := ContactCompression.starts (contacts := contacts) hR
    have hh := S.head_eq e
    rw [her,hf] at hh
    exact (S.tail_eq e).trans (congrArg G.subdivided.tail (Option.some.inj hh).symm)
  · let F := ContactCompression.final (contacts := contacts) hR
    have hh := F.last_eq e
    rw [her,hl] at hh
    exact (F.head_eq e).trans (congrArg G.subdivided.head (Option.some.inj hh).symm)

end LorentzMirror.Retention.ArrowGraph
