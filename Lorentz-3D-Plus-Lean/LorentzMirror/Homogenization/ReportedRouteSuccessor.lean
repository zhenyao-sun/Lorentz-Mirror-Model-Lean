import LorentzMirror.Escape.Retention.CompressReports

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention

private theorem no_step_into_pinned_departure {V E : Type*} [DecidableEq V]
    (G : ArrowGraph V E) (s : G.Arrival) (e : G.Departure)
    (P : G.DirectedAssignment) (hp : P.pair s = e) {a : E} (ha : a ≠ s.val) :
    P.next G a ≠ some e.val := by
  intro h
  unfold ArrowGraph.DirectedAssignment.next at h
  split at h
  · cases h
  · have he : P.pair _ = e := Subtype.ext (Option.some.inj h)
    exact ha (congrArg Subtype.val (P.pair.injective (he.trans hp.symm)))

private theorem map_keepArrow {E : Type*} [DecidableEq E] (e : E) (a : Option E)
    (ha : a ≠ some e) : (keepArrow e a).map Subtype.val = a := by
  cases a with
  | none => rfl
  | some a =>
    rw [keepArrow_some (fun he => ha (congrArg some he))]
    rfl

/-- The original successor at the end of a once-contracted arrow is
exactly its compressed successor, with the retained label read back. -/
private theorem compressedStep_originalNext {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : ArrowGraph V E) (s : G.Arrival) (e : G.Departure)
    (hne : s.val ≠ e.val) (he : G.tail e.val = G.head s.val)
    (P : {P : G.DirectedAssignment // P.pair s = e}) (a : {a : E // a ≠ e.val}) :
    (Option.map Subtype.val ((G.compressAssignmentEquiv s e hne he P).next (G.compressGraph s e) a)) =
      P.val.next G (if a.val = s.val then e.val else a.val) := by
  rw [G.compressAssignment_next]
  by_cases h : a.val = s.val
  · have hnext : P.val.next G a.val = some e.val := by
      rw [h,ArrowGraph.DirectedAssignment.next,dite_eq_right s.property,P.property]
    rw [contractArrow,ite_eq_left hnext,ite_eq_left h]
    exact map_keepArrow _ _ (no_step_into_pinned_departure G s e P.val P.property hne.symm)
  · have hnext := no_step_into_pinned_departure G s e P.val P.property h
    rw [contractArrow,ite_eq_right hnext,ite_eq_right h]
    exact map_keepArrow _ _ hnext

private theorem expandedRoute_head {E : Type*} [DecidableEq E] (s e : E)
    (xs : List {a : E // a ≠ e}) :
    (xs.flatMap (fun a => if a.val = s then [s,e] else [a.val])).head? =
      xs.head?.map Subtype.val := by
  cases xs with
  | nil => rfl
  | cons a as =>
    by_cases h : a.val = s <;> simp [h]

private theorem expandedRoute_last {E : Type*} [DecidableEq E] (s e : E)
    (xs : List {a : E // a ≠ e}) :
    (xs.flatMap (fun a => if a.val = s then [s,e] else [a.val])).getLast? =
      xs.getLast?.map (fun a => if a.val = s then e else a.val) := by
  cases h : xs.getLast? with
  | none =>
    have hx : xs = [] := List.getLast?_eq_none_iff.mp h
    simp [hx]
  | some a =>
    obtain ⟨ys,hys⟩ := List.getLast?_eq_some_iff.mp h
    rw [hys, List.flatMap_append,List.flatMap_singleton]
    by_cases h' : a.val = s <;> simp [h']

private theorem option_map_bind' {A B C : Type*} (x : Option A)
    (f : A → Option B) (g : B → C) :
    (x.bind f).map g = x.bind (fun a => (f a).map g) :=
  Option.map_bind

/-- Compressing all physical reports preserves each unreported transition:
the successor of the last physical label on one route is exactly the
first physical label on the next compressed route. -/
theorem reportCompression_route_successor {V : Type v} {E : Type u}
    [DecidableEq V] [DecidableEq E] [Finite E] (G : ArrowGraph V E)
    (R : G.Reports) (hW : Nonempty (G.ReportCompletions R)) :
    let C := G.compressReports R hW
    ∀ (P : G.ReportCompletions R) (a : C.Label),
      (C.route a).getLast?.bind (P.val.next G) =
        ((C.completions P).val.next C.graph a).bind (fun b => (C.route b).head?) :=
  by
    let motive (E : Type u) (de : DecidableEq E) (fe : Finite E)
        (G : ArrowGraph V E) (R : G.Reports) (hW : Nonempty (G.ReportCompletions R)) :=
      let C := @ArrowGraph.compressReports V _ E de fe G R hW
      ∀ (P : G.ReportCompletions R) (a : C.Label),
        (C.route a).getLast?.bind (P.val.next G) =
          ((C.completions P).val.next C.graph a).bind (fun b => (C.route b).head?)
    exact ArrowGraph.compressReports.induct motive
      (by
        intro E de fe G hW _
        dsimp only [motive]
        rw [ArrowGraph.compressReports]
        intro P a
        change P.val.next G a = (P.val.next G a).bind some
        cases P.val.next G a <;> rfl)
      (by
        intro E de fe G s e R hW W hp hne he H R' _ ih _
        dsimp only [motive] at ih ⊢
        rw [ArrowGraph.compressReports]
        intro P a
        dsimp only
        simp only [Equiv.trans_apply,expandedRoute_last,expandedRoute_head]
        rw [← option_map_bind']
        rw [← ih]
        rw [Option.bind_map,option_map_bind']
        congr 1
        funext last
        have hp' : P.val.pair s = e := P.property.2 (s,e) (List.mem_cons_self ..)
        exact (compressedStep_originalNext G s e hne he ⟨P.val,hp'⟩ last).symm)
      E inferInstance inferInstance G R hW

/-- Expanding any chronological compressed path produces a chronological
path of elementary arrows under the very same reported assignment. -/
theorem reportCompression_expanded_chain {V : Type v} {E : Type u}
    [DecidableEq V] [DecidableEq E] [Finite E] (G : ArrowGraph V E)
    (R : G.Reports) (hW : Nonempty (G.ReportCompletions R))
    (P : G.ReportCompletions R)
    (xs : List (G.compressReports R hW).Label) :
    let C := G.compressReports R hW
    xs.IsChain (fun a b => (C.completions P).val.next C.graph a = some b) →
    (xs.flatMap C.route).IsChain (fun a b => P.val.next G a = some b) := by
  let C := G.compressReports R hW
  let S := G.compressReports_routeStarts R hW
  have he (a : C.Label) : (C.route a).IsChain (fun x y => P.val.next G x = some y) := by
    apply (G.compressReports_route_chain R hW a).imp
    rintro _ _ ⟨p, hp, rfl, rfl⟩
    rw [ArrowGraph.DirectedAssignment.next, dite_eq_right p.1.property, P.property.2 p hp]
  change xs.IsChain (fun a b => (C.completions P).val.next C.graph a = some b) →
    (xs.flatMap C.route).IsChain (fun a b => P.val.next G a = some b)
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro hc
    rw [List.flatMap_cons]
    apply (he a).append (ih hc.tail)
    intro x hx y hy
    cases xs with
    | nil => simp at hy
    | cons b bs =>
      have hb : (C.completions P).val.next C.graph a = some b :=
        hc.rel_head? (by simp : b ∈ (b :: bs).head?)
      have hh : ((b :: bs).flatMap C.route).head? = (C.route b).head? := by
        have hS : (C.route b).head? = some (S.equiv b).val := S.head_eq b
        rw [List.head?_flatMap, List.findSome?_cons, hS]
      have hnext := reportCompression_route_successor G R hW P a
      change (C.route a).getLast?.bind (P.val.next G) =
        ((C.completions P).val.next C.graph a).bind (fun b => (C.route b).head?) at hnext
      rw [hh] at hy
      rw [Option.mem_def.mp hx, hb, Option.bind_some, Option.bind_some] at hnext
      exact hnext.trans (Option.mem_def.mp hy)

end LorentzMirror.Homogenization
