import LorentzMirror.Escape.Retention.WitnessFirstEntryCount
import LorentzMirror.Escape.Retention.CompressReports

namespace LorentzMirror.Retention.ArrowGraph

open scoped Classical BigOperators

variable {V E I : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
  (G : ArrowGraph V E) {R : G.Reports} (C : G.ReportCompression R)

private theorem follows_of_pinned_route (P : G.ReportCompletions R)
    {x a : E} {xs : List E} (hchain : (x::xs).IsChain (G.PinnedNext R))
    (hx : a ∈ x::xs) : P.val.Follows G x a := by
  induction xs generalizing x with
  | nil =>
      have he : a = x := by simpa using hx
      exact he ▸ .refl
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hm
      · exact .refl
      obtain ⟨p,hp,rfl,rfl⟩ := (List.isChain_cons_cons.mp hchain).1
      have hn : P.val.next G p.1.val = some p.2.val := by
        simp [DirectedAssignment.next,p.1.property,P.property.2 p hp]
      exact (ih (List.isChain_cons_cons.mp hchain).2 hm).head hn

variable {G C}

/-- A reported original arrow contained in a compressed route has a
terminal whose contracted label is the terminal of that route. -/
theorem RouteContraction.terminalOf_of_route_mem (F : G.RouteContraction C)
    (hchain : ∀ r, (C.route r).IsChain (G.PinnedNext R))
    (P : G.ReportCompletions R) {r : C.Label} {a : E} (ha : a ∈ C.route r) :
    F.label (G.terminalOf P.val P.property.1 a) =
      C.graph.terminalOf (C.completions P).val (C.completions P).property r := by
  cases hr : C.route r with
  | nil => simp [hr] at ha
  | cons x xs =>
      have hhead : F.label x = r := F.head_contracts r x (by simp [hr])
      have hf : P.val.Follows G x a := by
        apply G.follows_of_pinned_route P ?_ (by simpa [hr] using ha)
        simpa [hr] using hchain r
      have ht : G.terminalOf P.val P.property.1 x = G.terminalOf P.val P.property.1 a :=
        (G.terminalOf_eq_iff P.val P.property.1).mpr (Or.inl hf)
      have he := F.endsAt P (G.terminalOf_spec P.val P.property.1 x)
      rw [hhead,ht] at he
      exact he.unique (C.graph.terminalOf_spec _ _ _)

/-- A nonzero terminal load on a compressed route witnessing a visit
to the erased region gives a physical first entry. Distinct compressed
sinks give distinct original first-entry labels. -/
theorem RouteContraction.loadedPaths_firstEntry (F : G.RouteContraction C)
    (hchain : ∀ r, (C.route r).IsChain (G.PinnedNext R))
    (P : G.ReportCompletions R) [Fintype I]
    (inside : Set E) (load : I → C.Label) (hit : I → E) (w : I → ℝ)
    (hroute : ∀ i, hit i ∈ C.route (load i))
    (hinside : ∀ i, hit i ∈ inside) :
    let Q := C.completions P
    let sinks := Finset.univ.filter fun z => C.graph.terminalPathMass Q.val Q.property load w z ≠ 0
    ∃ source : sinks → G.Source, ∃ first : sinks ↪ inside,
      ∀ z, EndsAt (eraseAt (P.val.next G) inside) (source z).val (first z).val := by
  classical
  intro Q sinks
  have hload (z : sinks) : ∃ i, C.graph.terminalOf Q.val Q.property (load i) = z.val := by
    by_contra! he
    exact (Finset.mem_filter.mp z.property).2 (by simp [terminalPathMass,he])
  let target (z : sinks) := hit (hload z).choose
  have hz (z : sinks) : F.label (G.terminalOf P.val P.property.1 (target z)) = z.val :=
    (F.terminalOf_of_route_mem hchain P (hroute (hload z).choose)).trans (hload z).choose_spec
  let start (z : sinks) := (G.source_follows_of_acyclic P.val P.property.1 (target z)).choose
  have hstart (z : sinks) : P.val.Follows G (start z).val (target z) :=
    (G.source_follows_of_acyclic P.val P.property.1 (target z)).choose_spec
  have hterm (z : sinks) :
      F.label (G.terminalOf P.val P.property.1 (start z).val) = z.val := by
    rw [(G.terminalOf_eq_iff P.val P.property.1).mpr (Or.inl (hstart z))]
    exact hz z
  obtain ⟨first,hfirst⟩ :=
    G.firstEntry_embedding P.val P.property.1 inside (fun z => (start z).val) target
      hstart (fun z => hinside (hload z).choose)
      (fun a b he => Subtype.ext ((hterm a).symm.trans ((congrArg F.label he).trans (hterm b))))
  exact ⟨start,first,hfirst⟩

end LorentzMirror.Retention.ArrowGraph
