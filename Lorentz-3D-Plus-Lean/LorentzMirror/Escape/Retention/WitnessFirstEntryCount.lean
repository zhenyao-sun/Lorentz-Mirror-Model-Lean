import LorentzMirror.Escape.Retention.FirstEntry
import LorentzMirror.Escape.Retention.CompressedTerminals

namespace LorentzMirror.Retention.ArrowGraph

open scoped Classical BigOperators

variable {V E I : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
  (G : ArrowGraph V E) (P : G.DirectedAssignment) (hP : P.Acyclic G)

/-- Each arrow in a finite acyclic matching assignment is reached from
a source. Maximizing the remaining path length among all predecessors
identifies a starting arrow with no predecessor. -/
theorem source_follows_of_acyclic (hA : P.Acyclic G) (e : E) :
    ∃ a : G.Source, P.Follows G a.val e := by
  let S := Finset.univ.filter fun a => P.Follows G a e
  have hS : S.Nonempty := ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,.refl⟩⟩
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image S
    (fun a => Nat.find (hA a)) hS
  have haf := (Finset.mem_filter.mp ha).2
  have hsource : G.tail a = none := by
    by_contra hn
    let b : G.Departure := ⟨a,hn⟩
    let z := P.pair.symm b
    have hnxt : P.next G z.val = some a := by
      simp [DirectedAssignment.next,z.property,z,b]
    have hza : P.Follows G z.val e := haf.head hnxt
    have hle := hmax z.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hza⟩)
    exact (sinkHeight_lt hA hnxt).not_ge hle
  exact ⟨⟨a,hsource⟩,haf⟩

variable [Fintype I]

/-- For every nonzero loaded path, there is a distinct first-entry
arrival with a source-to-arrival prefix that uses only exterior
decisions. This is an embedding indexed by the actual loaded sinks. -/
theorem loadedPaths_firstEntry_embedding (inside : Set E) (load : I → E)
    (w : I → ℝ) (hinside : ∀ i, load i ∈ inside) :
    let sinks := Finset.univ.filter fun z => G.terminalPathMass P hP load w z ≠ 0
    ∃ source : sinks → G.Source, ∃ first : sinks ↪ inside,
      ∀ z, EndsAt (eraseAt (P.next G) inside) (source z).val (first z).val := by
  classical
  let sinks := Finset.univ.filter fun z => G.terminalPathMass P hP load w z ≠ 0
  have hload (z : sinks) : ∃ i, G.terminalOf P hP (load i) = z.val := by
    by_contra! he
    exact (Finset.mem_filter.mp z.property).2 (by simp [terminalPathMass,he])
  let hit (z : sinks) := load (hload z).choose
  have hh (z : sinks) : G.terminalOf P hP (hit z) = z.val := (hload z).choose_spec
  let start (z : sinks) := (G.source_follows_of_acyclic P hP (hit z)).choose
  have hs (z : sinks) : P.Follows G (start z).val (hit z) :=
    (G.source_follows_of_acyclic P hP (hit z)).choose_spec
  have ht (z : sinks) : G.terminalOf P hP (start z).val = z.val :=
    ((G.terminalOf_eq_iff P hP).mpr (Or.inl (hs z))).trans (hh z)
  obtain ⟨first,hfirst⟩ := G.firstEntry_embedding P hP inside (fun z => (start z).val) hit
    hs (fun _ => hinside _) (fun a b he => Subtype.ext ((ht a).symm.trans (he.trans (ht b))))
  exact ⟨start,first,hfirst⟩

end LorentzMirror.Retention.ArrowGraph
