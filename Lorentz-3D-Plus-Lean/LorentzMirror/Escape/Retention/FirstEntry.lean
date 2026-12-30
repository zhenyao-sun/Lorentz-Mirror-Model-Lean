import LorentzMirror.Escape.Retention.PathMass
import LorentzMirror.Escape.Retention.PhysicalAssignments

namespace LorentzMirror.Retention

open scoped Classical

variable {E : Type*}

/-- Erase the outgoing decisions at a designated set of arrival
labels. The first encounter with that set becomes a terminal. -/
noncomputable def eraseAt (next : E → Option E) (inside : Set E) (x : E) : Option E :=
  if x ∈ inside then none else next x

theorem eraseAt_congr_outside (next other : E → Option E) (inside : Set E)
    (hout : ∀ x ∉ inside, next x = other x) : eraseAt next inside = eraseAt other inside := by
  funext x
  by_cases h : x ∈ inside <;> simp [eraseAt,h,hout]

/-- A directed path reaching the erased region has a first entry.
Its recorded prefix only uses decisions outside the region. -/
theorem exists_firstEntry {next : E → Option E} {inside : Set E} {a b : E}
    (h : Relation.ReflTransGen (fun x y => next x = some y) a b) (hb : b ∈ inside) :
    ∃ x ∈ inside, EndsAt (eraseAt next inside) a x := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨_,hb,.terminal (by simp [eraseAt,hb])⟩
  | @head a c hac hcb ih =>
    by_cases ha : a ∈ inside
    · exact ⟨a,ha,.terminal (by simp [eraseAt,ha])⟩
    · obtain ⟨x,hx,hentry⟩ := ih
      exact ⟨x,hx,.step (by simpa [eraseAt,ha] using hac) hentry⟩

theorem firstEntry_follows {next : E → Option E} {inside : Set E} {a x : E}
    (h : EndsAt (eraseAt next inside) a x) :
    Relation.ReflTransGen (fun u v => next u = some v) a x := by
  induction h with
  | terminal _ => exact .refl
  | @step a z x hn _ ih =>
    have ha : a ∉ inside := by
      intro h
      simp [eraseAt,h] at hn
    exact ih.head (by simpa [eraseAt,ha] using hn)

namespace ArrowGraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (G : ArrowGraph V E)
    (P : G.DirectedAssignment) (hP : P.Acyclic G)

/-- Distinct terminal paths visiting the erased region give distinct
first-entry labels. The returned prefix is an exterior traversal
in the erased successor system. -/
theorem firstEntry_embedding {I : Type*} (inside : Set E) (start hit : I → E)
    (hpath : ∀ i, P.Follows G (start i) (hit i))
    (hinside : ∀ i, hit i ∈ inside)
    (hdisj : Function.Injective (fun i => G.terminalOf P hP (start i))) :
    ∃ first : I ↪ inside, ∀ i, EndsAt (eraseAt (P.next G) inside) (start i) (first i).val := by
  classical
  have hex (i : I) := exists_firstEntry (hpath i) (hinside i)
  let f (i : I) : inside := ⟨(hex i).choose,(hex i).choose_spec.1⟩
  have hf (i : I) : EndsAt (eraseAt (P.next G) inside) (start i) (f i).val := (hex i).choose_spec.2
  refine ⟨⟨f,?_⟩,hf⟩
  intro i j hij
  have hei : G.terminalOf P hP (start i) = G.terminalOf P hP (f i).val :=
    (G.terminalOf_eq_iff P hP).mpr (Or.inl (firstEntry_follows (hf i)))
  have hej : G.terminalOf P hP (start j) = G.terminalOf P hP (f j).val :=
    (G.terminalOf_eq_iff P hP).mpr (Or.inl (firstEntry_follows (hf j)))
  apply hdisj
  change G.terminalOf P hP (start i) = G.terminalOf P hP (start j)
  rw [hei,hej,hij]

end ArrowGraph

namespace BoxOrientation

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
    (B : BoxOrientation region cuts)

/-- An arrival belongs to the erased interior exactly when its next
physical matching query would be there. -/
def erasedArrival (interior : Set (Site d)) : Set B.Label :=
  {a | ∃ x ∈ interior, B.graph.head a = some x}

/-- Replacing the matching field inside a designated region cannot
change the erased successor map on the physical arrows. -/
theorem eraseAt_physical_next_eq (interior : Set (Site d)) {ω ω' : Environment d}
    {P Q : B.graph.DirectedAssignment} (hP : B.Realizes ω P) (hQ : B.Realizes ω' Q)
    (hag : ∀ x ∉ interior, ω x = ω' x) :
    eraseAt (P.next B.graph) (B.erasedArrival interior) =
      eraseAt (Q.next B.graph) (B.erasedArrival interior) := by
  apply eraseAt_congr_outside
  intro a ha
  by_cases hex : B.graph.head a = none
  · rw [B.next_eq_none_iff.mpr hex,B.next_eq_none_iff.mpr hex]
  · let A : B.graph.Arrival := ⟨a,hex⟩
    have hout : (B.arrivalPort A).val.1 ∉ interior := by
      intro hx
      exact ha ⟨_,hx,B.head_arrivalPort A⟩
    have he : P.pair A = Q.pair A := by
      apply B.departurePort.injective
      apply Subtype.ext
      rw [← hP A,← hQ A]
      exact congrArg (fun m => ((B.arrivalPort A).val.1,m (B.arrivalPort A).val.2)) (hag _ hout)
    simpa [ArrowGraph.DirectedAssignment.next,hex,A] using congrArg Subtype.val he

end BoxOrientation

end LorentzMirror.Retention
