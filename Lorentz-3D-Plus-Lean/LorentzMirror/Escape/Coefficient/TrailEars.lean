import LorentzMirror.Escape.Coefficient.TrailCycles

open SimpleGraph

namespace LorentzMirror.Escape.Coefficient

variable {V : Type*} {G : SimpleGraph V}

/-- A nonempty subwalk with no repeated vertex after the first endpoint.
The endpoint may equal the first vertex, as in a simple cycle. -/
abbrev EarWalk (G : SimpleGraph V) :=
  Σ u v : V, {w : G.Walk u v // 0 < w.length ∧ w.support.tail.Nodup}

def earEdges (e : EarWalk G) : Multiset (Sym2 V) := e.2.2.val.edges

def earVertices (e : EarWalk G) : Set V := walkVertices e.2.2.val

inductive AttachedEars (G : SimpleGraph V) : Set V → List (EarWalk G) → Prop
  | nil (S : Set V) : AttachedEars G S []
  | cons {S : Set V} {e : EarWalk G} {es : List (EarWalk G)}
      (h₁ : e.1 ∈ S) (h₂ : e.2.1 ∈ S)
      (h₃ : ∀ i, 0 < i → i < e.2.2.val.length → e.2.2.val.getVert i ∉ S)
      (ht : AttachedEars G (S ∪ earVertices e) es) :
      AttachedEars G S (e :: es)

private theorem first_old {u v : V} (w : G.Walk u v) (S : Set V) (h : v ∈ S)
    (hn : 0 < w.length) :
    ∃ k, 0 < k ∧ k ≤ w.length ∧ w.getVert k ∈ S ∧
      ∀ i, 0 < i → i < k → w.getVert i ∉ S := by
  classical
  have he : ∃ k, 0 < k ∧ k ≤ w.length ∧ w.getVert k ∈ S :=
    ⟨w.length,hn,le_rfl,by simpa using h⟩
  obtain ⟨h₁,h₂,h₃⟩ := Nat.find_spec he
  exact ⟨Nat.find he,h₁,h₂,h₃,fun i hi hik hw =>
    Nat.find_min he hik ⟨hi,hik.le.trans h₂,hw⟩⟩

/-- Splitting a path or cycle at successive old vertices produces ears whose
interiors contain no old vertices. -/
theorem split_walk_into_ears {u v : V} (w : G.Walk u v) (S : Set V)
    (hu : u ∈ S) (hv : v ∈ S) (hn : w.support.tail.Nodup) :
    ∃ es : List (EarWalk G), AttachedEars G S es ∧
      (w.edges : Multiset (Sym2 V)) = (es.map earEdges).sum ∧
      S ∪ walkVertices w = es.foldl (fun T e => T ∪ earVertices e) S := by
  classical
  by_cases hl : w.length = 0
  · have hz := Walk.length_eq_zero_iff.mp hl
    cases w with
    | nil =>
      refine ⟨[], .nil _, by simp, ?_⟩
      simp only [List.foldl_nil]
      exact Set.union_eq_left.mpr fun x hx => (Walk.mem_support_nil_iff.mp hx).symm ▸ hu
    | cons h p => simp at hl
  obtain ⟨k,hk,hkw,hend,hmin⟩ := first_old w S hv (by omega)
  let p := w.take k
  let q := w.drop k
  have hp : p.length = k := by simp [p, Walk.take_length, Nat.min_eq_left hkw]
  have hq : q.length < w.length := by rw [Walk.drop_length]; omega
  have hpQ : p.support.tail.Nodup := by
    rw [Walk.support_take]
    cases he : w.support with
    | nil => simp
    | cons a l => simpa [List.Nodup, List.take_succ_cons, he] using hn.take (i := k)
  have hqQ : q.support.tail.Nodup := by
    rw [Walk.drop_support_eq_support_drop_min, Nat.min_eq_left hkw, List.tail_drop]
    cases he : w.support with
    | nil => simp
    | cons a l => simpa only [List.Nodup, List.drop_succ_cons, List.tail_cons, he] using hn.drop (i := k)
  let e : EarWalk G := ⟨u, w.getVert k, p, by omega, hpQ⟩
  obtain ⟨es,hes,heE,heV⟩ :=
    split_walk_into_ears q (S ∪ earVertices e) (Or.inl hend) (Or.inl hv) hqQ
  refine ⟨e::es, .cons hu hend ?_ hes, ?_, ?_⟩
  · intro i hi hik
    change p.getVert i ∉ S
    change i < p.length at hik
    unfold p
    rw [Walk.take_getVert, Nat.min_eq_right (by omega)]
    exact hmin i hi (by omega)
  · have ha := Walk.append_take_drop_eq w k
    change p.append q = w at ha
    rw [← ha, Walk.edges_append, ← Multiset.coe_add, heE]
    rfl
  · simp only [List.foldl_cons]
    rw [← heV]
    have he := congrArg walkVertices (Walk.append_take_drop_eq w k)
    rw [walkVertices_append] at he
    rw [← he]
    change S ∪ (walkVertices p ∪ walkVertices q) = (S ∪ walkVertices p) ∪ walkVertices q
    exact (Set.union_assoc _ _ _).symm
termination_by w.length

theorem AttachedEars.append {S : Set V} {es fs : List (EarWalk G)}
    (he : AttachedEars G S es)
    (hf : AttachedEars G (es.foldl (fun T e => T ∪ earVertices e) S) fs) :
    AttachedEars G S (es ++ fs) := by
  induction he with
  | nil => exact hf
  | cons h₁ h₂ h₃ ht ih => exact .cons h₁ h₂ h₃ (ih hf)

/-- Convert cycles in attachment order into ears in attachment order.
Both the vertex union and the edge multiset are exact. -/
theorem AttachedCycles.toEars {S : Set V} {cs : List (RootedCycle G)}
    (h : AttachedCycles G S cs) :
    ∃ es : List (EarWalk G), AttachedEars G S es ∧
      (es.map earEdges).sum = (cs.map cycleEdges).sum ∧
      es.foldl (fun T e => T ∪ earVertices e) S =
        cs.foldl (fun T c => T ∪ cycleVertices c) S := by
  induction h with
  | nil => exact ⟨[], .nil _, rfl, rfl⟩
  | cons hm ht ih =>
    rename_i S c cs
    obtain ⟨es,hes,hed,hev⟩ := split_walk_into_ears c.2.val S hm hm c.2.property.support_nodup
    obtain ⟨fs,hfs,hfd,hfv⟩ := ih
    have hw : S ∪ cycleVertices c = es.foldl (fun T e => T ∪ earVertices e) S := hev
    refine ⟨es ++ fs, hes.append (hw ▸ hfs), ?_, ?_⟩
    · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, ← hed, hfd]
      rfl
    · simp only [List.foldl_append, List.foldl_cons, ← hw, hfv]

/-- Closed-trail decomposition through the first edge, with all residual
edges organized as simple ears between previously introduced vertices. -/
theorem closedTrail_cycle_and_ears [DecidableEq V] {u : V} (w : G.Walk u u)
    (ht : w.IsCircuit) :
    ∃ c : RootedCycle G, c.2.val.edges.head? = w.edges.head? ∧
      ∃ es : List (EarWalk G), AttachedEars G (cycleVertices c) es ∧
        (w.edges : Multiset (Sym2 V)) = cycleEdges c + (es.map earEdges).sum := by
  obtain ⟨c,hc,cs,hs,he⟩ := closedTrail_attachedCycles w ht
  obtain ⟨es,hes,hed,_⟩ := hs.toEars
  exact ⟨c,hc,es,hes,by rw [hed, he]⟩

end LorentzMirror.Escape.Coefficient
