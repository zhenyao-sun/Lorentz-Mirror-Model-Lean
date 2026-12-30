import LorentzMirror.Escape.Coefficient.AxisTrailDeficit

open SimpleGraph

namespace LorentzMirror.Escape.RootLate

open Coefficient

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V]

/-- Erasing loops from an open post-seed trail preserves every edge in
the base path or in the rooted cycles attached to that path. When the
seed is not revisited, the erased path keeps the seed's outgoing edge. -/
theorem openTrail_base_keeps_first {u v : V} (w : G.Walk u v)
    (ht : w.IsTrail) (hstart : u ∉ w.support.tail) :
    w.bypass.edges.head? = w.edges.head? ∧
      ∃ cs : List (RootedCycle G), AttachedCycles G (walkVertices w.bypass) cs ∧
        (w.edges : Multiset (Sym2 V)) = (w.bypass.edges : Multiset (Sym2 V)) + (cs.map cycleEdges).sum := by
  refine ⟨?_,bypass_attachedCycles w ht⟩
  cases w with
  | nil => rfl
  | cons hab p =>
    rw [Walk.bypass,dif_neg]
    · rfl
    · intro he
      exact hstart (p.support_bypass_subset_support he)

/-- For the first hit of a previously known vertex, loop erasure
decomposes the intervening trail into ears with old endpoints. This
records the complete edge multiset, so no trial axis is lost. -/
theorem oldEndpointTrail_ears {u v : V} (w : G.Walk u v) (S : Set V)
    (hu : u ∈ S) (hv : v ∈ S) (ht : w.IsTrail) :
    ∃ es : List (EarWalk G), AttachedEars G S es ∧
      (w.edges : Multiset (Sym2 V)) = (es.map earEdges).sum := by
  obtain ⟨base,hbase,hedge,hvisit⟩ :=
    split_walk_into_ears w.bypass S hu hv w.bypass_isPath.support_nodup.tail
  obtain ⟨cs,hcs,hcycles⟩ := bypass_attachedCycles w ht
  have hcs' : AttachedCycles G (base.foldl (fun T e => T ∪ earVertices e) S) cs :=
    hcs.mono (fun z hz => hvisit ▸ Or.inr hz)
  obtain ⟨es,hes,heds,_⟩ := hcs'.toEars
  exact ⟨base ++ es,hbase.append hes,by rw [List.map_append,List.sum_append,← hedge,heds,hcycles]⟩


/-- Loop erasure for an open post-seed trail supplies a designated
first-edge base and an exact attachment-order ear partition. -/
theorem openOldTrail_base_and_ears {u v : V} (w : G.Walk u v) (ht : w.IsTrail)
    (huv : u ≠ v) (hstart : u ∉ w.support.tail) :
    ∃ base : EarWalk G,
      base.1 = u ∧ base.2.1 = v ∧ base.1 ∉ base.2.2.val.support.tail ∧
        base.2.2.val.edges.head? = w.edges.head? ∧
        ∃ es : List (EarWalk G), AttachedEars G (earVertices base) es ∧
          (w.edges : Multiset (Sym2 V)) = earEdges base + (es.map earEdges).sum := by
  have hn : 0 < w.bypass.length := by
    have hnil : ¬w.bypass.Nil := by
      intro hn
      exact huv hn.eq
    exact Nat.pos_of_ne_zero fun hz => hnil (Walk.length_eq_zero_iff.mp hz)
  let base : EarWalk G := ⟨u,v,w.bypass,hn,w.bypass_isPath.support_nodup.tail⟩
  obtain ⟨hfirst,cs,hattach,hedge⟩ := openTrail_base_keeps_first w ht hstart
  obtain ⟨es,hes,hee,_⟩ := hattach.toEars
  have hnot : u ∉ w.bypass.support.tail := by
    have hn := w.bypass_isPath.support_nodup
    rw [← w.bypass.cons_tail_support] at hn
    exact (List.nodup_cons.mp hn).1
  exact ⟨base,rfl,rfl,hnot,hfirst,es,hes,by rw [hee]; exact hedge⟩


/-- Enlarging the initial old set preserves the attachment order when
the extra sites are absent from every ear interior. -/
theorem attachedEars_add_old {S A : Set V} {es : List (EarWalk G)}
    (h : AttachedEars G S es)
    (havoid : ∀ e ∈ es, ∀ i, 0 < i → i < e.2.2.val.length →
      e.2.2.val.getVert i ∈ A → e.2.2.val.getVert i ∈ S) :
    AttachedEars G (A ∪ S) es := by
  induction h with
  | nil => exact .nil _
  | @cons S e es h₁ h₂ h₃ htail ih =>
    refine .cons (Or.inr h₁) (Or.inr h₂) ?_ ?_
    · intro i hi hil hv
      apply h₃ i hi hil
      exact hv.elim (havoid e (by simp) i hi hil) id
    · rw [Set.union_assoc]
      apply ih
      intro f hf i hi hil hv
      exact Or.inl (havoid f (List.mem_cons_of_mem _ hf) i hi hil hv)

end LorentzMirror.Escape.RootLate
