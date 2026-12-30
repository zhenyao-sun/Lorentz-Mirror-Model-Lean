import LorentzMirror.Escape.Retention.CompressTransition
import LorentzMirror.Escape.Retention.Splice

namespace LorentzMirror.Retention.ArrowGraph

open scoped Classical

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (G : ArrowGraph V E)
  (s : G.Arrival) (e : G.Departure) (hne : s.val ≠ e.val)
  (he : G.tail e.val = G.head s.val)

abbrev Source := {a : E // G.tail a = none}
abbrev Sink := {a : E // G.head a = none}

def contractLabel (a : E) : {a : E // a ≠ e.val} :=
  if ha : a = e.val then ⟨s.val,hne⟩ else ⟨a,ha⟩

theorem contractLabel_of_ne {a : E} (h : a ≠ e.val) :
    G.contractLabel s e hne a = ⟨a,h⟩ := by simp [contractLabel,h]

/-- Boundary arrivals are unchanged by contracting a revealed transition. -/
def compressionSource : G.Source ≃ (G.compressGraph s e).Source where
  toFun a := ⟨⟨a.val,fun h => e.property (h ▸ a.property)⟩,a.property⟩
  invFun a := ⟨a.val.val,a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Boundary exits survive under the representative label of their route. -/
noncomputable def compressionSink : G.Sink ≃ (G.compressGraph s e).Sink where
  toFun a := ⟨G.contractLabel s e hne a.val,by
    by_cases h : a.val = e.val
    · have he' : G.head e.val = none := h ▸ a.property
      simp [contractLabel,h,compressGraph,he']
    · have hs : a.val ≠ s.val := fun h => s.property (h ▸ a.property)
      simp [contractLabel,h,compressGraph,hs,a.property]⟩
  invFun a :=
    if h : a.val.val = s.val then
      ⟨e.val,by simpa [compressGraph,h] using a.property⟩
    else ⟨a.val.val,by simpa [compressGraph,h] using a.property⟩
  left_inv a := by
    apply Subtype.ext
    by_cases h : a.val = e.val
    · simp [contractLabel,h]
    · have hs : a.val ≠ s.val := fun h => s.property (h ▸ a.property)
      simp [contractLabel,h,hs]
  right_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    by_cases h : a.val.val = s.val
    · simp [contractLabel,h]
    · simp [contractLabel,h,a.val.property]

theorem compression_endsAt_forward (P : {P : G.DirectedAssignment // P.pair s = e})
    {a b : E} (hab : EndsAt (P.val.next G) a b) :
    EndsAt (((G.compressAssignmentEquiv s e hne he) P).next (G.compressGraph s e))
      (G.contractLabel s e hne a) (G.contractLabel s e hne b) := by
  let H := G.compressGraph s e
  let Q := (G.compressAssignmentEquiv s e hne he) P
  have hs : P.val.next G s.val = some e.val := by simp [DirectedAssignment.next,s.property,P.property]
  have hp (a : E) (h : P.val.next G a = some e.val) : a = s.val := by
    unfold DirectedAssignment.next at h
    split at h
    · contradiction
    · exact congrArg Subtype.val (P.val.pair.injective
        ((Subtype.ext (Option.some.inj h)).trans P.property.symm))
  have hne_in : P.val.next G e.val ≠ some e.val := fun h => hne (hp _ h).symm
  induction hab with
  | @terminal a ha =>
    apply EndsAt.terminal
    rw [G.compressAssignment_next s e hne he P]
    by_cases hae : a = e.val
    · subst a
      change contractArrow (P.val.next G) e.val (G.contractLabel s e hne e.val) = none
      have heq : G.contractLabel s e hne e.val = ⟨s.val,hne⟩ := by simp [contractLabel]
      rw [heq]
      change (if P.val.next G s.val = some e.val then _ else _) = _
      rw [ite_eq_left hs,ha]
      rfl
    · have heq := G.contractLabel_of_ne s e hne hae
      rw [heq]
      simp [contractArrow,ha,keepArrow]
  | @step a c b hac hcb ih =>
    by_cases hce : c = e.val
    · subst c
      have hsa := hp _ hac
      have hh : G.contractLabel s e hne a = G.contractLabel s e hne e.val := by
        rw [hsa]
        simp [contractLabel,hne]
      rwa [hh]
    · apply EndsAt.step _ ih
      rw [G.compressAssignment_next s e hne he P]
      by_cases hae : a = e.val
      · subst a
        have heq : G.contractLabel s e hne e.val = ⟨s.val,hne⟩ := by simp [contractLabel]
        rw [heq]
        change (if P.val.next G s.val = some e.val then _ else _) = _
        rw [ite_eq_left hs,hac,keepArrow_some hce,G.contractLabel_of_ne s e hne hce]
      · rw [G.contractLabel_of_ne s e hne hae]
        simp only [contractArrow,hac,show some c ≠ some e.val from fun h => hce (Option.some.inj h),
          if_false,keepArrow_some hce,G.contractLabel_of_ne s e hne hce]

private theorem endsAt_head_none (P : G.DirectedAssignment) {a b : E}
    (h : EndsAt (P.next G) a b) : G.head b = none := by
  induction h with
  | terminal h =>
    unfold DirectedAssignment.next at h
    split at h
    · assumption
    · contradiction
  | step _ _ ih => exact ih

/-- The bijection on assignments preserves the actual matching of
boundary sources to boundary sinks. -/
theorem compression_endsAt_iff (P : {P : G.DirectedAssignment // P.pair s = e ∧ P.Acyclic G})
    (a : G.Source) (b : G.Sink) :
    EndsAt (((G.compressAcyclicEquiv s e hne he) P).val.next (G.compressGraph s e))
      (G.compressionSource s e a).val (G.compressionSink s e hne b).val ↔
      EndsAt (P.val.next G) a.val b.val := by
  have ha : a.val ≠ e.val := fun h => e.property (h ▸ a.property)
  have hsource : G.contractLabel s e hne a.val = (G.compressionSource s e a).val :=
    G.contractLabel_of_ne s e hne ha
  have liftEnd (b : G.Sink) (h : EndsAt (P.val.next G) a.val b.val) :
      EndsAt (((G.compressAcyclicEquiv s e hne he) P).val.next (G.compressGraph s e))
        (G.compressionSource s e a).val (G.compressionSink s e hne b).val := by
    have h' := G.compression_endsAt_forward s e hne he ⟨P.val,P.property.1⟩ h
    rwa [hsource] at h'
  refine ⟨fun h => ?_,liftEnd b⟩
  obtain ⟨c,hc⟩ := EndsAt.exists_of_reachesSink (P.property.2 a.val)
  let c' : G.Sink := ⟨c,G.endsAt_head_none P.val hc⟩
  have hh := (liftEnd c' hc).unique h
  have hv := (G.compressionSink s e hne).injective (Subtype.ext hh)
  exact hv ▸ hc


/-- The representative of a sink records its original terminal arrow as
the final step of the elementary expansion. -/
theorem compressionSink_expand_final (b : G.Sink) :
    (if (G.compressionSink s e hne b).val.val = s.val then e.val
      else (G.compressionSink s e hne b).val.val) = b.val := by
  by_cases hb : b.val = e.val
  · simp [compressionSink, contractLabel, hb]
  · have hs : b.val ≠ s.val := fun h => s.property (h ▸ b.property)
    simp [compressionSink, contractLabel, hb, hs]

end LorentzMirror.Retention.ArrowGraph
