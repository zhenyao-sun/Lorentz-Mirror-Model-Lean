import LorentzMirror.Escape.Retention.PhysicalAssignments
import LorentzMirror.Escape.Retention.Splice

namespace LorentzMirror.Retention.BoxOrientation

open scoped Classical

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) {ω : Environment d} {P : B.graph.DirectedAssignment}

private theorem travel_kept_of_outward_and_next {a b : B.Label}
    (ho : ∃ v : B.Out, a = Sum.inl v) (hn : P.next B.graph a = some b) :
    physicalBond (B.travel a) ∈ keptBonds region cuts := by
  obtain ⟨v,rfl⟩ := ho
  by_contra h
  have he := (B.next_eq_none_iff (P := P)).mpr (B.head_eq_none_iff.mpr ⟨v,rfl,h⟩)
  rw [he] at hn
  contradiction

private theorem end_next_none {a b : B.Label} (h : EndsAt (P.next B.graph) a b) :
    P.next B.graph b = none := by
  induction h with
  | terminal he => exact he
  | step _ _ ih => exact ih

/-- An assignment path has the identical sequence of physical travel
directions until its outgoing terminal, without further matching queries
at that terminal. -/
theorem endsAt_physical {a b : B.Label} (h : B.Realizes ω P)
    (hab : EndsAt (P.next B.graph) a b) :
    ∃ n, stateAt ω (B.travel a) n = B.travel b ∧
      (∀ k < n, 0 < k → physicalBond (stateAt ω (B.travel a) k) ∈ keptBonds region cuts) ∧
      physicalBond (B.travel b) ∉ keptBonds region cuts ∧
      (n = 0 ↔ a = b) := by
  induction hab with
  | @terminal a ha =>
    obtain ⟨o, rfl, hout⟩ := B.head_eq_none_iff.mp (B.next_eq_none_iff.mp ha)
    exact ⟨0,rfl,fun k hk => (Nat.not_lt_zero k hk).elim,hout,iff_of_true rfl rfl⟩
  | @step a c b hac hcb ih =>
    obtain ⟨n, hn, hint, hout, hzero⟩ := ih
    have hc : B.travel c = step ω (B.travel a) := B.next_travel h hac
    have hpos : a ≠ b := by
      intro he
      subst b
      have hb := B.end_next_none hcb
      rw [hb] at hac
      contradiction
    refine ⟨1+n, ?_, ?_, hout, iff_of_false (by omega) hpos⟩
    · rw [stateAt_add, show stateAt ω (B.travel a) 1 = step ω (B.travel a) from rfl, ← hc]
      exact hn
    · intro k hk hk0
      have hk' : k = 1 + (k-1) := by omega
      rw [hk', stateAt_add, show stateAt ω (B.travel a) 1 = step ω (B.travel a) from rfl, ← hc]
      by_cases h1 : k = 1
      · have hcne : c ≠ b := by
          intro he
          have := hzero.mpr he
          omega
        have hcb' : ∃ d, P.next B.graph c = some d := by
          cases hcb with
          | terminal _ => exact (hcne rfl).elim
          | step ht _ => exact ⟨_,ht⟩
        obtain ⟨d,hd⟩ := hcb'
        simpa only [h1, Nat.sub_self, stateAt_zero] using
          B.travel_kept_of_outward_and_next (B.next_is_out hac) hd
      · exact hint (k-1) (by omega) (by omega)

def entryTerminal (a : B.Entry) : BoxTerminal region cuts :=
  ⟨⟨B.travel (.inr a),by simpa [travel] using a.property⟩,by
    simpa [travel, reverseState_reverseState] using a.val.property.1⟩

def exitTerminal (b : B.Out) (hb : physicalBond b.val ∉ keptBonds region cuts) :
    BoxTerminal region cuts :=
  ⟨⟨reverseState b.val, by simpa using hb⟩,by simpa using b.property.1⟩

theorem boxPartner_eq_of_endsAt (a : B.Entry) (b : B.Out)
    (hb : physicalBond b.val ∉ keptBonds region cuts)
    (h : B.Realizes ω P) (hab : EndsAt (P.next B.graph) (.inr a) (.inl b)) :
    boxPartner ω (B.entryTerminal a) = B.exitTerminal b hb := by
  obtain ⟨n, hn, hint, hout, hpos⟩ := B.endsAt_physical h hab
  have T : TerminalTraversal ω (keptBonds region cuts) (B.travel (.inr a)) n :=
    ⟨(B.entryTerminal a).val.property,
      Nat.pos_of_ne_zero (fun hz => by cases hpos.mp hz),
      hn.symm ▸ hout,fun k hk hkn => hint k hkn hk⟩
  let hf := keptBonds_finite region cuts
  have hlen := (terminalLength_spec ω hf (B.entryTerminal a).val).length_unique T
  apply Subtype.ext
  apply Subtype.ext
  change reverseState (stateAt ω (B.travel (.inr a)) (terminalLength ω hf (B.entryTerminal a).val)) =
    reverseState b.val
  rw [hlen, hn]
  rfl

/-- The labelled terminal connection in an acyclic assignment is exactly
the physical box partner of the assigned incoming half-bond. -/
theorem endsAt_iff_boxPartner (a : B.Entry) (b : B.Out)
    (hb : physicalBond b.val ∉ keptBonds region cuts)
    (h : B.Realizes ω P) (hP : P.Acyclic B.graph) :
    EndsAt (P.next B.graph) (.inr a) (.inl b) ↔
      boxPartner ω (B.entryTerminal a) = B.exitTerminal b hb := by
  refine ⟨B.boxPartner_eq_of_endsAt a b hb h, ?_⟩
  intro hbox
  obtain ⟨t,ht⟩ := EndsAt.exists_of_reachesSink (hP (.inr a))
  have hexit := B.end_next_none ht
  obtain ⟨v,rfl,hv⟩ := B.head_eq_none_iff.mp (B.next_eq_none_iff.mp hexit)
  have heq := (B.boxPartner_eq_of_endsAt a v hv h ht).symm.trans hbox
  have hvb : v = b := by
    apply Subtype.ext
    have h := congrArg (fun t : BoxTerminal region cuts => reverseState t.val.val) heq
    simpa [exitTerminal] using h
  subst v
  exact ht

end LorentzMirror.Retention.BoxOrientation
