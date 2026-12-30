import LorentzMirror.Moments.PathChronology
import LorentzMirror.Escape.Retention.DirectedAssignment

open scoped BigOperators

namespace LorentzMirror.Moments

namespace DirectedNetwork

variable {I T E : Type*}

def interiorOption : I ⊕ T → Option I := Sum.elim some (fun _ => none)

/-- Forget terminal names for the combinatorial assignment calculation only.
The full directed graph continues to carry them for endpoint payoffs. -/
def arrowGraph (G : DirectedNetwork I T E) : Retention.ArrowGraph I E where
  tail e := interiorOption (G.tail e)
  head e := interiorOption (G.head e)

theorem exists_interior_of_option_ne {z : I ⊕ T} (h : interiorOption z ≠ none) :
    ∃ x, z = .inl x := by
  cases z with
  | inl x => exact ⟨x, rfl⟩
  | inr t => exact (h rfl).elim

end DirectedNetwork

namespace CutVolume

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))
variable (s : V.PathSigns ω)

noncomputable abbrev physicalGraph :=
  (V.directed ω core (V.orientationFromSigns ω core s)).arrowGraph

private theorem incoming_has_interior (a : (V.physicalGraph ω core s).Arrival) :
    ∃ x, V.activeTail ω core (V.reverseJump ω core a.val.val) = .inl x :=
  DirectedNetwork.exists_interior_of_option_ne a.property

private theorem outgoing_has_interior (a : (V.physicalGraph ω core s).Departure) :
    ∃ x, V.activeTail ω core a.val.val = .inl x :=
  DirectedNetwork.exists_interior_of_option_ne a.property

private noncomputable def physicalFollowing (a : (V.physicalGraph ω core s).Arrival) :
    (V.physicalGraph ω core s).Departure := by
  let x := (V.incoming_has_interior ω core s a).choose
  have hx := (V.incoming_has_interior ω core s a).choose_spec
  let a' : {e : V.Arrow ω core (V.orientationFromSigns ω core s) //
    V.activeTail ω core (V.reverseJump ω core e.val) = .inl x} := ⟨a.val, hx⟩
  let b := (V.outgoingIncomingEquiv ω core s x).symm a'
  exact ⟨b.val, by
    change DirectedNetwork.interiorOption (V.activeTail ω core b.val.val) ≠ none
    rw [b.property]
    exact Option.some_ne_none _⟩

private noncomputable def physicalPreceding (b : (V.physicalGraph ω core s).Departure) :
    (V.physicalGraph ω core s).Arrival := by
  let x := (V.outgoing_has_interior ω core s b).choose
  have hx := (V.outgoing_has_interior ω core s b).choose_spec
  let b' : {e : V.Arrow ω core (V.orientationFromSigns ω core s) //
    V.activeTail ω core e.val = .inl x} := ⟨b.val, hx⟩
  let a := (V.outgoingIncomingEquiv ω core s x) b'
  exact ⟨a.val, by
    change DirectedNetwork.interiorOption (V.activeTail ω core (V.reverseJump ω core a.val.val)) ≠ none
    rw [a.property]
    exact Option.some_ne_none _⟩

private theorem physicalFollowing_val (a : (V.physicalGraph ω core s).Arrival) :
    (V.physicalFollowing ω core s a).val.val =
      V.corePartner ω core (V.reverseJump ω core a.val.val) := rfl

private theorem physicalPreceding_val (a : (V.physicalGraph ω core s).Departure) :
    (V.physicalPreceding ω core s a).val.val =
      V.reverseJump ω core (V.corePartner ω core a.val.val) := rfl

/-- The actual pairings of the frozen field define an assignment on the
labelled directed cut graph in the retention worker's counting API. -/
noncomputable def physicalAssignment : (V.physicalGraph ω core s).DirectedAssignment where
  pair :=
    { toFun := V.physicalFollowing ω core s
      invFun := V.physicalPreceding ω core s
      left_inv a := Subtype.ext (Subtype.ext (by
        rw [V.physicalPreceding_val, V.physicalFollowing_val, V.corePartner_corePartner,
          V.reverseJump_reverseJump]))
      right_inv a := Subtype.ext (Subtype.ext (by
        rw [V.physicalFollowing_val, V.physicalPreceding_val, V.reverseJump_reverseJump,
          V.corePartner_corePartner])) }
  atVertex a := by
    change DirectedNetwork.interiorOption
      (V.activeTail ω core (V.physicalFollowing ω core s a).val.val) = _
    rw [V.physicalFollowing_val, V.tail_corePartner]
    rfl

/-- There are no hidden interior circuits in the actual assignment.
Every interior continuation strictly increases the phase on its physical
terminal path, without forgetting the terminal endpoints in the cut graph. -/
theorem physicalAssignment_acyclic : by
    classical
    exact (V.physicalAssignment ω core s).Acyclic (V.physicalGraph ω core s) := by
  classical
  apply Retention.reachesSink_of_increasing_clock _ (fun a => V.pathPhase ω a.val.val)
  intro a b h
  unfold Retention.ArrowGraph.DirectedAssignment.next at h
  split at h
  · contradiction
  · rename_i ha
    have he := Option.some.inj h
    rw [← he]
    change V.pathPhase ω a.val.val <
      V.pathPhase ω (V.physicalFollowing ω core s ⟨a, ha⟩).val.val
    rw [V.physicalFollowing_val]
    obtain ⟨x, hx⟩ := V.incoming_has_interior ω core s ⟨a, ha⟩
    exact V.pathPhase_lt_partner_reverse ω core a.val x hx

/-- At a departure terminal the full oriented path starts at that terminal,
regardless of the core used to construct the outgoing jump. -/
theorem pathEntry_terminalJump (t : V.Terminal) :
    V.pathEntry ω (V.terminalJump ω core t).val = V.terminalPathEquiv ω t := by
  refine V.pathEntry_eq_of_route ω _ _ ((V.alternating ω ∅).length_pos _) ?_
  exact Subtype.ext rfl

private theorem physicalAssignment_endsAt_pathEntry {a b : V.Arrow ω core
    (V.orientationFromSigns ω core s)}
    (h : Retention.EndsAt ((V.physicalAssignment ω core s).next (V.physicalGraph ω core s)) a b) :
    V.pathEntry ω b.val.val = V.pathEntry ω a.val.val := by
  classical
  induction h with
  | terminal _ => rfl
  | @step a c _ hc _ ih =>
    unfold Retention.ArrowGraph.DirectedAssignment.next at hc
    split at hc
    · contradiction
    · rename_i ha
      have he := Option.some.inj hc
      rw [← he] at ih
      obtain ⟨x, hx⟩ := V.incoming_has_interior ω core s ⟨a, ha⟩
      exact ih.trans ((V.physicalFollowing_val ω core s ⟨a, ha⟩) ▸
        V.pathEntry_partner_reverse ω core a.val x hx)

/-- The sink on the actual assignment is precisely the physical partner
terminal. This includes a jump joining two terminals with no core visit. -/
theorem physicalAssignment_endsAt_terminalExit {a b : V.Arrow ω core
    (V.orientationFromSigns ω core s)} {t u : V.Terminal}
    (ha : (V.directed ω core (V.orientationFromSigns ω core s)).tail a = .inr t)
    (hb : (V.directed ω core (V.orientationFromSigns ω core s)).head b = .inr u)
    (h : Retention.EndsAt ((V.physicalAssignment ω core s).next (V.physicalGraph ω core s)) a b) :
    V.terminalExit ω t = u := by
  let O := V.orientationFromSigns ω core s
  have ha' := (V.tail_terminal_iff ω core O t a).1 ha
  have hb' := (V.head_terminal_iff ω core O u b).1 hb
  have he := V.physicalAssignment_endsAt_pathEntry ω core s h
  rw [ha', hb', V.pathEntry_reverseJump, V.pathEntry_terminalJump,
    V.pathEntry_terminalJump] at he
  unfold terminalExit
  rw [← he, V.reverseJump_reverseJump, Equiv.symm_apply_apply]

open Classical in
/-- The true terminal partner is reached by following the actual directed
assignment from any given source. -/
theorem physicalAssignment_completes_source
    (a : V.Arrow ω core (V.orientationFromSigns ω core s)) (t : V.Terminal)
    (ha : (V.directed ω core (V.orientationFromSigns ω core s)).tail a = .inr t) :
    ∃ b : V.Arrow ω core (V.orientationFromSigns ω core s),
      (V.directed ω core (V.orientationFromSigns ω core s)).head b =
        .inr (V.terminalExit ω t) ∧
      Retention.EndsAt ((V.physicalAssignment ω core s).next (V.physicalGraph ω core s)) a b := by
  let G := V.directed ω core (V.orientationFromSigns ω core s)
  let A := V.physicalAssignment ω core s
  obtain ⟨b, hb⟩ := Retention.EndsAt.exists_of_reachesSink
    (V.physicalAssignment_acyclic ω core s a)
  have hnone : A.next (V.physicalGraph ω core s) b = none := by
    clear ha
    induction hb with
    | terminal hn => exact hn
    | step _ _ ih => exact ih
  have hend : G.head b = .inr (V.terminalExit ω t) := by
    cases hh : G.head b with
    | inl x =>
      change (if h : DirectedNetwork.interiorOption (G.head b) = none then none
        else some (A.pair ⟨b, h⟩).val) = none at hnone
      simp [hh, DirectedNetwork.interiorOption] at hnone
    | inr u =>
      have he := V.physicalAssignment_endsAt_terminalExit ω core s ha hh hb
      rw [he]
  exact ⟨b, hend, hb⟩

theorem isSource_terminalExit_iff (t : V.Terminal) :
    V.IsSource ω core (V.orientationFromSigns ω core s) (V.terminalExit ω t) ↔
      ¬ V.IsSource ω core (V.orientationFromSigns ω core s) t := by
  change s.forward (V.pathEntry ω (V.terminalJump ω core (V.terminalExit ω t)).val) = true ↔
    ¬ s.forward (V.pathEntry ω (V.terminalJump ω core t).val) = true
  rw [V.pathEntry_terminalJump, V.pathEntry_terminalJump]
  simp only [terminalExit, Equiv.apply_symm_apply, s.opposite_forward]
  cases s.forward (V.terminalPathEquiv ω t) <;> decide

open Classical in
/-- Sum over physical sources instead of both orientations. The equality is
valid for every choice of full path signs, even when both ends of a cut have
the same geometric midpoint. -/
theorem terminalMoment_eq_sum_sources (r : ℝ) :
    V.terminalMoment ω r = ∑ t : V.Terminal,
      if V.IsSource ω core (V.orientationFromSigns ω core s) t then
        ‖V.terminalDisplacement ω t‖ ^ r else 0 := by
  classical
  let e := (V.terminalExit_involutive ω).toPerm (V.terminalExit ω)
  let a (t : V.Terminal) := ‖V.terminalDisplacement ω t‖ ^ r
  let p (t : V.Terminal) := V.IsSource ω core (V.orientationFromSigns ω core s) t
  have he := Equiv.sum_comp e (fun t => if p t then a t else 0)
  have hflip (t : V.Terminal) : (if p (e t) then a (e t) else 0) =
      if p t then 0 else a t := by
    change (if p (V.terminalExit ω t) then a (V.terminalExit ω t) else 0) = _
    have ht := V.isSource_terminalExit_iff ω core s t
    change p (V.terminalExit ω t) ↔ ¬ p t at ht
    simp only [ht, a, V.terminalDisplacement_reverse, norm_neg]
    by_cases h : p t <;> simp [h]
  simp only [hflip] at he
  have hsum : (∑ t, a t) = (∑ t, if p t then a t else 0) + ∑ t, if p t then 0 else a t := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by by_cases h : p t <;> simp [h]
  change (∑ t, a t) / 2 = ∑ t, if p t then a t else 0
  linarith

end CutVolume
end LorentzMirror.Moments
