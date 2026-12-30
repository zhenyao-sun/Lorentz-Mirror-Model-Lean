import LorentzMirror.Escape.Retention.PhysicalArrows

namespace LorentzMirror.Retention.BoxOrientation

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts)

/-- An oriented active pairing matches precisely the physical inward and
outward half-incidences at each site. -/
structure LocalPairing where
  pair : B.In ≃ B.Out
  atSite : ∀ a : B.In, (pair a).val.1 = a.val.1

@[ext] theorem LocalPairing.ext {X Y : B.LocalPairing} (h : X.pair = Y.pair) : X = Y := by
  cases X
  cases Y
  cases h
  rfl

/-- Local active bijections of oriented physical half-incidences are exactly
the directed assignments on the labelled box arrows. -/
noncomputable def localAssignmentEquiv : B.LocalPairing ≃ B.graph.DirectedAssignment where
  toFun L :=
    { pair := B.arrivalPort.trans (L.pair.trans B.departurePort.symm)
      atVertex a := by
        rw [B.tail_departurePort, B.head_arrivalPort]
        change some (B.departurePort (B.departurePort.symm (L.pair (B.arrivalPort a)))).val.1 =
          some (B.arrivalPort a).val.1
        rw [Equiv.apply_symm_apply, L.atSite] }
  invFun P :=
    { pair := B.arrivalPort.symm.trans (P.pair.trans B.departurePort)
      atSite a := by
        have h := P.atVertex (B.arrivalPort.symm a)
        rw [B.tail_departurePort, B.head_arrivalPort, Equiv.apply_symm_apply] at h
        exact Option.some.inj h }
  left_inv L := by
    apply LocalPairing.ext
    apply Equiv.ext
    intro a
    change B.departurePort (B.departurePort.symm
      (L.pair (B.arrivalPort (B.arrivalPort.symm a)))) = L.pair a
    simp
  right_inv P := by
    apply ArrowGraph.DirectedAssignment.ext_pair
    apply Equiv.ext
    intro a
    change B.departurePort.symm (B.departurePort
      (P.pair (B.arrivalPort.symm (B.arrivalPort a)))) = P.pair a
    simp

/-- A frozen field realizes the local pairing when its inward ports are
matched to the selected outgoing ports. Involution fixes the opposite direction. -/
def Realizes (ω : Environment d) (P : B.graph.DirectedAssignment) : Prop :=
  ∀ a : B.graph.Arrival,
    localMate ω (B.arrivalPort a).val = (B.departurePort (P.pair a)).val

theorem next_travel {ω : Environment d} {P : B.graph.DirectedAssignment}
    (h : B.Realizes ω P) {a b : B.Label} (hab : P.next B.graph a = some b) :
    B.travel b = step ω (B.travel a) := by
  unfold ArrowGraph.DirectedAssignment.next at hab
  split at hab
  · contradiction
  · rename_i ha
    rw [← Option.some.inj hab, ← B.departure_travel, ← h, B.arrival_reverse_travel]
    simpa only [reverseState_reverseState] using
      (step_reverseState_eq_localMate ω (reverseState (B.travel a))).symm

open scoped Classical in
theorem head_eq_none_iff {a : B.Label} :
    B.graph.head a = none ↔ ∃ o : B.Out, a = Sum.inl o ∧
      physicalBond o.val ∉ keptBonds region cuts := by
  cases a with
  | inr e =>
    change some e.val.val.1 = none ↔ _
    simp
  | inl o =>
    by_cases h : physicalBond o.val ∈ keptBonds region cuts
    · simp only [graph, h, ite_true, Option.some_ne_none, Sum.inl.injEq]
      exact ⟨False.elim, fun ⟨_, he, hn⟩ => hn (he ▸ h)⟩
    · simp only [graph, h, ite_false, Sum.inl.injEq]
      exact ⟨fun _ => ⟨o,rfl,h⟩, fun _ => trivial⟩

theorem next_eq_none_iff {P : B.graph.DirectedAssignment} {a : B.Label} :
    P.next B.graph a = none ↔ B.graph.head a = none := by
  classical
  unfold ArrowGraph.DirectedAssignment.next
  split <;> simp_all

theorem next_is_out {P : B.graph.DirectedAssignment} {a b : B.Label}
    (h : P.next B.graph a = some b) : ∃ o : B.Out, b = Sum.inl o := by
  unfold ArrowGraph.DirectedAssignment.next at h
  split at h
  · contradiction
  · rename_i ha
    refine ⟨B.departurePort (P.pair ⟨a,ha⟩), (Option.some.inj h).symm.trans ?_⟩
    have hx := B.departurePort.symm_apply_apply (P.pair ⟨a,ha⟩)
    exact (congrArg Subtype.val hx).symm

/-- The terminal step of the assignment is an actual physical cut exit
after the corresponding number of matching queries. -/
theorem reachesSink_to_physical_exit {ω : Environment d} {P : B.graph.DirectedAssignment}
    (h : B.Realizes ω P) {a : B.Label} (hs : ReachesSink (P.next B.graph) a) :
    ∃ n, physicalBond (stateAt ω (B.travel a) n) ∉ keptBonds region cuts := by
  obtain ⟨n, hn⟩ := hs
  induction n generalizing a with
  | zero => contradiction
  | succ n ih =>
    cases hb : P.next B.graph a with
    | none =>
      obtain ⟨o, ho, hout⟩ := B.head_eq_none_iff.mp (B.next_eq_none_iff.mp hb)
      exact ⟨0, by simpa [ho, travel] using hout⟩
    | some b =>
      have hh : (fun z : Option B.Label => z.bind (P.next B.graph))^[n] (some b) = none := by
        simpa only [Function.iterate_succ_apply, Option.bind_some, hb] using hn
      obtain ⟨i, hi⟩ := ih hh
      exact ⟨1+i, by rw [stateAt_add, show stateAt ω (B.travel a) 1 = step ω (B.travel a) from rfl,
        ← B.next_travel h hb]; exact hi⟩

/-- For outward arrows, arrival at the first cut is equivalent to reaching
an assignment sink. Using only outward arrows prevents treating the
incoming source itself as an exit. -/
theorem outward_exit_to_reachesSink {ω : Environment d} {P : B.graph.DirectedAssignment}
    (h : B.Realizes ω P) {o : B.Out} {n : ℕ}
    (hn : physicalBond (stateAt ω o.val n) ∉ keptBonds region cuts) :
    ReachesSink (P.next B.graph) (Sum.inl o) := by
  induction n generalizing o with
  | zero =>
    exact reachesSink_of_exit (B.next_eq_none_iff.mpr
      (B.head_eq_none_iff.mpr ⟨o,rfl,hn⟩))
  | succ n ih =>
    cases hb : P.next B.graph (Sum.inl o) with
    | none => exact reachesSink_of_exit hb
    | some b =>
      obtain ⟨o',rfl⟩ := B.next_is_out hb
      refine (reachesSink_iff_next hb).mpr (ih ?_)
      have heq : o'.val = step ω o.val := B.next_travel h hb
      rw [heq]
      rwa [Nat.add_comm n 1, stateAt_add] at hn

/-- Among fields realizing the signs and local oriented matching, the
prescribed active incidences are all genuinely active exactly when the
physical directed assignment is acyclic. -/
theorem acyclic_iff_all_prescribed_active {ω : Environment d}
    {P : B.graph.DirectedAssignment} (h : B.Realizes ω P) :
    P.Acyclic B.graph ↔ ∀ a : State d, a.1 ∈ region → B.active a →
      Active ω (keptBonds region cuts) a := by
  classical
  constructor
  · intro hac a hr ha
    by_cases ho : B.outward a
    · exact Or.inl (B.reachesSink_to_physical_exit h (hac (Sum.inl ⟨a,hr,ha,ho⟩)))
    · by_cases hk : physicalBond a ∈ keptBonds region cuts
      · have har := (B.active_bond a hk).mpr ha
        have hrr := (physicalBond_mem_keptBonds.mp hk).2.2
        have hor := (B.flip a hk ha).mpr ho
        exact Or.inr (B.reachesSink_to_physical_exit h (hac (Sum.inl ⟨reverseState a,hrr,har,hor⟩)))
      · exact Or.inl ⟨0,hk⟩
  · intro hall a
    cases hb : P.next B.graph a with
    | none => exact reachesSink_of_exit hb
    | some b =>
      obtain ⟨o,rfl⟩ := B.next_is_out hb
      obtain ⟨n, hn⟩ := (active_iff_forward_exit ω (keptBonds_finite region cuts) o.val).mp
        (hall o.val o.property.1 o.property.2.1)
      exact (reachesSink_iff_next hb).mpr (B.outward_exit_to_reachesSink h hn)

end LorentzMirror.Retention.BoxOrientation
