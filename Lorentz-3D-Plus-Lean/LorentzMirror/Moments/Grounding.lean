import LorentzMirror.Moments.DirectedCutGraph

namespace LorentzMirror.Moments

namespace Alternating

variable {α : Type*} [Finite α] (A : Alternating α)

/-- The darts traversed before the final crossing of a marked jump. -/
def Covered (mark : A.Stop → Prop) (a : α) : Prop :=
  ∃ e : A.Stop, ∃ i < A.length e, mark e ∧ A.step^[i] e.val = a

theorem covered_stop {mark : A.Stop → Prop} {e : A.Stop} (h : mark e) :
    A.Covered mark e.val :=
  ⟨e, 0, A.length_pos e, h, rfl⟩

theorem mark_of_covered_stop {mark : A.Stop → Prop} {e : A.Stop}
    (h : A.Covered mark e.val) : mark e := by
  obtain ⟨f, i, hi, hf, he⟩ := h
  have hzero : i = 0 := by
    by_contra hne
    apply A.not_stop_of_lt_length f (Nat.pos_of_ne_zero hne) hi
    rw [he]
    exact e.property
  subst i
  have hfe : f = e := Subtype.ext he
  exact hfe ▸ hf

theorem covered_cross {mark : A.Stop → Prop} (hm : ∀ e, mark e → mark (A.opposite e))
    {a : α} (h : A.Covered mark a) : A.Covered mark (A.cross a) := by
  obtain ⟨e, i, hi, he, rfl⟩ := h
  let j := A.length e - (i + 1)
  have hj : j < A.length (A.opposite e) := by rw [A.length_opposite]; omega
  exact ⟨A.opposite e, j, hj, hm e he, (A.cross_on_route e (show i + 1 + j = _ by omega)).symm⟩

theorem covered_turn {mark : A.Stop → Prop} (hm : ∀ e, mark e → mark (A.opposite e))
    {a : α} (h : A.Covered mark a) : A.Covered mark (A.turn a) := by
  obtain ⟨e, i, hi, he, rfl⟩ := h
  by_cases hzero : i = 0
  · subst i
    change A.Covered mark (A.turn e.val)
    rw [e.property]
    exact A.covered_stop he
  · let j := A.length e - i
    have hj : j < A.length (A.opposite e) := by rw [A.length_opposite]; omega
    exact ⟨A.opposite e, j, hj, hm e he, (A.turn_on_route e (show i + j = _ by omega)).symm⟩

end Alternating

namespace DirectedNetwork

variable {I T E : Type*} (G : DirectedNetwork I T E)

theorem adj_symm {x y : I ⊕ T} (h : G.Adj x y) : G.Adj y x := by
  obtain ⟨e, h | h⟩ := h
  · exact ⟨e, Or.inr ⟨h.2, h.1⟩⟩
  · exact ⟨e, Or.inl ⟨h.2, h.1⟩⟩

end DirectedNetwork

namespace CutVolume

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))
variable (O : V.Orientation ω core)

theorem adj_reverseJump (e : V.Jump ω core) :
    (V.directed ω core O).Adj (V.activeTail ω core e)
      (V.activeTail ω core (V.reverseJump ω core e)) := by
  by_cases h : O.forward e = true
  · exact ⟨⟨e, h⟩, Or.inl ⟨rfl, rfl⟩⟩
  · have hf : O.forward (V.reverseJump ω core e) = true := by
      rw [O.reverse_forward]
      cases hb : O.forward e <;> simp_all
    refine ⟨⟨V.reverseJump ω core e, hf⟩, Or.inr ⟨?_, rfl⟩⟩
    change V.activeTail ω core (V.reverseJump ω core (V.reverseJump ω core e)) = _
    rw [V.reverseJump_reverseJump]

theorem activeTail_eq_of_tail_eq {e f : V.Jump ω core}
    (h : V.tail ω core e = V.tail ω core f) :
    V.activeTail ω core e = V.activeTail ω core f := by
  unfold activeTail
  split <;> split <;> simp_all

private def Mark (t : V.Terminal) (e : V.Jump ω core) : Prop :=
  Relation.ReflTransGen (V.directed ω core O).Adj (.inr t) (V.activeTail ω core e)

private theorem mark_reverse (t : V.Terminal) (e : V.Jump ω core)
    (h : V.Mark ω core O t e) : V.Mark ω core O t (V.reverseJump ω core e) :=
  h.tail (V.adj_reverseJump ω core O e)

private theorem covered_scatter (t : V.Terminal) (a : V.ActiveDart ω)
    (h : (V.alternating ω core).Covered (V.Mark ω core O t) a) :
    (V.alternating ω core).Covered (V.Mark ω core O t)
      ⟨V.scatter ω a.val, (V.active_scatter ω a.val).2 a.property⟩ := by
  classical
  let A := V.alternating ω core
  obtain ⟨a, ha⟩ := a
  cases a with
  | inr b => exact h
  | inl x =>
    by_cases hx : x.1.val ∈ core
    · let e : V.Jump ω core :=
        ⟨⟨.inl x, ha⟩, Subtype.ext (by simp [alternating, exposedTurn, hx])⟩
      let f : V.Jump ω core :=
        ⟨⟨V.scatter ω (.inl x), (V.active_scatter ω (.inl x)).2 ha⟩,
          Subtype.ext (by simp [alternating, exposedTurn, scatter, hx])⟩
      have he : V.Mark ω core O t e := A.mark_of_covered_stop (e := e) h
      have hef : V.activeTail ω core e = V.activeTail ω core f :=
        V.activeTail_eq_of_tail_eq ω core (e := e) (f := f) rfl
      have hf : V.Mark ω core O t f := by
        unfold Mark at *
        rwa [← hef]
      exact A.covered_stop hf
    · have ht : A.turn ⟨Sum.inl x, ha⟩ =
          ⟨V.scatter ω (.inl x), (V.active_scatter ω (.inl x)).2 ha⟩ :=
        Subtype.ext (by simp [A, alternating, exposedTurn, hx])
      rw [← ht]
      exact A.covered_turn (V.mark_reverse ω core O t) h

/-- Each actual core vertex is connected to a terminal of the compressed
graph. This follows from physical activity and remains true for any choice
of orientation. -/
theorem reachesGround : (V.directed ω core O).ReachesGround := by
  intro x
  obtain ⟨e, he⟩ := x.property
  obtain ⟨t, ht⟩ := e.val.property
  let A := V.alternating ω core
  have hreverse : Relation.ReflTransGen (V.Joined ω) (.inr t) e.val.val := by
    let : Std.Symm (V.Joined ω) := ⟨fun _ _ => V.joined_symm ω⟩
    exact symm_of (Relation.ReflTransGen (V.Joined ω)) ht
  have hout : ∀ {a : V.Dart}, Relation.ReflTransGen (V.Joined ω) (.inr t) a →
      ∀ ha : V.Active ω a, A.Covered (V.Mark ω core O t) ⟨a, ha⟩ := by
    intro a hpath
    induction hpath with
    | refl =>
      intro _
      have hm : V.Mark ω core O t (V.terminalJump ω core t) := by
        unfold Mark
        rw [V.activeTail_terminalJump]
      exact A.covered_stop hm
    | @tail a b _ hjoin ih =>
      intro hb
      have ha := V.active_of_joined ω hjoin hb
      have hc := ih ha
      rcases hjoin with h | h
      · subst b
        exact A.covered_cross (V.mark_reverse ω core O t) hc
      · subst b
        exact V.covered_scatter ω core O t ⟨a, ha⟩ hc
  have hr : V.Mark ω core O t e := A.mark_of_covered_stop (hout hreverse e.val.property)
  have hx : V.activeTail ω core e = .inl x := by
    unfold activeTail
    split <;> simp_all
  rw [Mark, hx] at hr
  let : Std.Symm (V.directed ω core O).Adj :=
    ⟨fun _ _ => (V.directed ω core O).adj_symm⟩
  exact ⟨t, symm_of (Relation.ReflTransGen (V.directed ω core O).Adj) hr⟩

/-- The actual graph's symmetric grounded energy is positive for every
nonzero interior potential, including arbitrary orientations of the jumps. -/
theorem directed_energy_pos {u : V.Interior ω core → ℝ} (hu : u ≠ 0) :
    0 < (V.directed ω core O).energy u :=
  (V.directed ω core O).energy_pos (V.reachesGround ω core O) hu

end CutVolume

end LorentzMirror.Moments
