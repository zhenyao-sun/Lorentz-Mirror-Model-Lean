import LorentzMirror.Moments.Energy

namespace LorentzMirror.Moments.CutVolume

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))

/-- An edge orientation chooses one dart from each reversal pair. The condition
is compatible with any choice of reference orientations for the unsigned data. -/
structure Orientation where
  forward : V.Jump ω core → Bool
  reverse_forward : ∀ e, forward (V.reverseJump ω core e) = !forward e

abbrev Interior := {x : {x : Site d // x ∈ V.sites} // ∃ e, V.tail ω core e = .inl x}

noncomputable instance : Fintype (V.Interior ω core) := Fintype.ofFinite _

abbrev Arrow (O : V.Orientation ω core) := {e : V.Jump ω core // O.forward e = true}

noncomputable instance (O : V.Orientation ω core) : Fintype (V.Arrow ω core O) :=
  Fintype.ofFinite _

/-- Reindex the endpoints by the actual interior vertices, omitting sites with
no active incidence. -/
noncomputable def activeTail (e : V.Jump ω core) : V.Interior ω core ⊕ V.Terminal :=
  match h : V.tail ω core e with
  | .inl x => .inl ⟨x, ⟨e, h⟩⟩
  | .inr t => .inr t

noncomputable def directed (O : V.Orientation ω core) :
    DirectedNetwork (V.Interior ω core) V.Terminal (V.Arrow ω core O) where
  tail e := V.activeTail ω core e.val
  head e := V.activeTail ω core (V.reverseJump ω core e.val)

/-- A terminal is a source if the arrow on its sole route points away from it. -/
def IsSource (O : V.Orientation ω core) (t : V.Terminal) : Prop :=
  O.forward (V.terminalJump ω core t) = true

theorem activeTail_terminalJump (t : V.Terminal) :
    V.activeTail ω core (V.terminalJump ω core t) = .inr t := by
  unfold activeTail
  rfl

theorem activeTail_eq_inr_iff (e : V.Jump ω core) (t : V.Terminal) :
    V.activeTail ω core e = .inr t ↔ e = V.terminalJump ω core t := by
  refine ⟨?_, fun h => h ▸ V.activeTail_terminalJump ω core t⟩
  unfold activeTail
  split
  · intro h
    cases h
  · rename_i t' ht'
    intro h
    have h' : t' = t := Sum.inr.inj h
    subst t'
    apply V.terminalJump_unique ω core t e
    cases hd : e.val.val with
    | inl x => simp [tail, endpoint, hd] at ht'
    | inr t' => simpa [tail, endpoint, hd] using ht'

theorem tail_terminal_iff (O : V.Orientation ω core) (t : V.Terminal)
    (e : V.Arrow ω core O) :
    (V.directed ω core O).tail e = .inr t ↔ e.val = V.terminalJump ω core t :=
  V.activeTail_eq_inr_iff ω core e.val t

theorem head_terminal_iff (O : V.Orientation ω core) (t : V.Terminal)
    (e : V.Arrow ω core O) :
    (V.directed ω core O).head e = .inr t ↔ e.val = V.reverseJump ω core (V.terminalJump ω core t) := by
  change V.activeTail ω core (V.reverseJump ω core e.val) = .inr t ↔ _
  rw [V.activeTail_eq_inr_iff]
  exact ⟨fun h => (V.reverseJump_reverseJump ω core e.val).symm.trans
      (congrArg (V.reverseJump ω core) h),
    fun h => h.symm ▸ V.reverseJump_reverseJump ω core (V.terminalJump ω core t)⟩

theorem terminal_source_or_sink (O : V.Orientation ω core) (t : V.Terminal) :
    (V.IsSource ω core O t ↔ ∃! e : V.Arrow ω core O, (V.directed ω core O).tail e = .inr t)
    ∧ (¬ V.IsSource ω core O t ↔ ∃! e : V.Arrow ω core O, (V.directed ω core O).head e = .inr t) := by
  constructor
  · constructor
    · intro hs
      let e : V.Arrow ω core O := ⟨V.terminalJump ω core t, hs⟩
      exact ⟨e, (V.tail_terminal_iff ω core O t e).2 rfl,
        fun f hf => Subtype.ext ((V.tail_terminal_iff ω core O t f).1 hf)⟩
    · rintro ⟨e, he, _⟩
      change O.forward (V.terminalJump ω core t) = true
      rw [← (V.tail_terminal_iff ω core O t e).1 he]
      exact e.property
  · have hc : O.forward (V.reverseJump ω core (V.terminalJump ω core t)) = true ↔
        ¬ V.IsSource ω core O t := by
      rw [O.reverse_forward, IsSource]
      cases O.forward (V.terminalJump ω core t) <;> decide
    constructor
    · intro hs
      let e : V.Arrow ω core O := ⟨V.reverseJump ω core (V.terminalJump ω core t), hc.2 hs⟩
      exact ⟨e, (V.head_terminal_iff ω core O t e).2 rfl,
        fun f hf => Subtype.ext ((V.head_terminal_iff ω core O t f).1 hf)⟩
    · rintro ⟨e, he, _⟩
      apply hc.1
      rw [← (V.head_terminal_iff ω core O t e).1 he]
      exact e.property

/-- Coordinate at an actual core vertex or labelled terminal. -/
noncomputable def coordinate (i : Fin d) : V.Interior ω core ⊕ V.Terminal → ℝ
  | .inl x => x.val.val i
  | .inr t => (V.endpointTwice (.inr t) i : ℝ) / 2

noncomputable def displacement (O : V.Orientation ω core) (i : Fin d)
    (e : V.Arrow ω core O) : ℝ :=
  (V.directed ω core O).gradient (V.coordinate ω core i) e

end LorentzMirror.Moments.CutVolume
