import LorentzMirror.Moments.Grounding
import LorentzMirror.Moments.TerminalPaths

namespace LorentzMirror.Moments

namespace Alternating

variable {α : Type*} [Finite α] (A : Alternating α)

theorem route_departure_unique {e f : A.Stop} {i j : ℕ} (hi : i < A.length e)
    (hj : j < A.length f) (heq : A.step^[i] e.val = A.step^[j] f.val) : e = f := by
  have hlt (x y : A.Stop) (k l : ℕ) (hkl : k < l) (hl : l < A.length y)
      (he : A.step^[k] x.val = A.step^[l] y.val) : False := by
    have hs : k + (l - k) = l := by omega
    have hv : A.step^[l - k] y.val = x.val := by
      apply A.step_injective.iterate k
      rwa [← Function.iterate_add_apply, hs, eq_comm]
    apply A.not_stop_of_lt_length y (show 0 < l - k by omega) (show l - k < A.length y by omega)
    rw [hv]
    exact x.property
  rcases lt_trichotomy i j with h | h | h
  · exact (hlt e f i j h hj heq).elim
  · subst j
    exact Subtype.ext (A.step_injective.iterate i heq)
  · exact (hlt f e j i h hi heq.symm).elim

end Alternating

namespace CutVolume

variable {d : ℕ} (V : CutVolume d) (ω : Environment d)

private theorem covered_by_terminal_path (a : V.ActiveDart ω) :
    (V.alternating ω ∅).Covered (fun _ => True) a := by
  let A := V.alternating ω (∅ : Finset (Site d))
  obtain ⟨t, ht⟩ := a.property
  let : Std.Symm (V.Joined ω) := ⟨fun _ _ => V.joined_symm ω⟩
  have hrev := symm_of (Relation.ReflTransGen (V.Joined ω)) ht
  suffices h : ∀ {b : V.Dart}, Relation.ReflTransGen (V.Joined ω) (.inr t) b →
      ∀ hb : V.Active ω b, A.Covered (fun _ => True) ⟨b, hb⟩ from h hrev a.property
  intro b hb
  induction hb with
  | refl =>
    intro _
    exact A.covered_stop (e := V.terminalJump ω ∅ t) trivial
  | @tail u v _ huv ih =>
    intro hv
    have hu := V.active_of_joined ω huv hv
    have hc := ih hu
    rcases huv with h | h
    · subst v
      exact A.covered_cross (fun _ _ => trivial) hc
    · subst v
      have he : A.turn ⟨u, hu⟩ = ⟨V.scatter ω u, hv⟩ := by
        apply Subtype.ext
        cases u <;> simp [A, alternating, exposedTurn, scatter]
      rw [← he]
      exact A.covered_turn (fun _ _ => trivial) hc

/-- The full terminal path, with the same orientation as the specified
outward dart. Its departure is unique by the first-return property. -/
noncomputable def pathEntry (a : V.ActiveDart ω) : V.Jump ω ∅ :=
  (V.covered_by_terminal_path ω a).choose

theorem pathEntry_spec (a : V.ActiveDart ω) :
    ∃ i < (V.alternating ω ∅).length (V.pathEntry ω a),
      (V.alternating ω ∅).step^[i] (V.pathEntry ω a).val = a := by
  obtain ⟨i, hi, _, h⟩ := (V.covered_by_terminal_path ω a).choose_spec
  exact ⟨i, hi, h⟩

theorem pathEntry_eq_of_route (a : V.ActiveDart ω) (e : V.Jump ω ∅) {i : ℕ}
    (hi : i < (V.alternating ω ∅).length e)
    (h : (V.alternating ω ∅).step^[i] e.val = a) : V.pathEntry ω a = e := by
  obtain ⟨j, hj, he⟩ := V.pathEntry_spec ω a
  exact (V.alternating ω ∅).route_departure_unique hj hi (he.trans h.symm)

theorem pathEntry_cross (a : V.ActiveDart ω) :
    V.pathEntry ω ((V.alternating ω ∅).cross a) = V.reverseJump ω ∅ (V.pathEntry ω a) := by
  let A := V.alternating ω (∅ : Finset (Site d))
  let e := V.pathEntry ω a
  obtain ⟨i, hi, h⟩ := V.pathEntry_spec ω a
  change i < A.length e at hi
  let j := A.length e - (i + 1)
  have hj : j < A.length (A.opposite e) := by rw [A.length_opposite]; dsimp only [j]; omega
  refine V.pathEntry_eq_of_route ω _ _ hj ?_
  change A.step^[j] (A.opposite e).val = A.cross a
  exact (A.cross_on_route e (show i + 1 + j = A.length e by dsimp only [j]; omega)).symm.trans
    (congrArg A.cross h)

theorem pathEntry_scatter_site (x : V.PortAt) (hx : V.Active ω (.inl x)) :
    V.pathEntry ω ((V.alternating ω ∅).turn ⟨.inl x, hx⟩) =
      V.reverseJump ω ∅ (V.pathEntry ω ⟨.inl x, hx⟩) := by
  let A := V.alternating ω (∅ : Finset (Site d))
  let a : V.ActiveDart ω := ⟨.inl x, hx⟩
  let e := V.pathEntry ω a
  obtain ⟨i, hi, h⟩ := V.pathEntry_spec ω a
  change i < A.length e at hi
  have hpos : 0 < i := by
    by_contra! hz
    have hz' : i = 0 := by omega
    subst i
    obtain ⟨t, ht⟩ := V.emptyCore_jump_is_terminal ω e
    have hraw : e.val.val = .inl x := congrArg Subtype.val h
    rw [ht] at hraw
    cases hraw
  let j := A.length e - i
  have hj : j < A.length (A.opposite e) := by rw [A.length_opposite]; dsimp only [j]; omega
  refine V.pathEntry_eq_of_route ω _ _ hj ?_
  change A.step^[j] (A.opposite e).val = A.turn a
  exact (A.turn_on_route e (show i + j = A.length e by dsimp only [j]; omega)).symm.trans
    (congrArg A.turn h)

/-- Candidate signs for the full physical paths. A sign has one binary
choice per path, since reversal exchanges the two terminal labels. -/
structure PathSigns where
  forward : V.Jump ω ∅ → Bool
  opposite_forward : ∀ e, forward (V.reverseJump ω ∅ e) = !forward e

variable (core : Finset (Site d))

private theorem pathEntry_step_of_not_stop (a : V.ActiveDart ω)
    (h : (V.alternating ω core).turn ((V.alternating ω core).step a) ≠
      (V.alternating ω core).step a) :
    V.pathEntry ω ((V.alternating ω core).step a) = V.pathEntry ω a := by
  classical
  let A := V.alternating ω core
  let b := A.cross a
  have hb : A.turn b ≠ b := fun he => h (show A.turn (A.turn b) = A.turn b by
    rw [A.turn_involutive, he])
  have hc : A.turn b = (V.alternating ω ∅).turn b := by
    apply Subtype.ext
    rcases hbraw : b.val with x | t
    · by_cases hx : x.1.val ∈ core
      · exfalso
        apply hb
        apply Subtype.ext
        change V.exposedTurn ω core b.val = b.val
        simp [hbraw, exposedTurn, hx]
      · change V.exposedTurn ω core b.val = V.exposedTurn ω ∅ b.val
        simp [hbraw, exposedTurn, hx]
    · exfalso
      apply hb
      apply Subtype.ext
      change V.exposedTurn ω core b.val = b.val
      simp [hbraw, exposedTurn]
  have hsite : ∃ x : V.PortAt, b.val = .inl x := by
    rcases hbraw : b.val with x | t
    · exact ⟨x, rfl⟩
    · exfalso
      apply hb
      apply Subtype.ext
      change V.exposedTurn ω core b.val = b.val
      simp [hbraw, exposedTurn]
  obtain ⟨x, hx⟩ := hsite
  have ha : b = ⟨.inl x, hx ▸ b.property⟩ := Subtype.ext hx
  have hs : V.pathEntry ω ((V.alternating ω ∅).turn b) =
      V.reverseJump ω ∅ (V.pathEntry ω b) := by
    rw [ha]
    exact V.pathEntry_scatter_site ω x _
  change V.pathEntry ω (A.turn b) = V.pathEntry ω a
  rw [hc, hs, show b = (V.alternating ω ∅).cross a from rfl,
    V.pathEntry_cross, V.reverseJump_reverseJump]

theorem pathEntry_reverseJump (e : V.Jump ω core) :
    V.pathEntry ω (V.reverseJump ω core e).val = V.reverseJump ω ∅ (V.pathEntry ω e.val) := by
  let A := V.alternating ω core
  have hp (i : ℕ) (hi : i < A.length e) :
      V.pathEntry ω (A.step^[i] e.val) = V.pathEntry ω e.val := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hn := A.not_stop_of_lt_length e (Nat.succ_pos i) hi
      rw [Function.iterate_succ_apply'] at hn ⊢
      rw [V.pathEntry_step_of_not_stop ω core _ hn, ih (by omega)]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (A.length_pos e))
  let a := A.step^[k] e.val
  have hf : (A.opposite e).val = A.step a := by
    change A.step^[A.length e] e.val = _
    rw [hk, Function.iterate_succ_apply']
  have hcross : (A.opposite e).val = A.cross a := by
    apply A.turn_involutive.injective
    rw [(A.opposite e).property]
    exact hf
  change V.pathEntry ω (A.opposite e).val = V.reverseJump ω ∅ (V.pathEntry ω e.val)
  rw [hcross, show A.cross a = (V.alternating ω ∅).cross a from rfl, V.pathEntry_cross,
    hp k (by omega)]

/-- Orientation of the compressed jumps induced by orienting the true
terminal paths. A compressed edge always carries its own physical path's sign. -/
noncomputable def orientationFromSigns (s : V.PathSigns ω) : V.Orientation ω core where
  forward e := s.forward (V.pathEntry ω e.val)
  reverse_forward e := by rw [V.pathEntry_reverseJump, s.opposite_forward]

end CutVolume

end LorentzMirror.Moments
