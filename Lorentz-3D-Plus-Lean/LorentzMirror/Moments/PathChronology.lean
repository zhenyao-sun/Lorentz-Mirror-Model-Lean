import LorentzMirror.Moments.Balance

namespace LorentzMirror.Moments

namespace Alternating

variable {α : Type*} [Finite α] (A : Alternating α)

theorem route_index_unique (e : A.Stop) {i j : ℕ} (hi : i < A.length e) (hj : j < A.length e)
    (he : A.step^[i] e.val = A.step^[j] e.val) : i = j := by
  have hcmp (i j : ℕ) (hij : i < j) (hj : j < A.length e)
      (heq : A.step^[i] e.val = A.step^[j] e.val) : False := by
    have hsum : i + (j - i) = j := by omega
    have hhit : A.step^[j - i] e.val = e.val := by
      apply A.step_injective.iterate i
      rw [← Function.iterate_add_apply, hsum, heq]
    apply A.not_stop_of_lt_length e (show 0 < j - i by omega) (show j - i < A.length e by omega)
    rw [hhit]
    exact e.property
  rcases lt_trichotomy i j with h | h | h
  · exact (hcmp i j h hj he).elim
  · exact h
  · exact (hcmp j i h hi he.symm).elim

end Alternating

namespace CutVolume

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))

private theorem fullStep_eq_of_not_stop (a : V.ActiveDart ω)
    (h : (V.alternating ω core).turn ((V.alternating ω core).step a) ≠
      (V.alternating ω core).step a) :
    (V.alternating ω ∅).step a = (V.alternating ω core).step a := by
  classical
  let A := V.alternating ω core
  let b := A.cross a
  have hb : A.turn b ≠ b := fun he => h (show A.turn (A.turn b) = A.turn b by
    rw [A.turn_involutive, he])
  have hc : (V.alternating ω ∅).turn b = A.turn b := by
    apply Subtype.ext
    change V.exposedTurn ω ∅ b.val = V.exposedTurn ω core b.val
    rcases hraw : b.val with x | t
    · by_cases hx : x.1.val ∈ core
      · exfalso
        apply hb
        apply Subtype.ext
        change V.exposedTurn ω core b.val = b.val
        simp [hraw, exposedTurn, hx]
      · simp [exposedTurn, hx]
    · rfl
  exact hc

private theorem fullTrace_eq_before_jump_exit (e : V.Jump ω core) {i : ℕ}
    (hi : i < (V.alternating ω core).length e) :
    (V.alternating ω ∅).step^[i] e.val = (V.alternating ω core).step^[i] e.val := by
  let A := V.alternating ω core
  induction i with
  | zero => rfl
  | succ i ih =>
    change i + 1 < A.length e at hi
    have hn := A.not_stop_of_lt_length e (Nat.succ_pos i) hi
    rw [Function.iterate_succ_apply'] at hn
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih (by change i < A.length e; omega), V.fullStep_eq_of_not_stop ω core _ hn]

/-- Crossing a compressed route and taking the actual physical pairing at
the endpoint advances the full path by the route length. The pairing at a
terminal is the identity. -/
theorem fullTrace_at_jump_exit (e : V.Jump ω core) :
    (V.alternating ω ∅).step^[(V.alternating ω core).length e] e.val =
      (V.corePartner ω core (V.reverseJump ω core e)).val := by
  let A := V.alternating ω core
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (A.length_pos e))
  have he : (A.opposite e).val = A.step (A.step^[k] e.val) := by
    change A.step^[A.length e] e.val = _
    rw [hk, Function.iterate_succ_apply']
  have hx : (A.opposite e).val = A.cross (A.step^[k] e.val) := by
    apply A.turn_involutive.injective
    rw [(A.opposite e).property]
    exact he
  change (V.alternating ω ∅).step^[A.length e] e.val =
    (V.alternating ω ∅).turn (A.opposite e).val
  rw [hk, Function.iterate_succ_apply',
    V.fullTrace_eq_before_jump_exit ω core e (show k < A.length e by omega), hx]
  rfl

/-- Position of an oriented dart among the crossings of its full terminal
path. This clock increases along the actual interior pairings. -/
noncomputable def pathPhase (a : V.ActiveDart ω) : ℕ := (V.pathEntry_spec ω a).choose

theorem pathPhase_spec (a : V.ActiveDart ω) :
    V.pathPhase ω a < (V.alternating ω ∅).length (V.pathEntry ω a) ∧
      (V.alternating ω ∅).step^[V.pathPhase ω a] (V.pathEntry ω a).val = a :=
  (V.pathEntry_spec ω a).choose_spec

/-- Each indexed dart of a compressed jump occurs at the corresponding
index of its full physical path, starting at the phase of the departure
dart. This identifies the physical trace before any mark-dependent
choice of stops. -/
theorem fullTrace_index_of_jump (e : V.Jump ω core) {j : ℕ}
    (hj : j < (V.alternating ω core).length e) :
    let F := V.alternating ω (∅ : Finset (Site d))
    let p := V.pathEntry ω e.val
    let k := V.pathPhase ω e.val
    j + k < F.length p ∧
      F.step^[j + k] p.val = (V.alternating ω core).step^[j] e.val := by
  intro F p k
  let A := V.alternating ω core
  have hk : k < F.length p := (V.pathPhase_spec ω e.val).1
  have he : F.step^[k] p.val = e.val := (V.pathPhase_spec ω e.val).2
  have htrace (i : ℕ) (hi : i < A.length e) :
      F.step^[i + k] p.val = A.step^[i] e.val := by
    rw [Function.iterate_add_apply, he]
    exact V.fullTrace_eq_before_jump_exit ω core e hi
  refine ⟨?_, htrace j hj⟩
  by_contra! hl
  let i := F.length p - k
  have hi : 0 < i := by omega
  have hi' : i < A.length e := by change j < A.length e at hj; omega
  have hsum : i + k = F.length p := by omega
  have ht := htrace i hi'
  rw [hsum] at ht
  obtain ⟨t, hterminal⟩ := V.emptyCore_jump_is_terminal ω (F.opposite p)
  have hraw : (A.step^[i] e.val).val = .inr t := by
    rw [← ht, show F.step^[F.length p] p.val = (F.opposite p).val from rfl, hterminal]
    rfl
  apply A.not_stop_of_lt_length e hi hi'
  apply Subtype.ext
  change V.exposedTurn ω core (A.step^[i] e.val).val = _
  rw [hraw]
  rfl

private theorem pathEntry_phase_partner_reverse (e : V.Jump ω core) (x : V.Interior ω core)
    (hx : V.activeTail ω core (V.reverseJump ω core e) = .inl x) :
    V.pathEntry ω (V.corePartner ω core (V.reverseJump ω core e)).val = V.pathEntry ω e.val ∧
      V.pathPhase ω e.val < V.pathPhase ω (V.corePartner ω core (V.reverseJump ω core e)).val := by
  let F := V.alternating ω (∅ : Finset (Site d))
  let A := V.alternating ω core
  let p := V.pathEntry ω e.val
  let k := V.pathPhase ω e.val
  let n := A.length e
  let f := V.corePartner ω core (V.reverseJump ω core e)
  have hk : k < F.length p := (V.pathPhase_spec ω e.val).1
  have he : F.step^[k] p.val = e.val := (V.pathPhase_spec ω e.val).2
  have htrace (j : ℕ) (hj : j < n) :
      F.step^[j + k] p.val = A.step^[j] e.val := by
    rw [Function.iterate_add_apply, he]
    exact V.fullTrace_eq_before_jump_exit ω core e hj
  have hfinal : F.step^[n + k] p.val = f.val := by
    rw [Function.iterate_add_apply, he]
    exact V.fullTrace_at_jump_exit ω core e
  have hno (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) : F.step^[j + k] p.val ≠ (F.opposite p).val := by
    intro h
    by_cases hjn' : j < n
    · rw [htrace j hjn'] at h
      obtain ⟨t, ht⟩ := V.emptyCore_jump_is_terminal ω (F.opposite p)
      have hraw : (A.step^[j] e.val).val = .inr t := by
        rw [h, ht]
        rfl
      apply A.not_stop_of_lt_length e hj hjn'
      apply Subtype.ext
      change V.exposedTurn ω core (A.step^[j] e.val).val = _
      rw [hraw]
      rfl
    · have hjn'' : j = n := by omega
      rw [hjn'', hfinal] at h
      obtain ⟨t, ht⟩ := V.emptyCore_jump_is_terminal ω (F.opposite p)
      have hraw : f.val.val = .inr t := by
        rw [h, ht]
        rfl
      have hft := (V.activeTail_eq_inr_iff ω core f t).2 (V.terminalJump_unique ω core t f hraw)
      rw [show V.activeTail ω core f =
        V.activeTail ω core (V.reverseJump ω core e) from V.tail_corePartner ω core _,
        hx] at hft
      cases hft
  have hlen : n + k < F.length p := by
    by_contra! hl
    let j := F.length p - k
    have hj : 0 < j := by omega
    have hjn : j ≤ n := by omega
    apply hno j hj hjn
    have hsum : j + k = F.length p := by omega
    rw [hsum]
    rfl
  have hp : V.pathEntry ω f.val = p := V.pathEntry_eq_of_route ω f.val p hlen hfinal
  have hkp := V.pathPhase_spec ω f.val
  rw [hp] at hkp
  have hidx := F.route_index_unique p hkp.1 hlen (hkp.2.trans hfinal.symm)
  refine ⟨hp, ?_⟩
  change k < V.pathPhase ω f.val
  rw [hidx]
  have hn : 0 < n := A.length_pos e
  omega

/-- A physical interior pairing stays on the same oriented terminal path. -/
theorem pathEntry_partner_reverse (e : V.Jump ω core) (x : V.Interior ω core)
    (hx : V.activeTail ω core (V.reverseJump ω core e) = .inl x) :
    V.pathEntry ω (V.corePartner ω core (V.reverseJump ω core e)).val = V.pathEntry ω e.val :=
  (V.pathEntry_phase_partner_reverse ω core e x hx).1

theorem pathPhase_lt_partner_reverse (e : V.Jump ω core) (x : V.Interior ω core)
    (hx : V.activeTail ω core (V.reverseJump ω core e) = .inl x) :
    V.pathPhase ω e.val < V.pathPhase ω (V.corePartner ω core (V.reverseJump ω core e)).val :=
  (V.pathEntry_phase_partner_reverse ω core e x hx).2

end CutVolume
end LorentzMirror.Moments
