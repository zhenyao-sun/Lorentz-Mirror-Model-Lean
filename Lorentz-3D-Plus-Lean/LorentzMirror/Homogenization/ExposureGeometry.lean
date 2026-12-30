import LorentzMirror.Moments.CutGraph

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments
open LorentzMirror.Moments.CutVolume

variable {d : ℕ} (V : CutVolume d) (ω ν : Environment d)

/-- If an updated matching preserves the old active mask, it cannot
activate a previously inactive physical dart. To get exact equality of
activity it then suffices to retain terminal connectivity within the mask. -/
theorem active_subset_of_scatter_closed
    (hclosed : ∀ a : V.Dart, V.Active ω a → V.Active ω (V.scatter ν a)) :
    ∀ a, V.Active ν a → V.Active ω a := by
  intro a ha
  obtain ⟨t, ht⟩ := ha
  induction ht using Relation.ReflTransGen.head_induction_on with
  | refl => exact V.terminal_active ω t
  | @head x y hxy _ ih =>
    rcases V.joined_symm ν hxy with hc | hs
    · exact hc ▸ (V.active_cross ω y).mpr ih
    · exact hs ▸ hclosed y ih

/-- Agreement outside the core is exactly what is needed for the exposed
turns to agree; all other turns are fixed stops. -/
theorem exposed_eq_of_agree_off_core (core : Finset (Site d))
    (h : ∀ x ∉ core, ω x = ν x) : V.exposedTurn ω core = V.exposedTurn ν core := by
  classical
  funext a
  rcases a with x | t
  · by_cases hx : x.1.val ∈ core
    · simp [exposedTurn, hx]
    · simp [exposedTurn, hx, scatter, h _ hx]
  · rfl

/-- Exact relabelling of the exposed active darts after replacing the hidden
pairings, provided the active set has been verified to be the same. -/
def exposedDartEquiv (h : ∀ a, V.Active ω a ↔ V.Active ν a) :
    V.ActiveDart ω ≃ V.ActiveDart ν :=
  (Equiv.refl _).subtypeEquiv h

/-- The exposed elementary motion depends only on the core, the retained
active mask and the already observed off-core matchings. -/
theorem exposedDartEquiv_step (core : Finset (Site d))
    (ha : ∀ a, V.Active ω a ↔ V.Active ν a) (he : ∀ x ∉ core, ω x = ν x)
    (a : V.ActiveDart ω) :
    exposedDartEquiv V ω ν ha ((V.alternating ω core).step a) =
      (V.alternating ν core).step (exposedDartEquiv V ω ν ha a) := by
  apply Subtype.ext
  change V.exposedTurn ω core (V.cross a.val) = V.exposedTurn ν core (V.cross a.val)
  rw [exposed_eq_of_agree_off_core V ω ν core he]


private theorem exposedDartEquiv_turn (core : Finset (Site d))
    (ha : ∀ a, V.Active ω a ↔ V.Active ν a) (he : ∀ x ∉ core, ω x = ν x)
    (a : V.ActiveDart ω) :
    exposedDartEquiv V ω ν ha ((V.alternating ω core).turn a) =
      (V.alternating ν core).turn (exposedDartEquiv V ω ν ha a) := by
  apply Subtype.ext
  change V.exposedTurn ω core a.val = V.exposedTurn ν core a.val
  rw [exposed_eq_of_agree_off_core V ω ν core he]

/-- Once activity and off-core pairings agree, the same exact darts are
compressed departure labels in the two observations. -/
noncomputable def exposedJumpEquiv (core : Finset (Site d))
    (ha : ∀ a, V.Active ω a ↔ V.Active ν a) (he : ∀ x ∉ core, ω x = ν x) :
    V.Jump ω core ≃ V.Jump ν core :=
  (exposedDartEquiv V ω ν ha).subtypeEquiv fun a => by
    rw [← exposedDartEquiv_turn V ω ν core ha he]
    exact (exposedDartEquiv V ω ν ha).injective.eq_iff.symm

private theorem exposedDartEquiv_iterate (core : Finset (Site d))
    (ha : ∀ a, V.Active ω a ↔ V.Active ν a) (he : ∀ x ∉ core, ω x = ν x)
    (a : V.ActiveDart ω) (n : ℕ) :
    exposedDartEquiv V ω ν ha (((V.alternating ω core).step)^[n] a) =
      ((V.alternating ν core).step)^[n] (exposedDartEquiv V ω ν ha a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' (V.alternating ω core).step,
      Function.iterate_succ_apply' (V.alternating ν core).step,
      exposedDartEquiv_step V ω ν core ha he, ih]

/-- Exact stop times follow from the equivalence of every finite prefix of
exposed elementary motion. -/
theorem exposedJumpEquiv_length (core : Finset (Site d))
    (ha : ∀ a, V.Active ω a ↔ V.Active ν a) (he : ∀ x ∉ core, ω x = ν x)
    (e : V.Jump ω core) :
    (V.alternating ν core).length (exposedJumpEquiv V ω ν core ha he e) =
      (V.alternating ω core).length e := by
  let A := V.alternating ω core
  let B := V.alternating ν core
  let f := exposedDartEquiv V ω ν ha
  let b := exposedJumpEquiv V ω ν core ha he e
  have hh (n : ℕ) : A.turn (A.step^[n] e.val) = A.step^[n] e.val ↔
      B.turn (B.step^[n] b.val) = B.step^[n] b.val := by
    rw [show b.val = f e.val from rfl, ← exposedDartEquiv_iterate V ω ν core ha he,
      ← exposedDartEquiv_turn V ω ν core ha he]
    exact f.injective.eq_iff.symm
  exact le_antisymm
    (B.length_le_of_hit b (A.length_pos e) ((hh _).mp (A.opposite e).property))
    (A.length_le_of_hit e (B.length_pos b) ((hh _).mpr (B.opposite b).property))

/-- The two observed compressed jumps have the same labelled opposite
endpoint, including both distinct terminal faces at a cut. -/
theorem exposedJumpEquiv_reverse (core : Finset (Site d))
    (ha : ∀ a, V.Active ω a ↔ V.Active ν a) (he : ∀ x ∉ core, ω x = ν x)
    (e : V.Jump ω core) :
    exposedJumpEquiv V ω ν core ha he (V.reverseJump ω core e) =
      V.reverseJump ν core (exposedJumpEquiv V ω ν core ha he e) := by
  apply Subtype.ext
  change exposedDartEquiv V ω ν ha
      (((V.alternating ω core).step)^[(V.alternating ω core).length e] e.val) =
    ((V.alternating ν core).step)^[(V.alternating ν core).length
      (exposedJumpEquiv V ω ν core ha he e)] (exposedDartEquiv V ω ν ha e.val)
  rw [exposedJumpEquiv_length V ω ν core ha he,
    exposedDartEquiv_iterate V ω ν core ha he]

end LorentzMirror.Homogenization
