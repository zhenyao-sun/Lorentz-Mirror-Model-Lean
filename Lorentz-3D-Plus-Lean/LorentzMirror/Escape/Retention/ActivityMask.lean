import LorentzMirror.Escape.Retention.Stabilization

namespace LorentzMirror.Retention

variable {d : ℕ}

/-- The other outward half-incidence at the same site. -/
def localMate (ω : Environment d) (a : State d) : State d :=
  (a.1, ω a.1 a.2)

@[simp] theorem localMate_localMate (ω : Environment d) (a : State d) :
    localMate ω (localMate ω a) = a := by
  cases a
  simp [localMate, Matching.apply_apply]

theorem localMate_ne (ω : Environment d) (a : State d) : localMate ω a ≠ a := by
  intro h
  exact (ω a.1).apply_ne a.2 (congrArg Prod.snd h)

@[simp] theorem step_reverseState_eq_localMate (ω : Environment d) (a : State d) :
    step ω (reverseState a) = localMate ω a := by
  cases a
  simp [step, reverseState, localMate]

private theorem active_forward_of_active (ω : Environment d)
    {kept : Set (PhysicalBond d)} (hf : kept.Finite) (a : State d) :
    Active ω kept a → ∃ n, physicalBond (stateAt ω a n) ∉ kept := by
  contrapose!
  intro hall
  have hreturn : ¬ Nonreturning ω a := by
    intro hnr
    let f : ℕ → kept := fun n => ⟨physicalBond (stateAt ω a n), hall n⟩
    let _ : Finite kept := hf
    let _ : Finite ℕ := Finite.of_injective f
      (fun _ _ h => nonreturning_bond_injective ω hnr (congrArg Subtype.val h))
    exact not_finite ℕ
  simp only [Nonreturning, not_forall, not_not] at hreturn
  obtain ⟨q, hq, hr⟩ := hreturn
  exact (inactive_iff_internal_circuit ω hf a).mpr ⟨q,hq,hr,fun k _ => hall k⟩

/-- In a finite kept graph an active bond reaches a cut in both directions. -/
theorem active_iff_forward_exit (ω : Environment d) {kept : Set (PhysicalBond d)}
    (hf : kept.Finite) (a : State d) :
    Active ω kept a ↔ ∃ n, physicalBond (stateAt ω a n) ∉ kept :=
  ⟨active_forward_of_active ω hf a, Or.inl⟩

theorem active_step_iff (ω : Environment d) {kept : Set (PhysicalBond d)}
    (hf : kept.Finite) (a : State d) :
    Active ω kept (step ω a) ↔ Active ω kept a := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (active_iff_forward_exit ω hf _).mp h
    exact Or.inl ⟨1+n, by rw [stateAt_add]; exact hn⟩
  · intro h
    obtain ⟨n, hn⟩ := (active_iff_forward_exit ω hf _).mp h
    cases n with
    | zero =>
      right
      refine ⟨1, ?_⟩
      have heq : step ω (reverseState (step ω a)) = reverseState a := by
        rw [reverseState_step, step_previous]
      simpa only [show stateAt ω (reverseState (step ω a)) 1 =
        step ω (reverseState (step ω a)) from rfl, heq, physicalBond_reverseState] using (show physicalBond a ∉ kept from hn)
    | succ n =>
      exact Or.inl ⟨n, by rw [Nat.add_comm n 1, stateAt_add] at hn; exact hn⟩

/-- A prescribed activity mask must be saturated under the local matching,
and under reversal of physical bonds. All exposed half-incidences are active. -/
structure CompatibleActivity (ω : Environment d) (kept : Set (PhysicalBond d))
    (mask : State d → Prop) : Prop where
  terminal : ∀ a, physicalBond a ∉ kept → mask a
  reverse : ∀ a, mask (reverseState a) ↔ mask a
  localPair : ∀ a, mask (localMate ω a) ↔ mask a

namespace CompatibleActivity

theorem step_iff {ω : Environment d} {kept : Set (PhysicalBond d)} {mask : State d → Prop}
    (h : CompatibleActivity ω kept mask) (a : State d) :
    mask (step ω a) ↔ mask a := by
  rw [← reverseState_reverseState a, step_reverseState_eq_localMate, h.localPair, h.reverse,
    reverseState_reverseState]

theorem stateAt_iff {ω : Environment d} {kept : Set (PhysicalBond d)} {mask : State d → Prop}
    (h : CompatibleActivity ω kept mask) (a : State d) (n : ℕ) :
    mask (stateAt ω a n) ↔ mask a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stateAt_succ, h.step_iff, ih]

theorem contains_active {ω : Environment d} {kept : Set (PhysicalBond d)}
    {mask : State d → Prop} (h : CompatibleActivity ω kept mask) (a : State d)
    (ha : Active ω kept a) : mask a := by
  rcases ha with ⟨n, hn⟩ | ⟨n, hn⟩
  · exact (h.stateAt_iff a n).mp (h.terminal _ hn)
  · exact (h.reverse a).mp ((h.stateAt_iff _ n).mp (h.terminal _ hn))

end CompatibleActivity

theorem compatibleActivity_active (ω : Environment d) {kept : Set (PhysicalBond d)}
    (hf : kept.Finite) : CompatibleActivity ω kept (Active ω kept) where
  terminal a h := Or.inl ⟨0,h⟩
  reverse := active_reverseState ω kept
  localPair a := by rw [← step_reverseState_eq_localMate, active_step_iff ω hf, active_reverseState]

/-- Exact activity is equivalent to the local mask constraints and the absence
of an internal circuit among the prescribed-active half-incidences.
No constraints on the pairings within the inactive mask are needed. -/
theorem activity_mask_iff (ω : Environment d) {kept : Set (PhysicalBond d)}
    (hf : kept.Finite) (mask : State d → Prop) :
    (∀ a, mask a ↔ Active ω kept a) ↔
      CompatibleActivity ω kept mask ∧
        ∀ a, mask a → ¬ ∃ q, 0 < q ∧ stateAt ω a q = a ∧
          ∀ k < q, physicalBond (stateAt ω a k) ∈ kept := by
  constructor
  · intro heq
    have hfun : mask = Active ω kept := funext fun a => propext (heq a)
    subst mask
    exact ⟨compatibleActivity_active ω hf, fun a ha hq =>
      (inactive_iff_internal_circuit ω hf a).mpr hq ha⟩
  · rintro ⟨h, hcycle⟩ a
    refine ⟨?_, h.contains_active a⟩
    intro ha
    by_contra hi
    exact hcycle a ha ((inactive_iff_internal_circuit ω hf a).mp hi)

end LorentzMirror.Retention
