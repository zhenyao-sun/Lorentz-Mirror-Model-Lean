import LorentzMirror.Homogenization.RootedCutLaw
import LorentzMirror.Homogenization.ActivityLimit

open Filter MeasureTheory Set

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ}

theorem nonreturning_reverse_iff (ω : Environment d) (a : State d) :
    Nonreturning ω (reverseState a) ↔ Nonreturning ω a := by
  have hf (s : State d) (h : Nonreturning ω s) : Nonreturning ω (reverseState s) := by
    intro n hn he
    have he' := stateAt_reverse_end ω (reverseState s) n
    rw [he, reverseState_reverseState] at he'
    exact h n hn he'
  exact ⟨fun h => by simpa using hf _ h, hf a⟩

theorem nonreturning_stateAt_iff (ω : Environment d) (a : State d) (n : ℕ) :
    Nonreturning ω (stateAt ω a n) ↔ Nonreturning ω a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stateAt_succ, nonreturning_step_iff, ih]

theorem escaping_bond_ne_returning_ray (ω : Environment d) (root a : State d)
    (hroot : Nonreturning ω root) (ha : ¬ Nonreturning ω a) (k : ℕ) :
    physicalBond (stateAt ω a k) ≠ physicalBond root := by
  intro he
  have hn : Nonreturning ω (stateAt ω a k) := by
    rcases physicalBond_eq_iff.mp he with h | h
    · exact h ▸ hroot
    · exact (nonreturning_reverse_iff ω (stateAt ω a k)).mp (h ▸ hroot)
  exact ha ((nonreturning_stateAt_iff ω a k).mp hn)

/-- At the rare root, forcing a cut on an escaping bond preserves the
zero-rate activity limit everywhere. A returning circuit is disjoint from
the forced root bond, and its finite witness fits in the box and eventually
contains no other cut. -/
theorem eventually_rooted_boxActivity_iff_nonreturning (ω : Environment d)
    (root a : State d) (hroot : Nonreturning ω root)
    (boxes : ℕ → Finset (Site d)) (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x : Site d, ∀ᶠ j in atTop, x ∈ boxes j)
    (hcut : ∀ b : PhysicalBond d, ∀ᶠ j in atTop, cuts j b = false) :
    ∀ᶠ j in atTop,
      Active ω (keptBonds (boxes j) (cutSet (forceRootCut (physicalBond root) (cuts j)))) a
        ↔ Nonreturning ω a := by
  classical
  by_cases ha : Nonreturning ω a
  · exact Eventually.of_forall fun j => ⟨fun _ => ha, fun _ =>
      active_of_nonreturning ω (keptBonds_finite (boxes j) _) ha⟩
  · have ha' := ha
    simp only [Nonreturning, not_forall, not_not] at ha'
    obtain ⟨n, hn, hret⟩ := ha'
    have hstay (k : Fin n) : ∀ᶠ j in atTop,
        physicalBond (stateAt ω a k) ∈
          keptBonds (boxes j) (cutSet (forceRootCut (physicalBond root) (cuts j))) := by
      have hne := escaping_bond_ne_returning_ray ω root a hroot ha (k : ℕ)
      filter_upwards [hex (stateAt ω a k).1, hex (reverseState (stateAt ω a k)).1,
        hcut (physicalBond (stateAt ω a k))] with j h₁ h₂ h₃
      exact physicalBond_mem_keptBonds.mpr ⟨by simp [cutSet, forceRootCut, hne, h₃], h₁, h₂⟩
    filter_upwards [eventually_all.mpr hstay] with j hj
    have hInactive := (inactive_iff_internal_circuit ω (keptBonds_finite _ _) a).mpr
      ⟨n, hn, hret, fun k hk => hj ⟨k, hk⟩⟩
    exact ⟨fun h => (hInactive h).elim, fun h => (ha h).elim⟩

end LorentzMirror.Homogenization
