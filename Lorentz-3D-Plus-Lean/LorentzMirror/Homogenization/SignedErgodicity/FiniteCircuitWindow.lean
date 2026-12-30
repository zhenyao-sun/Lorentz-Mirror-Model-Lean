import LorentzMirror.Homogenization.RootedActivity
import Mathlib.GroupTheory.Perm.Support

open scoped Classical

namespace LorentzMirror.Homogenization

variable {d : ℕ}

/-- A returning trajectory with return time (m) is read completely
by its first (m) physical states, even when the second query follows
the opposite direction of travel. -/
theorem returning_trajectory_state_within (ω : Environment d) (a b : State d) {m : ℕ}
    (hm : 0 < m) (hreturn : stateAt ω a m = a)
    (hab : trajectoryBonds ω a = trajectoryBonds ω b) :
    ∃ k < m, b = stateAt ω a k ∨ b = reverseState (stateAt ω a k) := by
  have hbond := (trajectoryBonds_eq_iff_mem ω a b).mp hab
  obtain ⟨t,ht⟩ := hbond
  let e := stepEquiv ω
  have he : (e^(m : ℤ)) a = a := by
    rw [← stateAtInt_eq_zpow]
    exact hreturn
  have hmul (u : ℤ) : stateAtInt ω a (u*(m : ℤ)) = a := by
    rw [stateAtInt_eq_zpow,mul_comm,zpow_mul]
    exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self he u
  let r := t % (m : ℤ)
  let u := t / (m : ℤ)
  have hr : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast hm.ne')
  have hlt : r < m := Int.emod_lt_of_pos _ (by exact_mod_cast hm)
  have hsum : r+u*(m : ℤ) = t := Int.emod_add_ediv_mul _ _
  have hsame : stateAtInt ω a t = stateAt ω a r.toNat := by
    rw [← hsum,← stateAtInt_add,hmul]
    rw [← Int.toNat_of_nonneg hr]
    rfl
  refine ⟨r.toNat,by exact_mod_cast (by rwa [Int.toNat_of_nonneg hr] : (r.toNat : ℤ) < m),?_⟩
  simpa only [hsame] using (physicalBond_eq_iff.mp ht)

/-- Every actual finite circuit has a bounded chronological
description, with a bound that depends on its return time only. -/
theorem not_nonreturning_has_finite_window (ω : Environment d) (a : State d)
    (h : ¬ Nonreturning ω a) :
    ∃ m > 0, ∀ b, trajectoryBonds ω a = trajectoryBonds ω b →
      ∃ k < m, b = stateAt ω a k ∨ b = reverseState (stateAt ω a k) := by
  unfold Nonreturning at h
  push_neg at h
  obtain ⟨m,hm,he⟩ := h
  exact ⟨m,hm,fun b hb => returning_trajectory_state_within ω a b hm he hb⟩

/-- Returning and nonreturning states lie on disjoint physical
trajectories, independently of the reference direction. -/
theorem nonreturning_sameTrajectory_iff (ω : Environment d) (a b : State d)
    (hab : trajectoryBonds ω a = trajectoryBonds ω b) :
    Nonreturning ω a ↔ Nonreturning ω b := by
  have forward (x y : State d) (hxy : trajectoryBonds ω x = trajectoryBonds ω y)
      (hx : Nonreturning ω x) : Nonreturning ω y := by
    by_contra hy
    obtain ⟨m,hm,h⟩ := not_nonreturning_has_finite_window ω y hy
    obtain ⟨k,hk,rfl | rfl⟩ := h x hxy.symm
    · exact hy ((nonreturning_stateAt_iff ω y k).mp hx)
    · exact hy ((nonreturning_stateAt_iff ω y k).mp ((nonreturning_reverse_iff ω _).mp hx))
  exact ⟨forward a b hab,forward b a hab.symm⟩

end LorentzMirror.Homogenization
