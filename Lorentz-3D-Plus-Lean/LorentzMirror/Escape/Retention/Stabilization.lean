import LorentzMirror.Escape.Retention.Terminal
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

namespace LorentzMirror.Retention

open Filter

private theorem reverse_return (ω : Environment d) {s : State d} {q : ℕ}
    (h : stateAt ω s q = s) : stateAt ω (reverseState s) q = reverseState s := by
  simpa only [h] using stateAt_reverse_end ω s q

private theorem periodic_stateAt_mod (ω : Environment d) (s : State d) {q : ℕ}
    (hq : stateAt ω s q = s) (n : ℕ) : stateAt ω s n = stateAt ω s (n % q) := by
  have hmul (k : ℕ) : stateAt ω s (q * k) = s := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, stateAt_add, ih, hq]
  conv_lhs => rw [← Nat.mod_add_div n q, Nat.add_comm, stateAt_add, hmul]

/-- A nonreturning trajectory has an exit from every finite kept set. -/
theorem active_of_nonreturning (ω : Environment d) {kept : Set (PhysicalBond d)}
    (hfinite : kept.Finite) {s : State d} (hs : Nonreturning ω s) : Active ω kept s := by
  left
  by_contra! hall
  let f : ℕ → kept := fun n => ⟨physicalBond (stateAt ω s n), hall n⟩
  let _ : Finite kept := hfinite
  have hf : Function.Injective f := fun _ _ h =>
    nonreturning_bond_injective ω hs (congrArg Subtype.val h)
  let _ : Finite ℕ := Finite.of_injective f hf
  exact not_finite ℕ

/-- An inactive physical bond in a finite kept set belongs to a directed circuit
whose entire traversal stays within that set. -/
theorem inactive_iff_internal_circuit (ω : Environment d) {kept : Set (PhysicalBond d)}
    (hfinite : kept.Finite) (s : State d) : ¬ Active ω kept s ↔
      ∃ q, 0 < q ∧ stateAt ω s q = s ∧ ∀ k < q, physicalBond (stateAt ω s k) ∈ kept := by
  classical
  constructor
  · intro h
    have hreturn := mt (active_of_nonreturning ω hfinite) h
    simp only [Nonreturning, not_forall, not_not] at hreturn
    obtain ⟨q, hqpos, hq⟩ := hreturn
    exact ⟨q, hqpos, hq, fun k _ => by
      by_contra hk
      exact h (Or.inl ⟨k, hk⟩)⟩
  · rintro ⟨q, hqpos, hq, hkeep⟩ (⟨k, hk⟩ | ⟨k, hk⟩)
    · rw [periodic_stateAt_mod ω s hq] at hk
      exact hk (hkeep _ (Nat.mod_lt _ hqpos))
    · rw [periodic_stateAt_mod ω (reverseState s) (reverse_return ω hq)] at hk
      let j := k % q
      have hj : j < q := Nat.mod_lt _ hqpos
      have hrev : stateAt ω (reverseState s) j = reverseState (stateAt ω s (q - j)) := by
        have h := stateAt_reverse_end ω (stateAt ω s (q - j)) j
        rwa [← stateAt_add, Nat.sub_add_cancel hj.le, hq] at h
      change physicalBond (stateAt ω (reverseState s) j) ∉ kept at hk
      rw [hrev, physicalBond_reverseState, periodic_stateAt_mod ω s hq] at hk
      exact hk (hkeep _ (Nat.mod_lt _ hqpos))

/-- In any exhausting sequence of finite kept sets, a fixed bond is eventually
active exactly when its trajectory is nonreturning. -/
theorem eventually_active_iff_nonreturning (ω : Environment d)
    (kept : ℕ → Set (PhysicalBond d)) (hfinite : ∀ n, (kept n).Finite)
    (hexhaust : ∀ s : State d, ∀ᶠ n in atTop, physicalBond s ∈ kept n) (s : State d) :
    ∀ᶠ n in atTop, Active ω (kept n) s ↔ Nonreturning ω s := by
  classical
  by_cases hn : Nonreturning ω s
  · exact Eventually.of_forall fun n => ⟨fun _ => hn, fun _ => active_of_nonreturning ω (hfinite n) hn⟩
  · simp only [Nonreturning, not_forall, not_not] at hn
    obtain ⟨q, hqpos, hq⟩ := hn
    have hboth (i : Fin q) : ∀ᶠ n in atTop,
        physicalBond (stateAt ω s i) ∈ kept n ∧
          physicalBond (stateAt ω (reverseState s) i) ∈ kept n :=
      (hexhaust (stateAt ω s i)).and (hexhaust (stateAt ω (reverseState s) i))
    filter_upwards [eventually_all.mpr hboth] with n h
    constructor
    · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
      · rw [periodic_stateAt_mod ω s hq] at hj
        exact (hj (h ⟨j % q, Nat.mod_lt _ hqpos⟩).1).elim
      · rw [periodic_stateAt_mod ω (reverseState s) (reverse_return ω hq)] at hj
        exact (hj (h ⟨j % q, Nat.mod_lt _ hqpos⟩).2).elim
    · intro hnr
      exact (hnr q hqpos hq).elim

/-- Consecutive physical bonds in the full frozen matching graph. -/
def BondAdjacent (ω : Environment d) (a b : PhysicalBond d) : Prop :=
  ∃ s, (physicalBond s = a ∧ physicalBond (step ω s) = b) ∨
    (physicalBond s = b ∧ physicalBond (step ω s) = a)

private theorem adjacent_preserves_mem (ω : Environment d) (s : State d)
    {a b : PhysicalBond d} (hab : BondAdjacent ω a b) :
    a ∈ trajectoryBonds ω s ↔ b ∈ trajectoryBonds ω s := by
  have hlocal (t : State d) :
      physicalBond t ∈ trajectoryBonds ω s ↔ physicalBond (step ω t) ∈ trajectoryBonds ω s := by
    have ht : physicalBond (step ω t) ∈ trajectoryBonds ω t := ⟨1, rfl⟩
    have ht₀ : physicalBond t ∈ trajectoryBonds ω t := ⟨0, rfl⟩
    exact ⟨fun ha => trajectoryBonds_of_common_bond ω t s ht₀ ha ▸ ht,
      fun hb => trajectoryBonds_of_common_bond ω t s ht hb ▸ ht₀⟩
  obtain ⟨t, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := hab
  · exact hlocal t
  · exact (hlocal t).symm

private theorem connected_stateAtInt (ω : Environment d) (s : State d) (n : ℤ) :
    Relation.ReflTransGen (BondAdjacent ω) (physicalBond s) (physicalBond (stateAtInt ω s n)) := by
  have backward (k : ℕ) : Relation.ReflTransGen (BondAdjacent ω) (physicalBond s)
      (physicalBond ((previous ω)^[k] s)) := by
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ih.tail ⟨previous ω ((previous ω)^[k] s), Or.inr ⟨rfl, ?_⟩⟩
      rw [step_previous]
  cases n with
  | ofNat k =>
    change Relation.ReflTransGen (BondAdjacent ω) (physicalBond s) (physicalBond (stateAt ω s k))
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      rw [stateAt_succ]
      exact ih.tail ⟨stateAt ω s k, Or.inl ⟨rfl, rfl⟩⟩
  | negSucc k => exact backward (k + 1)

/-- Connectivity in the full matching graph agrees with the foundation's
identification of trajectories modulo shift and reversal. -/
theorem bondConnected_iff_trajectoryBonds_eq (ω : Environment d) (s t : State d) :
    Relation.ReflTransGen (BondAdjacent ω) (physicalBond s) (physicalBond t) ↔
      trajectoryBonds ω s = trajectoryBonds ω t := by
  rw [trajectoryBonds_eq_iff_mem]
  constructor
  · suffices hmem : ∀ b, Relation.ReflTransGen (BondAdjacent ω) (physicalBond s) b →
        b ∈ trajectoryBonds ω s from hmem _
    intro b h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih => exact (adjacent_preserves_mem ω s hstep).mp ih
  · rintro ⟨n, hn⟩
    rw [← hn]
    exact connected_stateAtInt ω s n

/-- Connectivity through kept bonds in the matching graph. Every edge lies in
the kept set; the length-zero witness is allowed at every vertex. -/
def ConnectedWithin (ω : Environment d) (kept : Set (PhysicalBond d)) :
    PhysicalBond d → PhysicalBond d → Prop :=
  Relation.ReflTransGen (fun a b => a ∈ kept ∧ b ∈ kept ∧ BondAdjacent ω a b)

/-- Observing an increasing domain eventually captures each finite connection
between full matching components. The hypothesis only requires eventual
inclusion of each individual bond. -/
theorem eventually_connectedWithin_iff (ω : Environment d)
    (kept : ℕ → Set (PhysicalBond d)) (hexhaust : ∀ s : State d, ∀ᶠ n in atTop, physicalBond s ∈ kept n)
    (a b : PhysicalBond d) : ∀ᶠ n in atTop,
    ConnectedWithin ω (kept n) a b ↔ Relation.ReflTransGen (BondAdjacent ω) a b := by
  classical
  by_cases hab : Relation.ReflTransGen (BondAdjacent ω) a b
  · have hkeep : ∀ᶠ n in atTop, ConnectedWithin ω (kept n) a b := by
      induction hab with
      | refl => exact Eventually.of_forall fun _ => Relation.ReflTransGen.refl
      | @tail c b _ hcb ih =>
        have hends : ∀ᶠ n in atTop, c ∈ kept n ∧ b ∈ kept n := by
          obtain ⟨s, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := hcb
          · exact (hexhaust s).and (hexhaust (step ω s))
          · exact (hexhaust (step ω s)).and (hexhaust s)
        filter_upwards [ih, hends] with n hc hn
        exact hc.tail ⟨hn.1, hn.2, hcb⟩
    exact hkeep.mono fun _ h => ⟨fun _ => hab, fun _ => h⟩
  · refine Eventually.of_forall fun n => ⟨?_, fun h => (hab h).elim⟩
    intro h
    clear hab
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail hstep.2.2

/-- On a finite observation set, activity and the component partition stabilize
simultaneously. In particular the partition restricted to active observed
bonds eventually identifies exactly the infinite components meeting it. -/
theorem eventually_observations_stabilize (ω : Environment d)
    (kept : ℕ → Set (PhysicalBond d)) (hfinite : ∀ n, (kept n).Finite)
    (hexhaust : ∀ s : State d, ∀ᶠ n in atTop, physicalBond s ∈ kept n) (observed : Finset (State d)) :
    ∀ᶠ n in atTop,
      (∀ s ∈ observed, Active ω (kept n) s ↔ Nonreturning ω s) ∧
      (∀ s ∈ observed, ∀ t ∈ observed,
        ConnectedWithin ω (kept n) (physicalBond s) (physicalBond t) ↔
          trajectoryBonds ω s = trajectoryBonds ω t) :=
  ((eventually_all_finset observed).mpr fun s _ =>
    eventually_active_iff_nonreturning ω kept hfinite hexhaust s).and
      ((eventually_all_finset observed).mpr fun s _ =>
        (eventually_all_finset observed).mpr fun t _ =>
          (eventually_connectedWithin_iff ω kept hexhaust (physicalBond s) (physicalBond t)).mono
            fun _ h => h.trans (bondConnected_iff_trajectoryBonds_eq ω s t))

end LorentzMirror.Retention
