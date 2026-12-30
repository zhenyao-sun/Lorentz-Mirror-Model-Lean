import LorentzMirror.Escape.Retention.Trail
import LorentzMirror.Escape.Retention.Predictable
import Mathlib.Data.Fintype.Card

namespace LorentzMirror.Retention

open scoped Classical

/-- Before a physical bond repeats, a fixed site can be encountered only
a bounded number of times. Its outgoing ports separate those visits. -/
theorem site_encounter_card_le_ports {d n : ℕ} (ω : Environment d) (s : State d)
    (x : Site d)
    (htrail : Function.Injective (fun k : Fin n => physicalBond (stateAt ω s k))) :
    (Finset.univ.filter fun k : Fin n => (stateAt ω s k).1 = x).card ≤ Fintype.card (Port d) := by
  let A := {k : Fin n // (stateAt ω s k).1 = x}
  let f : A → Port d := fun k => (stateAt ω s k.val).2
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply htrail
    exact congrArg physicalBond (Prod.ext (a.property.trans b.property.symm) h)
  simpa only [A, Fintype.card_subtype] using Fintype.card_le_of_injective f hf


/-- A run stopped at its first return, or earlier, cannot repeat any
physical bond strictly before stopping. -/
theorem before_firstReturn_bond_injective {d n : ℕ} (ω : Environment d) (s : State d)
    (hstop : ∀ k, 0 < k → k < n → stateAt ω s k ≠ s) :
    Function.Injective (fun k : Fin n => physicalBond (stateAt ω s k)) := by
  have hlt (i j : Fin n) (hij : i.val < j.val) :
      physicalBond (stateAt ω s i.val) ≠ physicalBond (stateAt ω s j.val) := by
    intro h
    let k := j.val - i.val
    have hsum : i.val + k = j.val := by omega
    have hc : stateAt ω (stateAt ω s i.val) k = stateAt ω s i.val := by
      apply (physicalBond_stateAt_eq_iff ω (stateAt ω s i.val) k).mp
      rw [← stateAt_add, hsum, h]
    have hr : stateAt ω s k = s := stateAt_injective ω i.val (by
      change stateAt ω (stateAt ω s k) i.val = stateAt ω s i.val
      rwa [← stateAt_add, Nat.add_comm _ i.val, stateAt_add])
    exact hstop k (by omega) (by have := j.isLt; omega) hr
  intro i j h
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · exact (hlt i j hij h).elim
  · exact Fin.ext hij
  · exact (hlt j i hij h.symm).elim

theorem before_firstReturn_site_encounter_card_le_ports {d n : ℕ}
    (ω : Environment d) (s : State d) (x : Site d)
    (hstop : ∀ k, 0 < k → k < n → stateAt ω s k ≠ s) :
    (Finset.univ.filter fun k : Fin n => (stateAt ω s k).1 = x).card ≤ Fintype.card (Port d) :=
  site_encounter_card_le_ports ω s x (before_firstReturn_bond_injective ω s hstop)

/-- Along each straight piece the varying coordinate is injective. With a
fixed old-coordinate list, that piece can meet at most one coincidence
opportunity for each listed coordinate. Summing over pieces gives the
deterministic part of the padded query budget. -/
theorem straight_piece_coincidence_budget
    {P C : Type*} [Fintype P] [DecidableEq C]
    {I : P → Type*} [∀ p, Fintype (I p)]
    (coord : ∀ p, I p → C) (old : P → Finset C) (K : ℕ)
    (hinj : ∀ p, Function.Injective (coord p)) (hsize : ∀ p, (old p).card ≤ K) :
    ∑ p, (Finset.univ.filter fun i : I p => coord p i ∈ old p).card ≤
      Fintype.card P * K := by
  calc
    _ ≤ ∑ p : P, K := by
      apply Finset.sum_le_sum
      intro p _
      let A := {i : I p // coord p i ∈ old p}
      let f : A → ↥(old p) := fun i => ⟨coord p i.val,i.property⟩
      have hf : Function.Injective f := fun _ _ h => Subtype.ext (hinj p (congrArg Subtype.val h))
      have hp := Fintype.card_le_of_injective f hf
      exact (by simpa only [A, Fintype.card_subtype, Fintype.card_coe] using hp :
        (Finset.univ.filter fun i : I p => coord p i ∈ old p).card ≤ (old p).card).trans (hsize p)
    _ = _ := by simp

end LorentzMirror.Retention
