import LorentzMirror.Foundation.Orbit
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace LorentzMirror.Retention

open scoped Classical BigOperators

variable {d M : ℕ}

/-- A bond-simple linked physical trail. The matching need not be
followed at marked sites for this deterministic count. -/
structure LinkedBondTrail (d M : ℕ) where
  state : Fin (M+1) → State d
  linked : ∀ t : Fin M, (state t.succ).1 = (reverseState (state t.castSucc)).1
  simple : Function.Injective fun t => physicalBond (state t)

namespace LinkedBondTrail

noncomputable def visits (trail : LinkedBondTrail d M) (x : Site d) : Finset (Fin M) :=
  Finset.univ.filter fun t => (trail.state t.succ).1 = x

private def incidenceIndex (t : Fin M) (b : Bool) : Fin (M+1) :=
  if b then t.succ else t.castSucc

private def visitIncidence (trail : LinkedBondTrail d M) (t : Fin M) (b : Bool) : State d :=
  if b then trail.state t.succ else reverseState (trail.state t.castSucc)

private theorem visitIncidence_physicalBond (trail : LinkedBondTrail d M) (t : Fin M) (b : Bool) :
    physicalBond (trail.visitIncidence t b) = physicalBond (trail.state (incidenceIndex t b)) := by
  cases b <;> simp [visitIncidence,incidenceIndex]

private theorem visitIncidence_site (trail : LinkedBondTrail d M) (t : Fin M) (b : Bool) :
    (trail.visitIncidence t b).1 = (trail.state t.succ).1 := by
  cases b <;> simp [visitIncidence,trail.linked t]

private theorem visitIncidence_inj (trail : LinkedBondTrail d M) :
    Function.Injective (fun q : Fin M × Bool => trail.visitIncidence q.1 q.2) := by
  rintro ⟨s,b⟩ ⟨t,c⟩ h
  have hi : incidenceIndex s b = incidenceIndex t c := trail.simple
    ((trail.visitIncidence_physicalBond s b).symm.trans
      ((congrArg physicalBond h).trans (trail.visitIncidence_physicalBond t c)))
  cases b <;> cases c
  · have he : s = t := Fin.ext (congrArg (Fin.val : Fin (M+1) → ℕ) hi)
    exact Prod.ext he rfl
  · have hj : s.castSucc = t.succ := hi
    have hk : reverseState (trail.state s.castSucc) = trail.state t.succ := h
    rw [← hj] at hk
    exact (reverseState_ne _ hk).elim
  · have hj : s.succ = t.castSucc := hi
    have hk : trail.state s.succ = reverseState (trail.state t.castSucc) := h
    rw [← hj] at hk
    exact (reverseState_ne _ hk.symm).elim
  · have he : s = t := Fin.ext (Nat.succ.inj (congrArg Fin.val hi))
    exact Prod.ext he rfl

/-- Every observed visit uses two distinct ports of its site.
Along a bond-simple trail there can be at most d such visits at
a single site. -/
theorem visits_card_le (trail : LinkedBondTrail d M) (x : Site d) :
    (trail.visits x).card ≤ d := by
  let f (z : ↥(trail.visits x) × Bool) := (trail.visitIncidence z.1.val z.2).2
  have hf : Function.Injective f := by
    intro u v h
    have he (w : ↥(trail.visits x) × Bool) : (trail.visitIncidence w.1.val w.2).1 = x :=
      (trail.visitIncidence_site w.1.val w.2).trans (Finset.mem_filter.mp w.1.property).2
    have hstate : trail.visitIncidence u.1.val u.2 = trail.visitIncidence v.1.val v.2 :=
      Prod.ext ((he u).trans (he v).symm) h
    have hu := trail.visitIncidence_inj (a₁ := (u.1.val,u.2)) (a₂ := (v.1.val,v.2)) hstate
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hu)) (congrArg (Prod.snd : Fin M × Bool → Bool) hu)
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,Port] at hc
  simp only [Fintype.card_fin] at hc
  omega

/-- A decision word branches at most d times for each distinct
marked site of its bond-simple prefix. -/
theorem markedVisits_card_le (trail : LinkedBondTrail d M) (marked : Site d → Prop) :
    ((Finset.univ : Finset (Fin M)).filter fun t => marked (trail.state t.succ).1).card ≤
      d*((Finset.univ.image (fun t : Fin M => (trail.state t.succ).1)).filter marked).card := by
  let sites := (Finset.univ.image (fun t : Fin M => (trail.state t.succ).1)).filter marked
  have he : (∑ x ∈ sites, (trail.visits x).card) =
      ((Finset.univ : Finset (Fin M)).filter fun t => marked (trail.state t.succ).1).card := by
    unfold visits
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    congr 1
    ext t
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,sites]
    constructor
    · rintro ⟨_,h⟩
      exact h
    · intro h
      exact ⟨Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩,h⟩
  rw [← he]
  refine (Finset.sum_le_sum (g := fun _ => d) (fun x _ => trail.visits_card_le x)).trans_eq ?_
  simp [Nat.mul_comm,sites]

end LinkedBondTrail
end LorentzMirror.Retention
