import LorentzMirror.Escape.RootLate.ContactPotential
import LorentzMirror.Moments.SharedFaceEnergy

namespace LorentzMirror.Retention.ArrowGraph

open scoped Classical BigOperators

variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : ArrowGraph V E) {R : G.Reports} {contacts : Finset E}
    (hR : Nonempty (G.ReportCompletions R))

local notation "C" => G.contactCompression R contacts hR

/-- A signed jump uses one exact refined route, or the two exact
routes meeting at a physical contact. Its sign records which end
encodes the original signed dart. -/
structure ContactJumpPayment where
  first : (C).Label
  last : (C).Label
  junction : Option ↥contacts
  flip : Bool
  direct : junction = none → first = last
  left_leg : ∀ c, junction = some c → first = ContactCompression.arrive hR c
  right_leg : ∀ c, junction = some c → last = ContactCompression.depart hR c

variable {G hR}

private theorem payment_last_eq_of_first_eq
    {x y : G.ContactJumpPayment (contacts := contacts) hR} (hk : x.junction.isSome = y.junction.isSome)
    (he : x.first = y.first) : x.last = y.last := by
  cases hx : x.junction with
  | none =>
    have hy : y.junction = none := by cases e : y.junction <;> simp_all
    exact (x.direct hx).symm.trans (he.trans (y.direct hy))
  | some a =>
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (by simpa [hx] using hk.symm)
    have hh := (x.left_leg a hx).symm.trans (he.trans (y.left_leg b hb))
    have h := congrArg (C).graph.head hh
    rw [ContactCompression.arrive_head,ContactCompression.arrive_head] at h
    obtain rfl : a = b := Subtype.ext (Sum.inr.inj (Option.some.inj h))
    exact (x.right_leg a hx).trans (y.right_leg a hb).symm

private theorem payment_first_eq_of_last_eq
    {x y : G.ContactJumpPayment (contacts := contacts) hR} (hk : x.junction.isSome = y.junction.isSome)
    (he : x.last = y.last) : x.first = y.first := by
  cases hx : x.junction with
  | none =>
    have hy : y.junction = none := by cases e : y.junction <;> simp_all
    exact (x.direct hx).trans (he.trans (y.direct hy).symm)
  | some a =>
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (by simpa [hx] using hk.symm)
    have hh := (x.right_leg a hx).symm.trans (he.trans (y.right_leg b hb))
    have h := congrArg (C).graph.tail hh
    rw [ContactCompression.depart_tail,ContactCompression.depart_tail] at h
    obtain rfl : a = b := Subtype.ext (Sum.inr.inj (Option.some.inj h))
    exact (x.left_leg a hx).trans (y.left_leg a hb).symm

/-- Each leg carries at most one jump per pair of sign and route
kind. The opposite end is reconstructed from the degree-two contact,
so this bound is independent of the box height and route lengths. -/
theorem contactJumpPayments_charge {I D : Type*} [Fintype I]
    (p : I → G.ContactJumpPayment (contacts := contacts) hR) (dart : I ↪ D)
    (startCode endCode : (C).Label → Option D)
    (hcode : ∀ i, (if (p i).flip then endCode (p i).last else startCode (p i).first) =
      some (dart i)) (u : (V ⊕ E) → ℝ) :
    (∑ i, (grounded u ((C).graph.tail (p i).first) - grounded u ((C).graph.head (p i).last))^2) ≤
      16 * (C).graph.edgeEnergy u := by
  let slot (i : I) := ((p i).flip,(p i).junction.isSome)
  have hu (i j : I) (hs : slot i = slot j)
      (hf : (p i).first = (p j).first) (hl : (p i).last = (p j).last) : i = j := by
    have h := hcode i
    rw [show (p i).flip = (p j).flip from congrArg Prod.fst hs,hf,hl,hcode j] at h
    exact dart.injective (Option.some.inj h.symm)
  have hinjf : Function.Injective (fun i => ((p i).first,slot i)) := by
    intro i j h
    have hs : slot i = slot j := congrArg Prod.snd h
    have hf : (p i).first = (p j).first := congrArg Prod.fst h
    exact hu i j hs hf (payment_last_eq_of_first_eq (congrArg Prod.snd hs) hf)
  have hinjl : Function.Injective (fun i => ((p i).last,slot i)) := by
    intro i j h
    have hs : slot i = slot j := congrArg Prod.snd h
    have hl : (p i).last = (p j).last := congrArg Prod.fst h
    exact hu i j hs (payment_first_eq_of_last_eq (congrArg Prod.snd hs) hl) hl
  have hf := (C).graph.edgeEnergy_charge_slots (fun i => (p i).first) slot hinjf u
  have hl := (C).graph.edgeEnergy_charge_slots (fun i => (p i).last) slot hinjl u
  let drop (e : (C).Label) := grounded u ((C).graph.tail e) - grounded u ((C).graph.head e)
  have hp (i : I) :
      (grounded u ((C).graph.tail (p i).first) - grounded u ((C).graph.head (p i).last))^2 ≤
        2 * ((drop (p i).first)^2 + (drop (p i).last)^2) := by
    cases h : (p i).junction with
    | none =>
      rw [(p i).direct h]
      change (drop (p i).last)^2 ≤ 2 * ((drop (p i).last)^2 + (drop (p i).last)^2)
      nlinarith only [sq_nonneg (drop (p i).last)]
    | some c =>
      exact G.through_contact_drop hR c _ _
        ((congrArg (C).graph.head ((p i).left_leg c h)).trans (ContactCompression.arrive_head hR c))
        ((congrArg (C).graph.tail ((p i).right_leg c h)).trans (ContactCompression.depart_tail hR c)) u
  have ht := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hp i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at ht
  change (∑ i, (drop (p i).first)^2) ≤ _ at hf
  change (∑ i, (drop (p i).last)^2) ≤ _ at hl
  norm_num [Fintype.card_prod,Fintype.card_bool] at hf hl
  linarith only [ht,hf,hl]

end LorentzMirror.Retention.ArrowGraph
