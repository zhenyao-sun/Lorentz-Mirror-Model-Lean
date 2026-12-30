import LorentzMirror.Escape.RootLate.PhysicalContactGraph
import LorentzMirror.Escape.Retention.BalancedEnergy

namespace LorentzMirror.Retention.ArrowGraph

open scoped Classical BigOperators

universe u v

variable {V : Type v} {E : Type u} [Fintype E] [DecidableEq V]

/-- A labelled route contributes its own endpoint drop, with the
original boundary value zero. Charge at most one occurrence per
edge and slot. -/
theorem edgeEnergy_charge_slots (G : ArrowGraph V E) {I S : Type*} [Fintype I] [Fintype S]
    (edge : I → E) (slot : I → S) (h : Function.Injective (fun i => (edge i,slot i)))
    (u : V → ℝ) :
    (∑ i, (grounded u (G.tail (edge i)) - grounded u (G.head (edge i)))^2) ≤
      (Fintype.card S : ℝ)*G.edgeEnergy u := by
  let f (e : E) := (grounded u (G.tail e) - grounded u (G.head e))^2
  calc
    _ = ∑ i, f (edge i) := rfl
    _ ≤ ∑ z : E × S, f z.1 := by
      let g := fun i => (edge i,slot i)
      rw [← Finset.sum_image (f := fun z : E × S => f z.1) (s := Finset.univ) (fun _ _ _ _ he => h he)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      rfl

variable [DecidableEq E] (G : ArrowGraph V E) {R : G.Reports} {contacts : Finset E}
    (hR : Nonempty (G.ReportCompletions R))

/-- Energy can be charged using the actual start label of each
reported segment. Uniqueness or bounded multiplicity of these labels
transfers to the refined graph. -/
theorem contactEnergy_charge_of_starts
    {I S : Type*} [Fintype I] [Fintype S]
    (edge : I → (G.contactCompression R contacts hR).Label) (slot : I → S)
    (first : I → E ⊕ E)
    (hfirst : ∀ i, ((G.contactCompression R contacts hR).route (edge i)).head? = some (first i))
    (huniq : Function.Injective (fun i => (first i,slot i)))
    (u : (V ⊕ E) → ℝ) :
    let C := G.contactCompression R contacts hR
    (∑ i, (grounded u (C.graph.tail (edge i)) - grounded u (C.graph.head (edge i)))^2) ≤
      (Fintype.card S : ℝ)*C.graph.edgeEnergy u := by
  apply edgeEnergy_charge_slots _ edge slot _ u
  intro i j h
  have he : edge i = edge j := congrArg Prod.fst h
  have hf : first i = first j := Option.some.inj ((hfirst i).symm.trans
    ((congrArg (fun e => ((G.contactCompression R contacts hR).route e).head?) he).trans (hfirst j)))
  exact huniq (Prod.ext hf (congrArg (fun q : (G.contactCompression R contacts hR).Label × S => q.2) h))

/-- A physical cell interval crossing a retained face incurs exactly
the two route drops on either side of that contact. The estimate
uses no comparison involving the length of any compressed route. -/
theorem through_contact_drop (e : ↥contacts)
    (before after : (G.contactCompression R contacts hR).Label)
    (hb : (G.contactCompression R contacts hR).graph.head before = some (.inr e.val))
    (ha : (G.contactCompression R contacts hR).graph.tail after = some (.inr e.val))
    (u : (V ⊕ E) → ℝ) :
    let C := G.contactCompression R contacts hR
    (grounded u (C.graph.tail before) - grounded u (C.graph.head after))^2 ≤
      2 * ((grounded u (C.graph.tail before) - grounded u (C.graph.head before))^2 +
        (grounded u (C.graph.tail after) - grounded u (C.graph.head after))^2) := by
  intro C
  change C.graph.head before = some (.inr e.val) at hb
  change C.graph.tail after = some (.inr e.val) at ha
  rw [hb,ha]
  change (grounded u (C.graph.tail before) - grounded u (C.graph.head after))^2 ≤
    2*((grounded u (C.graph.tail before)-u (.inr e.val))^2 +
      (u (.inr e.val)-grounded u (C.graph.head after))^2)
  nlinarith only [sq_nonneg (grounded u (C.graph.tail before) - 2*u (.inr e.val) +
    grounded u (C.graph.head after))]

/-- Simultaneously charge the two legs at every distinct selected contact.
A route may be charged at its head and at its tail. These are the only
possible duplications for this family. -/
theorem contactPairs_energy_charge {I : Type*} [Fintype I]
    (face : I ↪ ↥contacts) (u : (V ⊕ E) → ℝ) :
    let C := G.contactCompression R contacts hR
    let before := fun i => ContactCompression.arrive hR (face i)
    let after := fun i => ContactCompression.depart hR (face i)
    (∑ i, (grounded u (C.graph.tail (before i)) -
      grounded u (C.graph.head (after i)))^2) ≤ 4 * C.graph.edgeEnergy u := by
  intro C before after
  have hb (i : I) : C.graph.head (before i) = some (.inr (face i).val) :=
    ContactCompression.arrive_head hR (face i)
  have ha (i : I) : C.graph.tail (after i) = some (.inr (face i).val) :=
    ContactCompression.depart_tail hR (face i)
  have hinjb : Function.Injective before := by
    intro i j h
    have he := (hb i).symm.trans ((congrArg C.graph.head h).trans (hb j))
    exact face.injective (Subtype.ext (Sum.inr.inj (Option.some.inj he)))
  have hinja : Function.Injective after := by
    intro i j h
    have he := (ha i).symm.trans ((congrArg C.graph.tail h).trans (ha j))
    exact face.injective (Subtype.ext (Sum.inr.inj (Option.some.inj he)))
  have chargeB := edgeEnergy_charge_slots C.graph before (fun _ => ()) (fun i j h =>
    hinjb (congrArg Prod.fst h)) u
  have chargeA := edgeEnergy_charge_slots C.graph after (fun _ => ()) (fun i j h =>
    hinja (congrArg Prod.fst h)) u
  have ht := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ =>
    G.through_contact_drop hR (face i) (before i) (after i) (hb i) (ha i) u)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at ht
  simp only [Fintype.card_unit,Nat.cast_one,one_mul] at chargeB chargeA
  linarith only [ht,chargeB,chargeA]

end LorentzMirror.Retention.ArrowGraph
