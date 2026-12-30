import LorentzMirror.Escape.RootLate.LinkHits
import LorentzMirror.Escape.RootLate.PhysicalRouting
import LorentzMirror.Escape.RootLate.LinkGeometry

open scoped BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Retention

variable {d : ℕ} {region : Finset (Site d)}

/-- Turn sites at which the two transverse rows of a particular
exterior hop meet. A dead link contributes no sites. -/
noncomputable def hopTurnSites (L : ExteriorLinks ↥region d) (out : GridState region) :
    Finset ↥region :=
  Finset.univ.filter fun z => ∃ a, L.move out = some a ∧ out.2.1 ≠ a.2.1 ∧
    onLine out.2.1 out.1.val z.val ∧ onLine a.2.1 a.1.val z.val

theorem hopTurnSites_card (L : ExteriorLinks ↥region d) (out : GridState region) :
    (hopTurnSites L out).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro z hz w hw
  obtain ⟨a,ha,hd,hz₁,hz₂⟩ := (Finset.mem_filter.mp hz).2
  obtain ⟨b,hb,_,hw₁,hw₂⟩ := (Finset.mem_filter.mp hw).2
  have he := Option.some.inj (ha.symm.trans hb)
  subst b
  exact Subtype.ext (transverse_link_intersection_unique hd _ _ _ _ hz₁ hz₂ hw₁ hw₂)

/-- Before a possible same-flight return, the incoming port at the
turn site can be arbitrary. The site itself is determined by the live
exterior hop and its two transverse rows. -/
noncomputable def hopTurnArrivals (L : ExteriorLinks ↥region d)
    (outgoing : Finset (GridState region)) : Finset (GridState region) :=
  (outgoing.biUnion (hopTurnSites L)).product Finset.univ

theorem hopTurnArrivals_card (L : ExteriorLinks ↥region d)
    (outgoing : Finset (GridState region)) :
    (hopTurnArrivals L outgoing).card ≤ outgoing.card * Fintype.card (Port d) := by
  change ((outgoing.biUnion (hopTurnSites L)) ×ˢ (Finset.univ : Finset (Port d))).card ≤ _
  rw [Finset.card_product,Finset.card_univ]
  apply Nat.mul_le_mul_right
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ outgoing, 1 := Finset.sum_le_sum fun out _ => hopTurnSites_card L out
    _ = _ := by simp

theorem mem_hopTurnArrivals (L : ExteriorLinks ↥region d)
    (outgoing : Finset (GridState region)) {out a z : GridState region}
    (hout : out ∈ outgoing) (ha : L.move out = some a) (haxis : out.2.1 ≠ a.2.1)
    (h₁ : onLine out.2.1 out.1.val z.1.val) (h₂ : onLine a.2.1 a.1.val z.1.val) :
    z ∈ hopTurnArrivals L outgoing :=
  Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr
    ⟨out,hout,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,ha,haxis,h₁,h₂⟩⟩,Finset.mem_univ _⟩

/-- Weighted fresh cost of turns capable of returning to the same turn
site after a transverse exterior hop. The propagated mass input is the
averaged successful-seed arrival mass. -/
theorem fresh_transverse_selfReturn_charge (L : ExteriorLinks ↥region d)
    (outgoing : Finset (GridState region)) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (mass : GridState region → ℝ) (C : ℝ) (hC : 0 ≤ C) (hM : ∀ y, mass y ≤ C) (M : ℕ) :
    (∑ n ∈ Finset.range M, ∑ y ∈ hopTurnArrivals L outgoing,
      ((propagateMass (L.kernel p))^[n] mass y) * freshTurn p y.2) ≤
        M*(outgoing.card * Fintype.card (Port d) : ℕ)*C*p :=
  fresh_link_turn_mass_le L hp mass C hC hM M _ (fun _ => hopTurnArrivals L outgoing)
    (fun _ _ => hopTurnArrivals_card L outgoing)

end LorentzMirror.Escape.RootLate
