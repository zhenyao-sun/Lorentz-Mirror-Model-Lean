import LorentzMirror.Escape.RootLate.FairInactiveReportTransfer
import LorentzMirror.Escape.Retention.Multiplicity

namespace LorentzMirror.Escape.RootLate

open LorentzMirror.Retention LorentzMirror.Escape.Coefficient
open MeasureTheory
open scoped Classical

variable {d : ℕ}

private theorem adjacent_same_box_matchings {outer : Finset (Site d)} {ω ξ : Environment d}
    (he : ∀ z ∈ outer, ω z = ξ z) {a b : PhysicalBond d}
    (ha : a ∈ keptBonds outer ∅) (hb : b ∈ keptBonds outer ∅) :
    BondAdjacent ω a b ↔ BondAdjacent ξ a b := by
  have move (s : State d) (hs : physicalBond s ∈ keptBonds outer ∅) : step ω s = step ξ s := by
    exact Prod.ext rfl (congrArg (fun m : Matching d => m s.2.opposite)
      (he (reverseState s).1 (physicalBond_mem_keptBonds.mp hs).2.2))
  constructor
  · rintro ⟨s, ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩⟩
    · exact ⟨s, Or.inl ⟨h₁, (move s (h₁ ▸ ha)).symm ▸ h₂⟩⟩
    · exact ⟨s, Or.inr ⟨h₁, (move s (h₁ ▸ hb)).symm ▸ h₂⟩⟩
  · rintro ⟨s, ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩⟩
    · exact ⟨s, Or.inl ⟨h₁, (move s (h₁ ▸ ha)) ▸ h₂⟩⟩
    · exact ⟨s, Or.inr ⟨h₁, (move s (h₁ ▸ hb)) ▸ h₂⟩⟩

private theorem connected_same_box_matchings {outer : Finset (Site d)} {ω ξ : Environment d}
    (he : ∀ z ∈ outer, ω z = ξ z) (a b : PhysicalBond d) :
    ConnectedWithin ω (keptBonds outer ∅) a b ↔ ConnectedWithin ξ (keptBonds outer ∅) a b := by
  have transfer {u v : Environment d} (h : ∀ z ∈ outer, u z = v z)
      (hp : ConnectedWithin u (keptBonds outer ∅) a b) :
      ConnectedWithin v (keptBonds outer ∅) a b := by
    induction hp with
    | refl => exact .refl
    | tail _ hs ih =>
      exact ih.tail ⟨hs.1, hs.2.1, (adjacent_same_box_matchings h hs.1 hs.2.1).mp hs.2.2⟩
  exact ⟨transfer he, transfer (fun z hz => (he z hz).symm)⟩

/-- The exact finite-box observation event is a function of the
matchings in the enclosing box. This includes both activity and
connectivity, with the original lattice readout. -/
theorem observesPaths_same_box_matchings {outer : Finset (Site d)} {ω ξ : Environment d}
    (he : ∀ z ∈ outer, ω z = ξ z) (observed : Finset (State d)) (k : ℕ) :
    ObservesPaths ω (keptBonds outer ∅) observed k ↔
      ObservesPaths ξ (keptBonds outer ∅) observed k := by
  unfold ObservesPaths
  refine exists_congr fun s => and_congr (forall_congr' fun i =>
    and_congr Iff.rfl (active_same_box_matchings he (s i))) ?_
  unfold Pairwise
  exact forall_congr' fun i => forall_congr' fun j =>
    imp_congr_right fun _ => not_congr (connected_same_box_matchings he _ _)

theorem observesPaths_profile (outer : Finset (Site d)) (η : MarkedEnvironment d)
    (observed : Finset (State d)) (k : ℕ) :
    ObservesPaths (profileEnvironment outer (outer.restrict η)) (keptBonds outer ∅) observed k ↔
      ObservesPaths (matchingField η) (keptBonds outer ∅) observed k := by
  apply observesPaths_same_box_matchings
  intro z hz
  simp [profileEnvironment, matchingField, Finset.restrict, hz]

end LorentzMirror.Escape.RootLate
