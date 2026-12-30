import LorentzMirror.Moments.PhysicalInteriorFaces

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open scoped Classical
variable {d B : ℕ} [NeZero B] {V : CutVolume d} {ω : Environment d} {mark : Site d → Bool}
    {real : Finset (Site d)} (X : PhysicalCellMeans V ω mark B real)

/-- Uniform single-cell incomplete-port test, over the exact physical
transverse labels of every axis. -/
def HasFaceLoss (loss : ℕ) : Prop :=
  ∀ (i : real) (a : Fin d),
    (Finset.univ \ V.completeFacePorts ω (X.inside i) a).card ≤ loss

theorem sharedPorts_of_faceLoss {loss : ℕ} (hl : X.HasFaceLoss loss)
    (i j : real) (a : Fin d) :
    B^(d-1) - 2 * loss ≤ (X.sharedPorts i j a).card := by
  have hb := shared_complete_ports_lower (V.completeFacePorts ω (X.inside i) a)
    (V.completeFacePorts ω (X.inside j) a)
  rw [card_facePort] at hb
  exact (Nat.sub_le_sub_left (by have := hl i a; have := hl j a; omega) _).trans hb

theorem outerPorts_of_faceLoss {loss : ℕ} (hl : X.HasFaceLoss loss)
    (i : real) (a : Fin d) :
    B^(d-1) - 2 * loss ≤ (V.completeFacePorts ω (X.inside i) a).card := by
  have hb := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ
    (V.completeFacePorts ω (X.inside i) a))
  rw [Finset.card_univ, card_facePort] at hb
  have := hl i a
  omega

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans
