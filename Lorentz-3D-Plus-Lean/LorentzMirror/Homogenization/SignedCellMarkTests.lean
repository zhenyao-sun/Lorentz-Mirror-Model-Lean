import LorentzMirror.Homogenization.SignedCellLineSymmetry
import LorentzMirror.Homogenization.MarkedCellStability

open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open scoped Classical

namespace LorentzMirror.Homogenization

variable {B d : ℕ} [NeZero B]

/-- Original marks are read at the transformed site without changing
the mark flag, even when the matching at that site is straight. -/
theorem signedMarkedEnvironment_mark (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (f : Site d → Bool × Matching d) (x : Site d) :
    (signedMarkedEnvironment B e flip f (signedCellSite B e flip x)).1 = (f x).1 := by
  rw [← signedCellSiteEquiv_apply]
  simp [signedMarkedEnvironment]

/-- Exact transport of the line mark cap under the finite-coordinate
axis reversal and the original marked-field action. -/
theorem signedCellLine_markCount (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (f : Site d → Bool × Matching d) (q : Site d) (L : CellLine d B) :
    ((Finset.univ.filter fun k : Fin B => (signedMarkedEnvironment B e flip f
      ((signedCellLine e flip L).site (gridCellCorner B (signedCellName e flip q)) k)).1 = true).card) =
    ((Finset.univ.filter fun k : Fin B => (f (L.site (gridCellCorner B q) k)).1 = true).card) := by
  let S := signedAxisOffset (B := B) flip (e L.axis)
  let old (k : Fin B) := (f (L.site (gridCellCorner B q) k)).1 = true
  let new (k : Fin B) := (signedMarkedEnvironment B e flip f
      ((signedCellLine e flip L).site (gridCellCorner B (signedCellName e flip q)) k)).1 = true
  have h (k : Fin B) : new (S k) ↔ old k := by
    change (signedMarkedEnvironment B e flip f ((signedCellLine e flip L).site
      (gridCellCorner B (signedCellName e flip q)) (S k))).1 = true ↔ _
    rw [← signedCellLine_site,signedMarkedEnvironment_mark]
  have he : (Finset.univ.filter new) = (Finset.univ.filter old).image S := by
    ext k
    obtain ⟨u,rfl⟩ := S.surjective k
    simp [S.injective.eq_iff,h]
  change (Finset.univ.filter new).card = (Finset.univ.filter old).card
  rw [he,Finset.card_image_of_injective _ S.injective]

/-- Complete lines are described in both signed directions, so the
axial reflection changes neither the test nor the complete-line count. -/
theorem signedCellLine_complete_iff (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (q : Site d) (L : CellLine d B) (old new : State d → Prop)
    (hact : ∀ a, new (signedCellState B e flip a) ↔ old a) :
    signedCellLine e flip L ∈ completeMarkedLines B (gridCellCorner B (signedCellName e flip q)) new ↔
      L ∈ completeMarkedLines B (gridCellCorner B q) old := by
  let S := signedAxisOffset (B := B) flip (e L.axis)
  let side (s : Bool) := if flip (e L.axis) then !s else s
  have hSide : Function.Surjective side := by
    intro s
    use side s
    cases h : flip (e L.axis) <;> simp [side,h]
  have hmap (k : Fin B) (s : Bool) :
      signedCellState B e flip (L.site (gridCellCorner B q) k,L.axis,s) =
        ((signedCellLine e flip L).site (gridCellCorner B (signedCellName e flip q)) (S k),
          (signedCellLine e flip L).axis,side s) := by
    apply Prod.ext
    · change signedCellSiteEquiv B e flip (L.site (gridCellCorner B q) k) = _
      rw [signedCellSiteEquiv_apply,signedCellLine_site]
    · rfl
  simp only [completeMarkedLines,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h k s
    exact (hact _).mp (hmap k s ▸ h (S k) (side s))
  · intro h k s
    obtain ⟨j,rfl⟩ := S.surjective k
    obtain ⟨b,rfl⟩ := hSide s
    exact hmap j b ▸ (hact _).mpr (h j b)

end LorentzMirror.Homogenization
