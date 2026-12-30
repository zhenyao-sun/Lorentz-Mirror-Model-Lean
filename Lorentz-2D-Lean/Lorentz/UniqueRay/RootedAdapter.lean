module

public import Lorentz.Rooted
public import Lorentz.UniqueRay
import all Lorentz.Rooted

@[expose] public section

namespace Lorentz.UniqueRay

open MeasureTheory

theorem hasUniqueDoubleRay_iff_rooted (ω : Config) :
    HasUniqueDoubleRay ω ↔ Lorentz.UniqueDoubleRay ω :=
  by unfold Lorentz.UniqueDoubleRay HasUniqueDoubleRay SameRay; rfl

/-- The three branches of the rooted alternative are exactly the three
last-ray hypotheses, using the same oriented orbit and root dart. -/
theorem lastRayHypotheses_iff_rooted (q : ℝ) (hq : 0 < q ∧ q < 1) :
    LastRayHypotheses q hq ↔
      (∃ K : ℝ, ∀ i : ℕ, κ q hq i ≤ K) ∧
      (∀ᵐ ω ∂iidLaw q hq, Lorentz.UniqueDoubleRay ω) ∧
      0 < iidLaw q hq {ω | ¬ Periodic ω (⟨0, .east⟩ : Dart)} :=
  ⟨fun h ↦ ⟨h.boundedPacking,
      h.unique.mono (fun w hw ↦ (hasUniqueDoubleRay_iff_rooted w).mp hw), h.rootedSurvival⟩,
    fun ⟨hK, huniq, hsurv⟩ ↦ ⟨hK,
      huniq.mono (fun w hw ↦ (hasUniqueDoubleRay_iff_rooted w).mpr hw), hsurv⟩⟩

end Lorentz.UniqueRay
