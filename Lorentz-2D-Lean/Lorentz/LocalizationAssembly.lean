module

public import Lorentz.RetentionMeasuredSignGeometry
public import Lorentz.UniqueRay.ActualAnnulusMap
public import Lorentz.UniqueRay.MeasuredRetentionSign
public import Lorentz.UniqueRay.RootedAdapter
public import Lorentz.RootedLossClosure
import all Lorentz.Rooted

@[expose] public section

namespace Lorentz

open Filter MeasureTheory

/-- The rooted alternative and the last-ray contradiction give the exact
iid all-circuits event from transport growth, annular loss, and the
deterministic comparisons for the retained sign. -/
theorem ae_allCircuits_of_transport_loss_and_retainedSignGeometry
    (q : ℝ) (hq : 0 < q ∧ q < 1) {c C a D : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hD : 0 < D)
    (htransport : ∀ n : ℕ, κ q hq n ≤ D * (1 + n * Real.log (2 + n)))
    (hloss : ∀ᶠ n in atTop,
      c / κ q hq (n + 1) *
        (rootedExitProb q hq (n + 1) - C * Real.exp (-a * κ q hq (n + 1))) ≤
        rootedExitProb q hq n - rootedExitProb q hq (n + 1))
    (code : Dart ↪ ℕ) (hGeom : UniqueRay.RetainedSignGeometry code) :
    ∀ᵐ ω ∂iidLaw q hq, AllCircuits ω := by
  rcases localization_or_unique_ray_of_transport_and_loss q hq hc ha hD htransport hloss with
    hlocal | hrooted
  · exact hlocal
  · have h := (UniqueRay.lastRayHypotheses_iff_rooted q hq).mpr hrooted
    exact (h.false_of_enclosures_and_retainedSignGeometry code
      (fun e f ↦ h.ae_no_unbounded_enclosingCircuits e f) hGeom).elim

/-- The checked sign geometry and enclosure theorem exclude the last-ray
hypotheses on the original iid law. -/
theorem UniqueRay.LastRayHypotheses.impossible {q : ℝ} {hq : 0 < q ∧ q < 1}
    (h : UniqueRay.LastRayHypotheses q hq) : False := by
  let : Encodable Dart := Encodable.ofCountable Dart
  let code : Dart ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
  exact h.false_of_enclosures_and_retainedSignGeometry code h.ae_no_unbounded_enclosingCircuits
    (UniqueRay.actualRetainedSignGeometry code)

/-- Bounded packing alone suffices for the exact iid all-circuits event.
Positive rooted survival would force a unique double ray and contradict
the last-ray exclusion. -/
theorem ae_allCircuits_of_boundedPacking
    (q : ℝ) (hq : 0 < q ∧ q < 1) (hbounded : ∃ B : ℝ, ∀ n, κ q hq n ≤ B) :
    ∀ᵐ ω ∂iidLaw q hq, AllCircuits ω := by
  have hn : 0 ≤ rootedInfiniteProb q hq := by
    unfold rootedInfiniteProb
    exact measureReal_nonneg
  rcases hn.eq_or_lt with hzero | hpos
  · exact localization_of_rootedInfiniteProb_zero q hq hzero.symm
  · have hunique := ae_uniqueDoubleRay_of_rootedInfiniteProb_pos q hq hpos
      (ae_atMostOne_of_boundedPacking q hq hbounded)
    have hpos' : 0 < iidLaw q hq {ω | ¬ Periodic ω (⟨0, .east⟩ : Dart)} := by
      unfold rootedInfiniteProb at hpos
      exact (ENNReal.toReal_pos_iff.mp hpos).1
    have hlast := (UniqueRay.lastRayHypotheses_iff_rooted q hq).mpr ⟨hbounded, hunique, hpos'⟩
    exact hlast.impossible.elim

/-- The exact iid all-circuits event from the two rooted quantitative
inputs. Both the enclosure and retained-sign requirements are discharged
by the checked last-ray exclusion. -/
theorem ae_allCircuits_of_transport_and_loss
    (q : ℝ) (hq : 0 < q ∧ q < 1) {c C a D : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hD : 0 < D)
    (htransport : ∀ n : ℕ, κ q hq n ≤ D * (1 + n * Real.log (2 + n)))
    (hloss : ∀ᶠ n in atTop,
      c / κ q hq (n + 1) *
        (rootedExitProb q hq (n + 1) - C * Real.exp (-a * κ q hq (n + 1))) ≤
        rootedExitProb q hq n - rootedExitProb q hq (n + 1)) :
    ∀ᵐ ω ∂iidLaw q hq, AllCircuits ω := by
  rcases localization_or_unique_ray_of_transport_and_loss q hq hc ha hD htransport hloss with
    hlocal | hrooted
  · exact hlocal
  · exact ((UniqueRay.lastRayHypotheses_iff_rooted q hq).mpr hrooted).impossible.elim

/-- The iid all-circuits conclusion from the packing growth estimate.
The annular loss and the exclusion of a last double ray hold for the
same iid law. -/
theorem ae_allCircuits_of_transport
    (q : ℝ) (hq : 0 < q ∧ q < 1)
    (htransport : ∃ D : ℝ, ∀ n : ℕ, κ q hq n ≤ D * (1 + n * Real.log (2 + n))) :
    ∀ᵐ ω ∂iidLaw q hq, AllCircuits ω := by
  obtain ⟨D,hD⟩ := htransport
  have hDpos : 0 < D := zero_lt_one.trans_le ((one_le_κ q hq 0).trans (by simpa using hD 0))
  obtain ⟨c,C,hc,_,hloss⟩ := rootedLoss_eventually q hq
  exact ae_allCircuits_of_transport_and_loss q hq hc hc hDpos hD hloss

end Lorentz
