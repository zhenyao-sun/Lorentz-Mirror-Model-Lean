import LorentzMirror.Homogenization.RareRoot.GraphSources

open Filter MeasureTheory Set
open scoped unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d b : ℕ} [NeZero b]

/-- Along any fixed initial segment of a cut-root ray through which
no other cut has yet been encountered, a genuine source forces the
physical sign away from the root at every dart of that segment. -/
theorem rootedSource_forces_prefix_sign
    (rank : State d → ℕ) (hr : Function.Injective rank) (s : RootedSignedSample b d)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (a : State d) {k : ℕ} (hk : 0 < k)
    (hsource : rootedOutgoingCutSource rank a s)
    (hprefix : ∀ j, 0 < j → j < k →
      sampleCut s.1 (physicalBond (stateAt (sampleMatching s.1) (reverseState a) j)) = false)
    {m : ℕ} {t : State d}
    (hterminal : terminalReadout (sampleMatching s.1) (infiniteKept (sampleCut s.1))
      (reverseState a) = some (m,t)) :
    hasOutgoingPathWitness rank (stateAt (sampleMatching s.1) (reverseState a) k) s := by
  obtain ⟨ht,he⟩ := terminalReadout_eq_some_iff.mp hterminal
  have hkm : k ≤ m := by
    by_contra! h
    have hcut : sampleCut s.1 (physicalBond (stateAt (sampleMatching s.1) (reverseState a) m)) =
        true := by simpa [physicalBond_mem_infiniteKept] using ht.exit
    rw [hprefix m ht.positive h] at hcut
    contradiction
  let w := fullNamedPathWitness_of_traversal (sampleMatching s.1) (sampleCut s.1) a ht hk hkm
  have hsign := (rootedOutgoingCutSource_iff_terminalForward rank hr s boxes hex hterminal).mp hsource
  refine ⟨w,?_⟩
  change sharedPathForward rank s.2 a (stateAt (sampleMatching s.1) (reverseState a) m) = true
  rwa [he]

/-- Under the original law the actual two-source event fixes both
outward finite ray prefixes whenever all their preceding bonds are
kept. The readouts required for the witnesses exist almost surely. -/
theorem rootedDoubleSource_forces_two_prefix_signs_ae
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ)
    (hr : Function.Injective rank) (a : State d)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) :
    ∀ᵐ s ∂rootedSignedLaw b d p rate,
      rootedDoubleSourceProjection s ∈ doubleSourceEvent a rank →
      ∀ r : State d, (r = a ∨ r = reverseState a) → ∀ k, 0 < k →
      (∀ j, 0 < j → j < k →
        sampleCut s.1 (physicalBond (stateAt (sampleMatching s.1) (reverseState r) j)) = false) →
      hasOutgoingPathWitness rank (stateAt (sampleMatching s.1) (reverseState r) k) s := by
  filter_upwards [(rootedDoubleSourceProjection_preserves (b := b) p rate).quasiMeasurePreserving.ae
    (doubleSource_has_readouts_ae p rate hpos a)] with s hs hd r hr' k hk hprefix
  obtain ⟨n,m,c,e,hc,he⟩ := hs hd.1.1
  obtain ⟨hleft,hright⟩ := (rootedDoubleSource_iff_graphSources rank hr s boxes hex hc he).mp hd
  rcases hr' with rfl | rfl
  · exact rootedSource_forces_prefix_sign rank hr s boxes hex _ hk hleft hprefix he
  · exact rootedSource_forces_prefix_sign rank hr s boxes hex _ hk hright hprefix
      (by rwa [reverseState_reverseState])

end LorentzMirror.Homogenization
