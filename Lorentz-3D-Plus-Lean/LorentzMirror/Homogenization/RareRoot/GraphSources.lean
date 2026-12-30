import LorentzMirror.Homogenization.RareRoot.RootedProjection

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d b : ℕ} [NeZero b]

private theorem outgoingWitness_at_exit (rank : State d → ℕ) (hr : Function.Injective rank)
    (s : RootedSignedSample b d) (boxes : ℕ → Finset (Site d))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) (c : State d) {m : ℕ}
    (h : TerminalTraversal (sampleMatching s.1) (infiniteKept (sampleCut s.1))
      (reverseState c) m) :
    hasOutgoingPathWitness rank (stateAt (sampleMatching s.1) (reverseState c) m) s ↔
      sharedPathForward rank s.2 c (stateAt (sampleMatching s.1) (reverseState c) m) = true := by
  let ω := sampleMatching s.1
  let cut := sampleCut s.1
  let a := stateAt ω (reverseState c) m
  let w : FullNamedPathWitness ω cut a :=
    fullNamedPathWitness_of_traversal ω cut c h h.positive le_rfl
  change (∃ v : FullNamedPathWitness ω cut a, sharedPathForward rank s.2 v.first v.last = true) ↔
    sharedPathForward rank s.2 w.first w.last = true
  constructor
  · rintro ⟨v,hv⟩
    have hw := witness_eventually_sharedPhysicalForward ω cut rank hr s.2 boxes hex a w
    have hv' := witness_eventually_sharedPhysicalForward ω cut rank hr s.2 boxes hex a v
    have ha : Active ω (infiniteKept cut) a := Or.inl ⟨0, by simpa [a] using h.exit⟩
    have he : ∀ᶠ i : ℕ in atTop, sharedPathForward rank s.2 w.first w.last =
        sharedPathForward rank s.2 v.first v.last := by
      filter_upwards [hw,hv',hex a.1] with i hi hj hm
      let V := CutVolume.mk (boxes i) cut
      obtain ⟨e,he⟩ := active_siteJump_name V ω {a.1} a hm (Finset.mem_singleton_self _)
        (active_of_fewer_kept (boxKept_subset_infinite cut (boxes i)) ha)
      exact (hi {a.1} e he).symm.trans (hj {a.1} e he)
    exact he.exists.choose_spec.trans hv
  · exact fun hw => ⟨w,hw⟩

/-- The actual graph's source gate at a cut half is the forward bit
of that physical half's complete stopped path. -/
theorem rootedOutgoingCutSource_iff_terminalForward
    (rank : State d → ℕ) (hr : Function.Injective rank) (s : RootedSignedSample b d)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    {a c : State d} {m : ℕ}
    (h : terminalReadout (sampleMatching s.1) (infiniteKept (sampleCut s.1))
      (reverseState a) = some (m,c)) :
    rootedOutgoingCutSource rank a s ↔ sharedPathForward rank s.2 a c = true := by
  obtain ⟨ht,hc⟩ := terminalReadout_eq_some_iff.mp h
  subst c
  let ω := sampleMatching s.1
  let cut := sampleCut s.1
  let c := stateAt ω (reverseState a) m
  have hcut : cut (physicalBond a) = true := by
    simpa [physicalBond_mem_infiniteKept] using ht.entry
  have hne : a ≠ c := by
    symm
    intro he
    apply stateAtInt_ne_reverse ω (reverseState a) (m : ℤ)
    change c = reverseState (reverseState a)
    simpa only [reverseState_reverseState] using he
  have hrev := ht.reverse
  have hlast : stateAt ω (reverseState c) m = a := by
    rw [stateAt_reverse_end,reverseState_reverseState]
  have hw := outgoingWitness_at_exit rank hr s boxes hex c hrev
  change hasOutgoingPathWitness rank (stateAt ω (reverseState c) m) s ↔
    sharedPathForward rank s.2 c (stateAt ω (reverseState c) m) = true at hw
  rw [hlast] at hw
  change (cut (physicalBond a) = true ∧ ¬hasOutgoingPathWitness rank a s) ↔
    sharedPathForward rank s.2 a c = true
  simp only [hcut,true_and,hw,sharedPathForward_reverse rank s.2 hr hne]
  cases sharedPathForward rank s.2 a c <;> decide

/-- On two existing terminal readouts, the rare joint event is exactly
the conjunction of both graph-measurable source gates at the root. -/
theorem rootedDoubleSource_iff_graphSources
    (rank : State d → ℕ) (hr : Function.Injective rank) (s : RootedSignedSample b d)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    {a c e : State d} {n m : ℕ}
    (hc : terminalReadout (sampleMatching s.1) (infiniteKept (sampleCut s.1)) a =
      some (n,c))
    (he : terminalReadout (sampleMatching s.1) (infiniteKept (sampleCut s.1)) (reverseState a) =
      some (m,e)) :
    rootedDoubleSourceProjection s ∈ doubleSourceEvent a rank ↔
      rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank (reverseState a) s := by
  have hcr : terminalReadout (sampleMatching s.1) (infiniteKept (sampleCut s.1))
      (reverseState (reverseState a)) = some (n,c) := by simpa using hc
  rw [rootedOutgoingCutSource_iff_terminalForward rank hr s boxes hex he,
    rootedOutgoingCutSource_iff_terminalForward rank hr s boxes hex hcr]
  let ω := sampleMatching s.1
  let cut := sampleCut s.1
  have hcut : cut (physicalBond a) = true := by
    obtain ⟨ht,_⟩ := terminalReadout_eq_some_iff.mp hc
    simpa [cut,physicalBond_mem_infiniteKept] using ht.entry
  change (cut ∈ separatedCutRoot ω a ∧ ∃ n' m' c' e',
    terminalReadout ω (infiniteKept cut) a = some (n',c') ∧
    terminalReadout ω (infiniteKept cut) (reverseState a) = some (m',e') ∧
    sharedPathForward rank s.2 (reverseState a) c' = true ∧
    sharedPathForward rank s.2 a e' = true) ↔ _
  constructor
  · rintro ⟨_,n',m',c',e',hc',he',hs,ht⟩
    have hcc : c' = c := congrArg Prod.snd (Option.some.inj (hc'.symm.trans hc))
    have hee : e' = e := congrArg Prod.snd (Option.some.inj (he'.symm.trans he))
    exact ⟨hee ▸ ht,hcc ▸ hs⟩
  · rintro ⟨hs,ht⟩
    refine ⟨⟨hcut,?_⟩,n,m,c,e,hc,he,ht,hs⟩
    rintro ⟨k,hk⟩
    have hca : c = a := congrArg Prod.snd (Option.some.inj (hc.symm.trans hk))
    obtain ⟨htrav,hexit⟩ := terminalReadout_eq_some_iff.mp hc
    have hexit' : stateAt ω a n = a := hexit.trans hca
    have hlast : stateAt ω (reverseState a) n = reverseState a := by
      simpa only [hexit'] using stateAt_reverse_end ω a n
    have hreversed : TerminalTraversal ω (infiniteKept cut) (reverseState a) n := by
      simpa only [hexit,hca] using htrav.reverse
    have hread := terminalReadout_eq_some_iff.mpr ⟨hreversed,hlast⟩
    have her : e = reverseState a := congrArg Prod.snd (Option.some.inj (he.symm.trans hread))
    rw [hca] at ht
    rw [her,sharedPathForward_reverse rank s.2 hr (reverseState_ne a),ht] at hs
    contradiction

/-- The physical two-source event and the actual graph's pair of
source gates agree under the original signed retained-grid law. -/
theorem rootedDoubleSource_iff_graphSources_ae (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (rank : State d → ℕ) (hr : Function.Injective rank) (a : State d)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) :
    ∀ᵐ s ∂rootedSignedLaw b d p rate,
      rootedDoubleSourceProjection s ∈ doubleSourceEvent a rank ↔
        rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank (reverseState a) s := by
  filter_upwards [(rootedDoubleSourceProjection_preserves (b := b) p rate).quasiMeasurePreserving.ae
    (doubleSource_has_readouts_ae p rate hpos a)] with s hs
  by_cases ha : sampleCut s.1 (physicalBond a) = true
  · obtain ⟨n,m,c,e,hc,he⟩ := hs ha
    exact rootedDoubleSource_iff_graphSources rank hr s boxes hex hc he
  · exact ⟨fun h => (ha h.1.1).elim,fun h => (ha h.1.1).elim⟩

/-- Exact probability of the graph-measurable two-source condition
that occurs in the stopped-walk covariance argument. -/
theorem rootedGraphDoubleSource_mass_real (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (rank : State d → ℕ) (hr : Function.Injective rank) (a : State d)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) :
    (rootedSignedLaw b d p rate).real
        {s | rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank (reverseState a) s} =
    (rate : ℝ) / 4 * ((environmentLaw d p).real {ω | Nonreturning ω a} +
      ∫ ω, 1 - (1 - (rate : ℝ)) ^ (circuitLength a ω - 1)
        ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω a})) := by
  have he : (rootedDoubleSourceProjection (b := b) ⁻¹' doubleSourceEvent a rank)
      =ᵐ[rootedSignedLaw b d p rate]
        {s | rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank (reverseState a) s} :=
    (rootedDoubleSource_iff_graphSources_ae p rate hpos rank hr a boxes hex).mono
      fun _ h => propext h
  rw [Measure.real,← measure_congr he]
  exact rootedDoubleSourceEvent_mass_real (b := b) p rate hpos a rank

end LorentzMirror.Homogenization
