import LorentzMirror.Escape.RootLate.SeedContinuationClear

open scoped Classical BigOperators
namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d B : ℕ}

/-- The tape is safe through the current arrival only when its
pre-query tests also pass. This matches the time at which the
frozen/fresh comparison consults the next local report. -/
noncomputable def livePreQuery (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (flightCap turnCap : ℕ)
    (s : RootFlightTape (gridRegion low forward B)) (word : List (Port d)) : Prop :=
  ∃ t, s.run low forward L flightCap turnCap word = some t ∧
    (t.arrival.1.val,t.arrival.2) ∉ t.used ∧ t.lastTurn ≠ some t.arrival.1.val

theorem livePreQuery_compatible (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ x ∈ gridRegion low forward B, x ∈ keep)
    (flightCap turnCap : ℕ) (hcap : flightCap+1 < B)
    (s : RootFlightTape (gridRegion low forward B)) (C : DepartureCylinder d)
    (word : List (Port d)) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    TapeReportInvariant L flightCap s C →
    livePreQuery low forward L flightCap turnCap s word →
    ∀ a R, routedHistory Subtype.val L s.arrival C word = some (a,R) →
      (false,Matching.straight d) ∈ R.localReport a.1.val := by
  intro L hs hw a R hr
  obtain ⟨t,ht,_,hf⟩ := hw
  obtain ⟨S,hS,hI⟩ := tapeReportInvariant_run low forward ω keep hkeep flightCap turnCap hcap s t word C hs ht
  rw [hr,Option.some.injEq,Prod.mk.injEq] at hS
  obtain ⟨ha,rfl⟩ := hS
  subst a
  exact tapeReport_preQuery L flightCap t R hI.clear hI.elapsed hI.clock hf

/-- On a seeded tape the comparison has only the pre-query tests
and the explicit repeated-query cap. The local compatibility test
is already discharged by live replay. -/
theorem seeded_rootPrefixSafe_iff (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ x ∈ gridRegion low forward B, x ∈ keep)
    (flightCap turnCap repeatCap : ℕ) (hcap : flightCap+1 < B)
    (s : RootFlightTape (gridRegion low forward B)) (C : DepartureCylinder d)
    (word : List (Port d)) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    TapeReportInvariant L flightCap s C →
    (rootPrefixSafe Subtype.val L s.arrival C
      (livePreQuery low forward L flightCap turnCap s) repeatCap word ↔
    livePreQuery low forward L flightCap turnCap s word ∧
      spentQueries Subtype.val L s.arrival C word + repeatQuery Subtype.val L s.arrival C word ≤ repeatCap) := by
  intro L hs
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  · intro h
    exact ⟨h.1,h.2,livePreQuery_compatible low forward ω keep hkeep flightCap turnCap hcap s C word hs h.1⟩

/-- Weighted comparison on the actual seeded tape and its routed
history. The explicit cap is counted before the next query. -/
theorem weighted_seededTape_comparison {J : Type*} (seeds : Finset J)
    (low : Site d) (forward : Fin d → Bool) (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ x ∈ gridRegion low forward B, x ∈ keep)
    (flightCap turnCap repeatCap : ℕ) (hcap : flightCap+1 < B)
    (s : J → RootFlightTape (gridRegion low forward B)) (C : J → DepartureCylinder d)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (terminal : J → List (Port d) → ℝ) (hterminal : ∀ j h, terminal j h ∈ Set.Icc 0 1)
    (n : ℕ) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    (∀ j, TapeReportInvariant L flightCap (s j) (C j)) →
    (∑ j ∈ seeds, frozenLeafPayoff Subtype.val L (s j).arrival (C j) p (terminal j) n []) ≤
      ∑ j ∈ seeds, (C j).mass p *
        (prefixPayoffUntil (iidDeparture Subtype.val L (s j).arrival (C j) p)
          (fun w => livePreQuery low forward L flightCap turnCap (s j) w ∧
            spentQueries Subtype.val L (s j).arrival (C j) w +
              repeatQuery Subtype.val L (s j).arrival (C j) w ≤ repeatCap)
          (terminal j) n [] + 2*p*repeatCap) := by
  intro L hI
  have he (j : J) : rootPrefixSafe Subtype.val L (s j).arrival (C j)
        (livePreQuery low forward L flightCap turnCap (s j)) repeatCap =
      fun w => livePreQuery low forward L flightCap turnCap (s j) w ∧
        spentQueries Subtype.val L (s j).arrival (C j) w +
          repeatQuery Subtype.val L (s j).arrival (C j) w ≤ repeatCap :=
    funext fun w => propext (seeded_rootPrefixSafe_iff low forward ω keep hkeep
      flightCap turnCap repeatCap hcap (s j) (C j) w (hI j))
  simpa only [he] using weighted_stopped_root_comparison seeds Subtype.val L (fun j => (s j).arrival)
    C hp (fun j => livePreQuery low forward L flightCap turnCap (s j)) repeatCap terminal hterminal n

end LorentzMirror.Escape.RootLate
