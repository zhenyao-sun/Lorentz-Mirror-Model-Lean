import LorentzMirror.Escape.RootLate.SeedContinuationClear
import LorentzMirror.Escape.RootLate.LinkedSeedEligibility

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d B : ℕ} {region : Finset (Site d)}

theorem linkedAnswer_record (L : ExteriorLinks ↥region d) (start : GridState region)
    (η : MarkedEnvironment d) (N : ℕ) :
    η ∈ linkedRecord L start (linkedAnswer L start η) N := by
  intro n _ a ha
  simp [linkedAnswer,ha]

theorem linkedReportMarks_eq_knownMarks (L : ExteriorLinks ↥region d)
    (start : GridState region) (η : MarkedEnvironment d) (N : ℕ) :
    linkedReportMarks L start (linkedAnswer L start η) N = linkedKnownMarks L start η N := by
  unfold linkedReportMarks linkedKnownMarks
  apply Finset.biUnion_congr rfl
  intro n hn
  have he := linkedRecord_state_eq L start (linkedAnswer_record L start η N) n
    (Finset.mem_range.mp hn).le
  rw [← he]
  cases hs : linkedState L start η n with
  | none => simp [linkedAnswer,hs,Option.filter]
  | some a => by_cases h : (η a.1.val).1 = true <;> simp [linkedAnswer,hs,Option.filter,h]

theorem linkedAnswer_valid (L : ExteriorLinks ↥region d) (start : GridState region)
    (η : MarkedEnvironment d) (hη : ValidMarks η) (n : ℕ)
    (hb : (linkedAnswer L start η n).1 = false) :
    (linkedAnswer L start η n).2 = Matching.straight d := by
  unfold linkedAnswer at hb ⊢
  cases hs : linkedState L start η n with
  | none => rfl
  | some a => exact hη a.1.val (by simpa [hs] using hb)

/-- The opening tape and report now use the full actual marks and
used rows of the preceding linked traversal, together with the
prescribed successful seed vector. -/
theorem actualSeedTape_initial (hd : 0 < d) (axis : Fin d ≃ Fin d)
    (x : Site d) (forward : Fin d → Bool) (len : Fin d → ℕ) (h : ∀ j, 0 < len j)
    (last : Fin d) (hlast : last ≠ ⟨0,hd⟩)
    (low : Site d) (boxSign : Fin d → Bool) (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ gridRegion low boxSign B, z ∈ keep)
    (start arrival : GridState (gridRegion low boxSign B))
    (η : MarkedEnvironment d) (hη : ValidMarks η) (N cap : ℕ) (incoming : Port d) :
    let L := physicalExteriorLinksWithin (gridRegion low boxSign B) ω keep
    let v := trialPort axis forward ⟨0,hd⟩
    let answer := linkedAnswer L start η
    arrival.2 = v.opposite →
    arrival.1.val = seedEndpoint x axis forward len + v.displacement →
    (∀ z ∈ linkedKnownMarks L start η N,
      z (axis last) ≠ seedEndpoint x axis forward len (axis last)) →
    (∀ n ≤ cap, seedEndpoint x axis forward len + (n+1) • v.displacement ∈ gridRegion low boxSign B) →
    TapeReportInvariant L cap
      (seededTape axis x forward len h L start answer N arrival (linkedUsedRows L start η N))
      (successfulSeedRecord axis x forward incoming ⟨0,hd⟩ len h
        (linkedDepartureCylinder L start answer N)) := by
  intro L v answer hvel hx hnew hroom
  apply seededTape_physical_initial hd axis x forward len h last hlast low boxSign ω keep hkeep
    start arrival answer N cap (linkedUsedRows L start η N) incoming
    (fun n _ hb => linkedAnswer_valid L start η hη n hb) hvel hx _ hroom
  intro z hz
  apply hnew z
  rw [← linkedReportMarks_eq_knownMarks L start η N]
  exact hz


noncomputable def linkedOldLinePairs (L : ExteriorLinks ↥region d)
    (start : GridState region) (η : MarkedEnvironment d) (N : ℕ) :
    Finset (Fin d × Site d) :=
  (linkedUsedRows L start η N).image fun l => (l.axis,l.base)

/-- Every previously queried site is covered by one of the actual
incoming rows in the old record. -/
theorem linkedOldLinePairs_cover (L : ExteriorLinks ↥region d)
    (start : GridState region) (η : MarkedEnvironment d) (N : ℕ)
    (z : Site d) (hz : z ∈ linkedSites L start (linkedAnswer L start η) N) :
    ∃ row ∈ linkedOldLinePairs L start η N, onLine row.1 row.2 z := by
  obtain ⟨n,hn,hz⟩ := Finset.mem_biUnion.mp hz
  have he := linkedRecord_state_eq L start (linkedAnswer_record L start η N) n
    (Finset.mem_range.mp hn).le
  rw [← he] at hz
  cases hs : linkedState L start η n with
  | none => simp [hs] at hz
  | some a =>
    simp only [hs,Option.map_some,Option.toFinset_some,Finset.mem_singleton] at hz
    have hm : incidenceLine a ∈ linkedUsedRows L start η N := Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨n,hn,by simp [hs]⟩)
    exact ⟨_,Finset.mem_image.mpr ⟨incidenceLine a,hm,rfl⟩,hz ▸ incidenceLine_contains a⟩

/-- The actual eligibility predicate supplies the starting geometric
conditions used by the seed trial and its weighted start law. -/
theorem linkedSeedEligible_supplies_clearance (L : ExteriorLinks ↥region d)
    (start a : GridState region) (η : MarkedEnvironment d) (N : ℕ)
    (hA : linkedState L start η N = some a) (hel : η ∈ linkedSeedEligible L start N)
    (i : Fin d) (hi : i ≠ a.2.1) :
    a.1.val ∉ linkedSites L start (linkedAnswer L start η) N ∧
    (∀ row ∈ linkedOldLinePairs L start η N, row.1 = i → ¬onLine row.1 row.2 a.1.val) ∧
    (∀ z ∈ insert (0 : Site d) (linkedKnownMarks L start η N), ¬onLine i a.1.val z) := by
  obtain ⟨b,hb,_,hf,hrows,hmarks⟩ := hel
  have hba : b = a := Option.some.inj (hb.symm.trans hA)
  subst b
  refine ⟨?_,?_,?_⟩
  · intro hz
    obtain ⟨n,hn,hz⟩ := Finset.mem_biUnion.mp hz
    rw [← linkedRecord_state_eq L start (linkedAnswer_record L start η N) n
      (Finset.mem_range.mp hn).le] at hz
    cases hn' : linkedState L start η n with
    | none => simp [hn'] at hz
    | some y => exact hf n (Finset.mem_range.mp hn) y hn' (by simpa [hn',eq_comm] using hz)
  · intro row hr he
    obtain ⟨r,hr',rfl⟩ := Finset.mem_image.mp hr
    exact hrows r hr' (he.trans_ne hi)
  · intro z hz hline
    apply hmarks z hz i hi
    intro j hj
    exact (hline j hj).symm.trans (Function.update_of_ne hj _ _).symm

end LorentzMirror.Escape.RootLate
