import LorentzMirror.Escape.RootLate.TapeReportInvariant
import LorentzMirror.Escape.RootLate.SeedPrefix

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ} {region : Finset (Site d)}

/-- The seed starts from the actual linked history cylinder. -/
noncomputable def linkedDepartureCylinder (L : ExteriorLinks ↥region d)
    (start : GridState region) (answer : ℕ → MarkedSite d) (N : ℕ) : DepartureCylinder d :=
  ⟨linkedSites L start answer N,linkedConstraints L start answer N⟩

theorem linkedDepartureCylinder_event (L : ExteriorLinks ↥region d)
    (start : GridState region) (answer : ℕ → MarkedSite d) (N : ℕ) :
    (linkedDepartureCylinder L start answer N).event = linkedRecord L start answer N :=
  (linkedRecord_eq_cylinder L start answer N).symm

/-- The used interior incidences are read from the very same replay
as the observations of the initial cylinder. -/
noncomputable def linkedUsedIncidences (L : ExteriorLinks ↥region d)
    (start : GridState region) (answer : ℕ → MarkedSite d) (N : ℕ) :
    Finset (Site d × Port d) :=
  (Finset.range N).biUnion fun n =>
    match linkedReplay L start answer n with
    | none => ∅
    | some a => {(a.1.val,a.2),(a.1.val,(answer n).2 a.2)}

noncomputable def linkedReportMarks (L : ExteriorLinks ↥region d)
    (start : GridState region) (answer : ℕ → MarkedSite d) (N : ℕ) : Finset (Site d) :=
  (Finset.range N).biUnion fun n =>
    if (answer n).1 then ((linkedReplay L start answer n).map fun a => a.1.val).toFinset else ∅

theorem linkedDepartureCylinder_compatible (L : ExteriorLinks ↥region d)
    (start : GridState region) (answer : ℕ → MarkedSite d) (N : ℕ)
    (hvalid : ∀ n < N, (answer n).1 = false → (answer n).2 = Matching.straight d)
    (z : Site d) (hz : z ∉ linkedReportMarks L start answer N) :
    (false,Matching.straight d) ∈ (linkedDepartureCylinder L start answer N).localReport z := by
  unfold DepartureCylinder.localReport
  split
  · intro n hn a ha he
    have hf : (answer n).1 = false := by
      apply Bool.eq_false_of_not_eq_true
      intro h
      apply hz
      exact Finset.mem_biUnion.mpr ⟨n,Finset.mem_range.mpr hn,by simp [h,ha,he]⟩
    exact Prod.ext hf.symm (hvalid n hn hf).symm
  · trivial

theorem linkedDepartureCylinder_blank_used (L : ExteriorLinks ↥region d)
    (start : GridState region) (answer : ℕ → MarkedSite d) (N : ℕ)
    (hvalid : ∀ n < N, (answer n).1 = false → (answer n).2 = Matching.straight d)
    {z : Site d} (hz : z ∈ linkedSites L start answer N) (hnm : z ∉ linkedReportMarks L start answer N) :
    ∃ a, straightUsedAt (linkedUsedIncidences L start answer N) z a := by
  obtain ⟨n,hn,hz⟩ := Finset.mem_biUnion.mp hz
  cases he : linkedReplay L start answer n with
  | none => simp [he] at hz
  | some a =>
    simp only [he,Option.map_some,Option.toFinset_some,Finset.mem_singleton] at hz
    have hf : (answer n).1 = false := by
      apply Bool.eq_false_of_not_eq_true
      intro ht
      apply hnm
      exact Finset.mem_biUnion.mpr ⟨n,hn,by simp [ht,he,hz]⟩
    have hs := hvalid n (Finset.mem_range.mp hn) hf
    refine ⟨a.2,⟨Finset.mem_biUnion.mpr ⟨n,hn,?_⟩,Finset.mem_biUnion.mpr ⟨n,hn,?_⟩⟩⟩
    · simp [he,hz]
    · simp [he,hz,hs,Matching.straight]

theorem DepartureCylinder.localReport_inter (C D : DepartureCylinder d) (z : Site d) :
    (C.inter D).localReport z = C.localReport z ∩ D.localReport z := by
  by_cases h : z ∈ C.sites ∪ D.sites
  · have h' : z ∈ (C.inter D).sites := h
    rw [DepartureCylinder.localReport,ite_eq_left h']
    rfl
  · have h' : z ∉ (C.inter D).sites := h
    have hc : z ∉ C.sites := fun hh => h (Finset.mem_union_left _ hh)
    have hd : z ∉ D.sites := fun hh => h (Finset.mem_union_right _ hh)
    rw [DepartureCylinder.localReport,ite_eq_right h']
    simp [DepartureCylinder.localReport,hc,hd]

variable (axis : Fin d ≃ Fin d) (x : Site d) (forward : Fin d → Bool)
  (incoming : Port d) (first : Fin d) (len : Fin d → ℕ) (h : ∀ j, 0 < len j)

theorem successfulSeedRecord_compatible (C : DepartureCylinder d) (z : Site d)
    (hz : z ∉ trialMarkedSites axis x forward len h)
    (hc : (false,Matching.straight d) ∈ C.localReport z) :
    (false,Matching.straight d) ∈
      (successfulSeedRecord axis x forward incoming first len h C).localReport z := by
  unfold successfulSeedRecord
  rw [DepartureCylinder.localReport_inter,DepartureCylinder.localReport_inter]
  refine ⟨hc,?_,?_⟩
  · simp [DepartureCylinder.localReport,hz]
  · simp [DepartureCylinder.localReport,blank]

/-- At every strictly interior site of a prescribed blank leg both
physical incidences were used in the traversal. -/
noncomputable def trialBlankIncidences : Finset (Site d × Port d) :=
  (Finset.univ : Finset (Fin d)).biUnion fun j =>
    ((Finset.range (len j)).erase 0).biUnion fun k =>
      {(alongTrial axis x forward len h j k,trialPort axis forward j),
       (alongTrial axis x forward len h j k,(trialPort axis forward j).opposite)}

theorem trialBlankIncidences_used {z : Site d} (hz : z ∈ flightBlanks axis x forward len h) :
    ∃ a, straightUsedAt (trialBlankIncidences axis x forward len h) z a := by
  obtain ⟨j,k,hk,hkl,rfl⟩ := (mem_flightBlanks_iff axis x forward len h z).mp hz
  have hk' : k ∈ (Finset.range (len j)).erase 0 := Finset.mem_erase.mpr ⟨by omega,Finset.mem_range.mpr hkl⟩
  refine ⟨trialPort axis forward j,⟨Finset.mem_biUnion.mpr
    ⟨j,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨k,hk',by simp⟩⟩,
    Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨k,hk',by simp⟩⟩⟩⟩

/-- Initial exclusion rows contain the known old marks and all
prescribed marked turn sites. The used blank incidences are exactly
obtained from the linked history and the successful trial. -/
noncomputable def seededTape (L : ExteriorLinks ↥region d) (start : GridState region)
    (answer : ℕ → MarkedSite d) (N : ℕ) (arrival : GridState region)
    (oldRows : Finset (ProbeLine d)) : RootFlightTape region :=
  RootFlightTape.initial arrival
    (oldRows ∪ ((linkedReportMarks L start answer N ∪
      trialMarkedSites axis x forward len h).biUnion linesThrough))
    (linkedUsedIncidences L start answer N ∪ trialBlankIncidences axis x forward len h)

theorem seededTape_reportCovered (L : ExteriorLinks ↥region d) (start : GridState region)
    (answer : ℕ → MarkedSite d) (N : ℕ) (arrival : GridState region)
    (oldRows : Finset (ProbeLine d))
    (hvalid : ∀ n < N, (answer n).1 = false → (answer n).2 = Matching.straight d) :
    TapeReportCovered (seededTape axis x forward len h L start answer N arrival oldRows)
      (successfulSeedRecord axis x forward incoming first len h (linkedDepartureCylinder L start answer N)) := by
  intro z hz
  have hz' : z ∈ linkedReportMarks L start answer N ∪ trialMarkedSites axis x forward len h := by
    by_contra hn
    have hm : z ∉ linkedReportMarks L start answer N := fun hh => hn (Finset.mem_union_left _ hh)
    have ht : z ∉ trialMarkedSites axis x forward len h := fun hh => hn (Finset.mem_union_right _ hh)
    exact hz (successfulSeedRecord_compatible axis x forward incoming first len h _ z ht
      (linkedDepartureCylinder_compatible L start answer N hvalid z hm))
  right
  intro i
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,hz',tapePortLine_mem z i⟩)


/-- The first certified straight flight initializes coherence between
the actual seed cylinder and the tape. The clearance check separates
the previously reported marks from the marked sites in the trial. -/
theorem seededTape_initialInvariant (L : ExteriorLinks ↥region d)
    (start : GridState region) (answer : ℕ → MarkedSite d) (N : ℕ) (arrival : GridState region)
    (oldRows : Finset (ProbeLine d)) (cap : ℕ)
    (hvalid : ∀ n < N, (answer n).1 = false → (answer n).2 = Matching.straight d)
    (hclear : ∀ n ≤ cap, ∀ a, straightArrival L arrival n = some a →
      a.1.val ∉ linkedReportMarks L start answer N ∪ trialMarkedSites axis x forward len h) :
    TapeReportInvariant L cap (seededTape axis x forward len h L start answer N arrival oldRows)
      (successfulSeedRecord axis x forward incoming first len h (linkedDepartureCylinder L start answer N)) := by
  refine ⟨seededTape_reportCovered axis x forward incoming first len h L start answer N arrival oldRows
    hvalid,?_,?_,Nat.zero_le _,rfl⟩
  · intro z hz
    cases hz
  · intro n hn a ha
    have hz := hclear n hn a ha
    refine Or.inl (successfulSeedRecord_compatible axis x forward incoming first len h _ _
      (fun hh => hz (Finset.mem_union_right _ hh)) ?_)
    exact linkedDepartureCylinder_compatible L start answer N hvalid _ (fun hh => hz (Finset.mem_union_left _ hh))

/-- A site already present in the seed cylinder, if it is blank
compatible and has no marked history witness, has an actual pair
of used incidences in the opening tape. -/
theorem seededTape_repeatedBlank_used (L : ExteriorLinks ↥region d) (start : GridState region)
    (answer : ℕ → MarkedSite d) (N : ℕ) (arrival : GridState region)
    (oldRows : Finset (ProbeLine d))
    (hvalid : ∀ n < N, (answer n).1 = false → (answer n).2 = Matching.straight d)
    {z : Site d}
    (hz : z ∈ (successfulSeedRecord axis x forward incoming first len h
      (linkedDepartureCylinder L start answer N)).sites)
    (hclear : z ∉ linkedReportMarks L start answer N ∪ trialMarkedSites axis x forward len h) :
    ∃ a, straightUsedAt (seededTape axis x forward len h L start answer N arrival oldRows).used z a := by
  change z ∈ linkedSites L start answer N ∪
    (trialMarkedSites axis x forward len h ∪ flightBlanks axis x forward len h) at hz
  rcases Finset.mem_union.mp hz with hlinked | htrial
  · obtain ⟨a,hused⟩ := linkedDepartureCylinder_blank_used L start answer N hvalid hlinked
      (fun hmark => hclear (Finset.mem_union_left _ hmark))
    exact ⟨a,Finset.mem_union_left _ hused.1,Finset.mem_union_left _ hused.2⟩
  · rcases Finset.mem_union.mp htrial with hmark | hblank
    · exact False.elim (hclear (Finset.mem_union_right _ hmark))
    · obtain ⟨a,hused⟩ := trialBlankIncidences_used axis x forward len h hblank
      exact ⟨a,Finset.mem_union_right _ hused.1,Finset.mem_union_right _ hused.2⟩

end LorentzMirror.Escape.RootLate
