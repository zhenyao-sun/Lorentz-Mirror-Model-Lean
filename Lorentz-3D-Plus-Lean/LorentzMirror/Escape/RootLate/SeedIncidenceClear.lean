import LorentzMirror.Escape.RootLate.ActualSeedTape
import LorentzMirror.Escape.RootLate.SeedClearance
import LorentzMirror.Escape.RootLate.TapeIncidenceInvariant
import LorentzMirror.Escape.RootLate.TapeRepeatCount

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d B : ℕ} {region : Finset (Site d)}

theorem tapePortLine_eq_of_coordinates {z w : Site d} {i : Fin d}
    (h : ∀ j, j ≠ i → z j = w j) : tapePortLine z i = tapePortLine w i := by
  unfold tapePortLine
  congr 1
  funext j
  by_cases he : j = i
  · subst j
    simp
  · simp [Function.update_of_ne he,h j he]

theorem linkedUsedIncidences_row (L : ExteriorLinks ↥region d) (start : GridState region)
    (η : MarkedEnvironment d) (N : ℕ) {z : Site d} {b : Port d}
    (h : (z,b) ∈ linkedUsedIncidences L start (linkedAnswer L start η) N) :
    tapePortLine z b.1 ∈ linkedUsedRows L start η N := by
  obtain ⟨n,hn,hb⟩ := Finset.mem_biUnion.mp h
  rw [← linkedRecord_state_eq L start (linkedAnswer_record L start η N) n
    (Finset.mem_range.mp hn).le] at hb
  cases ha : linkedState L start η n with
  | none => simp [ha] at hb
  | some a =>
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨n,hn,by
      simp only [ha,linkedAnswer,Finset.mem_insert,Finset.mem_singleton] at hb ⊢
      rcases hb with he | he
      · exact Or.inl (congrArg (fun q : Site d × Port d => tapePortLine q.1 q.2.1) he)
      · exact Or.inr (congrArg (fun q : Site d × Port d => tapePortLine q.1 q.2.1) he)⟩)

theorem trialBlankIncidences_row (axis : Fin d ≃ Fin d) (x : Site d)
    (forward : Fin d → Bool) (len : Fin d → ℕ) (h : ∀ j, 0 < len j)
    {z : Site d} {b : Port d} (hb : (z,b) ∈ trialBlankIncidences axis x forward len h) :
    ∃ j k, z = alongTrial axis x forward len h j k ∧ b.1 = axis j ∧
      tapePortLine z b.1 ∈ (trialMarkedSites axis x forward len h).biUnion linesThrough := by
  obtain ⟨j,_,hleg⟩ := Finset.mem_biUnion.mp hb
  obtain ⟨k,_,hpair⟩ := Finset.mem_biUnion.mp hleg
  have he : z = alongTrial axis x forward len h j k ∧ b.1 = axis j := by
    rcases Finset.mem_insert.mp hpair with hp | hp
    · exact ⟨congrArg Prod.fst hp,congrArg (fun q : Site d × Port d => q.2.1) hp⟩
    · have hp := Finset.mem_singleton.mp hp
      exact ⟨congrArg Prod.fst hp,congrArg (fun q : Site d × Port d => q.2.1) hp⟩
  refine ⟨j,k,he.1,he.2,?_⟩
  have hr : tapePortLine z b.1 = tapePortLine (turnSite axis x forward len h j) (axis j) := by
    rw [he.1,he.2,turnSite]
    apply tapePortLine_eq_of_coordinates
    intro i hi
    simp [alongTrial,SeedTrial.onSegment,seedOfLengths,Function.update_of_ne hi]
  rw [hr]
  exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
    (Finset.mem_univ j)),tapePortLine_mem _ _⟩

/-- The first continuation avoids all previously used parallel blank
rows. The unchanged last coordinate is fresh relative to the linked
record and different from the first trial leg's last coordinate.
The retired set records actual incidences only, so the lines put
through protected trial marks do not exclude the starting flight. -/
theorem actualSeedTape_incidence_initial (hd : 0 < d) (axis : Fin d ≃ Fin d)
    (x : Site d) (forward : Fin d → Bool) (len : Fin d → ℕ) (h : ∀ j, 0 < len j)
    (last : Fin d) (hlast : last ≠ ⟨0,hd⟩)
    (low : Site d) (boxSign : Fin d → Bool) (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ gridRegion low boxSign B, z ∈ keep)
    (start arrival : GridState (gridRegion low boxSign B))
    (η : MarkedEnvironment d) (N cap : ℕ) :
    let L := physicalExteriorLinksWithin (gridRegion low boxSign B) ω keep
    let v := trialPort axis forward ⟨0,hd⟩
    let s := seededTape axis x forward len h L start (linkedAnswer L start η) N arrival
      (linkedUsedRows L start η N)
    arrival.2 = v.opposite →
    arrival.1.val = seedEndpoint x axis forward len + v.displacement →
    seedEndpoint x axis forward len (axis last) ∉
      forbiddenCoordinates (linkedOldLinePairs L start η N) (insert 0 (linkedKnownMarks L start η N))
        x (axis last) →
    (∀ n ≤ cap, seedEndpoint x axis forward len + (n+1) • v.displacement ∈ gridRegion low boxSign B) →
    ∃ retired, TapeIncidenceInvariant L cap s retired := by
  intro L v s hport hsite hnew hroom
  let f := fun q : Site d × Port d => tapePortLine q.1 q.2.1
  let retired := s.used.image f
  have hrow : retired ⊆ s.rows := by
    intro l hl
    obtain ⟨⟨z,b⟩,hb,rfl⟩ := Finset.mem_image.mp hl
    rcases Finset.mem_union.mp hb with hb | hb
    · exact Finset.mem_union_left _ (linkedUsedIncidences_row L start η N hb)
    · obtain ⟨j,k,he,haxis,hrow⟩ := trialBlankIncidences_row axis x forward len h hb
      obtain ⟨w,hw,hr⟩ := Finset.mem_biUnion.mp hrow
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w,Finset.mem_union_right _ hw,hr⟩)
  refine ⟨retired,⟨hrow,?_,?_⟩⟩
  · intro n hn a ha hret
    have hroom' (j : ℕ) (hj : j ≤ n) :
        arrival.1.val + j • arrival.2.opposite.displacement ∈ gridRegion low boxSign B := by
      rw [hport,Port.opposite_opposite,hsite,add_assoc,add_comm v.displacement,← succ_nsmul]
      exact hroom j (hj.trans hn)
    obtain ⟨b,hb,hfrag⟩ := physical_straightArrival_room ω keep hkeep arrival n hroom'
    have hb' : b = a := Option.some.inj (hb.symm.trans ha)
    subst b
    obtain ⟨hport',hsite'⟩ := straightFragment_geometry hfrag
    let first : Fin d := ⟨0,hd⟩
    have hne : axis last ≠ axis first := fun he => hlast (axis.injective he)
    have haxis : a.2.1 = axis first := by rw [hport',hport]; rfl
    have hlastValue : a.1.val (axis last) = seedEndpoint x axis forward len (axis last) := by
      rw [hsite',hport,Port.opposite_opposite,hsite]
      simp [v,first,trialPort,Port.displacement,hne]
    obtain ⟨⟨z,c⟩,hc,he⟩ := Finset.mem_image.mp hret
    have heaxis : c.1 = axis first := (congrArg ProbeLine.axis he).trans haxis
    have hecoord : z (axis last) = seedEndpoint x axis forward len (axis last) := by
      have he' := congrFun (congrArg ProbeLine.base he) (axis last)
      change Function.update z c.1 0 (axis last) = Function.update a.1.val a.2.1 0 (axis last) at he'
      rwa [heaxis,haxis,Function.update_of_ne hne,Function.update_of_ne hne,hlastValue] at he'
    rcases Finset.mem_union.mp hc with hc | hc
    · have hr := linkedUsedIncidences_row L start η N hc
      let q := (c.1,Function.update z c.1 0)
      have hq : q ∈ linkedOldLinePairs L start η N := Finset.mem_image_of_mem _ hr
      apply hnew
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨q,Finset.mem_filter.mpr ⟨hq,heaxis.trans_ne hne.symm⟩,by
          change Function.update z c.1 0 (axis last) = _
          rwa [heaxis,Function.update_of_ne hne]⟩))
    · obtain ⟨j,k,hz,hcaxis,_⟩ := trialBlankIncidences_row axis x forward len h hc
      have hj : j = first := axis.injective (hcaxis.symm.trans heaxis)
      subst j
      have hlast' : ¬ last < first := fun hm => Nat.not_lt_zero _ hm
      have he' : z (axis last) = x (axis last) := by
        rw [hz,alongTrial_eq_seedPoint]
        simp [seedPoint,hlast',show last ≠ first from hlast]
      exact hnew (Finset.mem_insert.mpr (Or.inl (hecoord.symm.trans he')))
  · intro z c hc
    exact Or.inl (Finset.mem_image_of_mem f hc)

/-- The exact opening cylinder gives a physical witness for every
known blank that can be queried by the stopped tape. -/
theorem actualSeedTape_blankWitness (axis : Fin d ≃ Fin d) (x : Site d)
    (forward : Fin d → Bool) (len : Fin d → ℕ) (h : ∀ j, 0 < len j)
    (L : ExteriorLinks ↥region d) (start arrival : GridState region)
    (η : MarkedEnvironment d) (hη : ValidMarks η) (N : ℕ)
    (incoming : Port d) (first : Fin d) :
    let ans := linkedAnswer L start η
    TapeBlankWitness
      (seededTape axis x forward len h L start ans N arrival (linkedUsedRows L start η N))
      (successfulSeedRecord axis x forward incoming first len h (linkedDepartureCylinder L start ans N)) := by
  intro ans z hz hb
  refine seededTape_repeatedBlank_used axis x forward incoming first len h L start ans N arrival _
    (fun n _ => linkedAnswer_valid L start η hη n) hz ?_
  unfold successfulSeedRecord at hb
  rw [DepartureCylinder.localReport_inter,DepartureCylinder.localReport_inter] at hb
  intro hmark
  rcases Finset.mem_union.mp hmark with hm | hm
  · obtain ⟨n,hn,hmark₁⟩ := Finset.mem_biUnion.mp hm
    have hlt := Finset.mem_range.mp hn
    cases ha : linkedReplay L start ans n with
    | none => simp [ha] at hmark₁
    | some a =>
      by_cases hflag : (ans n).1 = true
      · have he : a.1.val = z := by simpa [hflag,ha,eq_comm] using hmark₁
        have hsite : z ∈ linkedSites L start ans N := Finset.mem_biUnion.mpr
          ⟨n,hn,by simp [ha,he]⟩
        have hblank := hb.1
        change (false,Matching.straight d) ∈
          (if z ∈ linkedSites L start ans N then linkedConstraints L start ans N z else Set.univ) at hblank
        rw [if_pos hsite] at hblank
        have heq := congrArg Prod.fst (hblank n hlt a ha he)
        rw [hflag] at heq
        exact Bool.noConfusion heq
      · simp [hflag] at hmark₁
  · have hblank := hb.2.1
    change (false,Matching.straight d) ∈ (if z ∈ trialMarkedSites axis x forward len h then
      turnConstraint axis x forward len h incoming first z else Set.univ) at hblank
    rw [if_pos hm] at hblank
    exact Bool.noConfusion hblank.1

/-- The actual successful seed supplies all opening certificates needed
for a uniform repeat cap. The comparison uses the same history, with its
initial used ports and the exact successful-trial cylinder. -/
theorem actualSeedTape_live_repeat_bound (hd : 0 < d) (axis : Fin d ≃ Fin d)
    (x : Site d) (forward : Fin d → Bool) (len : Fin d → ℕ) (h : ∀ j, 0 < len j)
    (last : Fin d) (hlast : last ≠ ⟨0,hd⟩)
    (low : Site d) (boxSign : Fin d → Bool) (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ gridRegion low boxSign B, z ∈ keep)
    (start arrival : GridState (gridRegion low boxSign B))
    (η : MarkedEnvironment d) (hη : ValidMarks η) (N cap turnCap : ℕ) (hcap : cap+1 < B)
    (incoming : Port d) (t : RootFlightTape (gridRegion low boxSign B)) (word : List (Port d)) :
    let L := physicalExteriorLinksWithin (gridRegion low boxSign B) ω keep
    let v := trialPort axis forward ⟨0,hd⟩
    let ans := linkedAnswer L start η
    let s := seededTape axis x forward len h L start ans N arrival (linkedUsedRows L start η N)
    let C := successfulSeedRecord axis x forward incoming ⟨0,hd⟩ len h (linkedDepartureCylinder L start ans N)
    let U := s.rows.card+(2+d)*turnCap+2
    arrival.2 = v.opposite →
    arrival.1.val = seedEndpoint x axis forward len + v.displacement →
    seedEndpoint x axis forward len (axis last) ∉
      forbiddenCoordinates (linkedOldLinePairs L start η N) (insert 0 (linkedKnownMarks L start η N))
        x (axis last) →
    (∀ n ≤ cap, seedEndpoint x axis forward len + (n+1) • v.displacement ∈ gridRegion low boxSign B) →
    s.run low boxSign L cap turnCap word = some t →
    spentQueries Subtype.val L s.arrival C word + repeatQuery Subtype.val L s.arrival C word ≤
      U*U*Fintype.card (Port d)+1 := by
  intro L v ans s C U hport hsite hnew hroom ht
  have hnewMark (z : Site d) (hz : z ∈ linkedKnownMarks L start η N) :
      z (axis last) ≠ seedEndpoint x axis forward len (axis last) := by
    intro he
    exact hnew (he ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hz))))
  have hreport := actualSeedTape_initial hd axis x forward len h last hlast
    low boxSign ω keep hkeep start arrival η hη N cap incoming hport hsite hnewMark hroom
  obtain ⟨retired,hi⟩ := actualSeedTape_incidence_initial hd axis x forward len h last hlast
    low boxSign ω keep hkeep start arrival η N cap hport hsite hnew hroom
  have hblank := actualSeedTape_blankWitness axis x forward len h L start arrival η hη N incoming ⟨0,hd⟩
  exact tape_live_repeat_bound low boxSign ω keep hkeep cap turnCap hcap s t C retired word
    hreport hi hblank ht

end LorentzMirror.Escape.RootLate
