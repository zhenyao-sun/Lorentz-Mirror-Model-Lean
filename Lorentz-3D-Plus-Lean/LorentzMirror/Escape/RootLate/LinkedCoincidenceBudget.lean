import LorentzMirror.Escape.RootLate.RootLateScales

open scoped Classical BigOperators

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ} {region : Finset (Site d)}

/-- Earlier tagged coordinates remain in the later finite mark record. -/
theorem linkedKnownMarks_mono_time (L : ExteriorLinks ↥region d) (start : GridState region)
    (η : MarkedEnvironment d) {i j : ℕ} (hij : i ≤ j) :
    linkedKnownMarks L start η i ⊆ linkedKnownMarks L start η j := by
  intro z hz
  obtain ⟨k,hk,b,hb,he,hf⟩ := (mem_linkedKnownMarks_iff L start η i z).mp hz
  exact (mem_linkedKnownMarks_iff L start η j z).mpr ⟨k,hk.trans_le hij,b,hb,he,hf⟩

/-- Charge an actual coincidence opportunity to an incoming row, an
old coordinate value and an incoming port. These determine the
physical half-incidence uniquely. -/
theorem linkedCoincidence_physical_count (η : MarkedEnvironment d) (exterior : Environment d)
    (keep : Set (Site d)) (start endState : GridState region) (s : State d) (n markCap : ℕ)
    (hexterior : ∀ z ∉ region, exterior z = matchingField η z)
    (hstart : outState region start = nextIncoming (matchingField η) s 0)
    (hn : linkedState (physicalExteriorLinksWithin region exterior keep) start η n = some endState)
    (hstop : ∀ k, 0 < k → k ≤ linkedPhysicalClock region η exterior keep start n →
      stateAt (matchingField η) s k ≠ s) :
    let L := physicalExteriorLinksWithin region exterior keep
    let V := linkedKnownMarks L start η n
    let U := linkedUsedRows L start η n
    ((Finset.range n).filter fun j => η ∈ linkedCoincidence L start markCap j).card ≤
      U.card*(d*V.card+1)*Fintype.card (Port d) := by
  intro L V U
  let J := (Finset.range n).filter fun j => η ∈ linkedCoincidence L start markCap j
  have hlt (j : ↥J) : j.val < n := Finset.mem_range.mp (Finset.mem_filter.mp j.property).1
  have hv (j : ↥J) : ∃ a, linkedState L start η j.val = some a ∧
      (a.1.val a.2.1 = 0 ∨ ∃ z ∈ linkedKnownMarks L start η j.val, z a.2.1 = a.1.val a.2.1) := by
    obtain ⟨_,a,ha,_,_,h⟩ := (Finset.mem_filter.mp j.property).2
    exact ⟨a,ha,h⟩
  let a (j : ↥J) := (hv j).choose
  have ha (j : ↥J) := (hv j).choose_spec.1
  have hm (j : ↥J) : (a j).1.val (a j).2.1 ∈ oldValueSet V := by
    rcases (hv j).choose_spec.2 with h | ⟨z,hz,h⟩
    · rw [h]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨z,linkedKnownMarks_mono_time L start η (hlt j).le hz,
          Finset.mem_image.mpr ⟨(a j).2.1,Finset.mem_univ _,h⟩⟩)
  let f (j : ↥J) : (↥U × ↥(oldValueSet V)) × Port d :=
    (⟨⟨incidenceLine (a j),linkedUsedRows_mem_incoming L start η (hlt j) (ha j)⟩,
      ⟨(a j).1.val (a j).2.1,hm j⟩⟩,(a j).2)
  have hf : Function.Injective f := by
    intro i j he
    have hp : (a i).2 = (a j).2 := congrArg (fun q : (↥U × ↥(oldValueSet V)) × Port d => q.2) he
    have hrow : incidenceLine (a i) = incidenceLine (a j) := congrArg (fun q => q.1.1.val) he
    have hval : (a i).1.val (a i).2.1 = (a j).1.val (a j).2.1 := congrArg (fun q => q.1.2.val) he
    have hsite : (a i).1.val = (a j).1.val := by
      funext k
      by_cases hk : k = (a i).2.1
      · subst k
        rwa [← hp] at hval
      · have h1 := incidenceLine_contains (a i) k hk
        have h2 := incidenceLine_contains (a j) k (by change k ≠ (a j).2.1; rwa [←hp])
        rw [hrow] at h1
        exact h1.trans h2.symm
    have hstate : a i = a j := Prod.ext (Subtype.ext hsite) hp
    apply Subtype.ext
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact False.elim ((linkedPhysicalClock_incidence_distinct region η exterior keep start endState
        s n hexterior hstart hn hstop h (hlt j) (ha i) (ha j)).1 hstate.symm)
    · exact h
    · exact False.elim ((linkedPhysicalClock_incidence_distinct region η exterior keep start endState
        s n hexterior hstart hn hstop h (hlt i) (ha j) (ha i)).1 hstate)
  have hcard : J.card ≤ U.card*(oldValueSet V).card*Fintype.card (Port d) := by
    simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f hf
  exact hcard.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (oldValueSet_card V)))

/-- All gated opportunities, including the last queried arrival, obey
the physical line/coordinate cap. The last arrival contributes at most
one additional opportunity. -/
theorem cappedRootCoincidence_count (Q : LongRootBox d B) (η : MarkedEnvironment d)
    (hη : ValidMarks η) (T markCap : ℕ) :
    let U := T/B+5*d*markCap+3
    ((Finset.range T).filter fun j => η ∈ cappedRootLive _ Q.links Q.start j markCap ∩
      linkedCoincidence Q.links Q.start markCap j).card ≤ U*(d*markCap+1)*Fintype.card (Port d)+1 := by
  intro U
  let L := Q.links
  let G := (Finset.range T).filter fun j => η ∈ cappedRootLive _ L Q.start j markCap ∩
    linkedCoincidence L Q.start markCap j
  by_cases hg : G.Nonempty
  · let N := G.max' hg
    have hG : N ∈ G := G.max'_mem hg
    have hNT := Finset.mem_range.mp (Finset.mem_filter.mp hG).1
    have hLive := (Finset.mem_filter.mp hG).2.1
    let ξ : MarkedEnvironment d := fun z => if z ∈ gridRegion Q.low Q.sign B then η z else
      (true,Q.exterior z)
    have hei (z : Site d) (hz : z ∈ gridRegion Q.low Q.sign B) : ξ z = η z := if_pos hz
    have ho (z : Site d) (hz : z ∉ gridRegion Q.low Q.sign B) :
        Q.exterior z = matchingField ξ z := by simp [matchingField,ξ,hz]
    have hv : ValidMarks ξ := by
      intro z hz
      by_cases h : z ∈ gridRegion Q.low Q.sign B
      · rw [hei z h] at hz ⊢
        exact hη z hz
      · simp [ξ,h] at hz
    have hh := linkedHistory_of_interior_eq (gridRegion Q.low Q.sign B) L Q.start hei N
    have hLiveξ := (cappedRootLive_history _ L Q.start N markCap hh).mpr hLive
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hLiveξ.1
    have hstop (k : ℕ) (hk : 0 < k)
        (hk' : k ≤ linkedPhysicalClock _ ξ Q.exterior Q.keep Q.start N) :
        stateAt (matchingField ξ) Q.root k ≠ Q.root := by
      intro hr
      obtain ⟨j,hj,hj',hr'⟩ := (linkedRootReturn_iff_physical _ ξ Q.exterior Q.keep Q.start a
        Q.root N ho Q.rootBond ha).mpr ⟨k,hk,hk',hr⟩
      exact hLiveξ.2.1 j hj hj' hr'
    have hsub : G.erase N ⊆ (Finset.range N).filter fun j => ξ ∈ linkedCoincidence L Q.start markCap j := by
      intro j hj
      obtain ⟨hneq,hjG⟩ := Finset.mem_erase.mp hj
      have hj' := lt_of_le_of_ne (Finset.le_max' G j hjG) hneq
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj',
        (linkedCoincidence_history L Q.start markCap j (fun k hk => hh k (hk.trans_le hj'.le))).mpr
          (Finset.mem_filter.mp hjG).2.2⟩
    have hc := linkedCoincidence_physical_count ξ Q.exterior Q.keep Q.start a Q.root N markCap
      ho Q.rootBond ha hstop
    have hm := hLiveξ.2.2
    have hr := linkedUsedRows_physical_budget _ ξ hv Q.exterior Q.keep Q.start a Q.root Q.lo Q.hi
      B N Q.width Q.coordinateBox ho Q.rootBond ha hstop
    have hr' : (linkedUsedRows L Q.start ξ N).card ≤ U := by
      refine hr.trans ?_
      dsimp [U]
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.div_le_div_right hNT.le)
        (Nat.mul_le_mul_left _ hm)) _
    change _ ≤ (linkedUsedRows L Q.start ξ N).card *
      (d * (linkedKnownMarks L Q.start ξ N).card + 1) * Fintype.card (Port d) at hc
    have hle : (G.erase N).card ≤ U*(d*markCap+1)*Fintype.card (Port d) :=
      (Finset.card_le_card hsub).trans (hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hr'
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ hm) _))))
    change G.card ≤ _
    rw [← Finset.card_erase_add_one hG]
    exact Nat.add_le_add_right hle 1
  · have h : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hg
    change G.card ≤ _
    simp [h]

end LorentzMirror.Escape.RootLate
