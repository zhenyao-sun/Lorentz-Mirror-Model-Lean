import LorentzMirror.Escape.RootLate.InitialSeedTape
import LorentzMirror.Escape.Retention.ProbeFragmentRepeat

open scoped BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d : ℕ} {ι : Type*}

/-- A reported site absent from the opening cylinder was consulted in
the routed word. Blank compatibility makes that visit straight. -/
theorem priorStraightVisit_of_updated_blank (site : ι → Site d) (L : ExteriorLinks ι d)
    (start y : ι × Port d) (C R : DepartureCylinder d) (word : List (Port d)) (z : Site d)
    (hr : routedHistory site L start C word = some (y,R))
    (hnew : z ∈ R.sites) (hold : z ∉ C.sites)
    (hblank : (false,Matching.straight d) ∈ R.localReport z) :
    ∃ a, priorStraightVisit site L z a start word := by
  have hs := (blank_report_after_word site L z start C word y R hr).mp hblank
  induction word generalizing start C with
  | nil =>
    simp only [routedHistory,List.foldl_nil,Option.some.injEq,Prod.mk.injEq] at hr
    obtain ⟨rfl,rfl⟩ := hr
    exact False.elim (hold hnew)
  | cons b tail ih =>
    by_cases he : site start.1 = z
    · exact ⟨start.2,Or.inl ⟨he,rfl,hs.2.1 he⟩⟩
    · cases hm : L.move (start.1,b) with
      | none =>
        have hn : ∀ w : List (Port d), w.foldl (fun r b => routeRecord site L b r) none = none := by
          intro w
          induction w with
          | nil => rfl
          | cons _ w ih => exact ih
        have hnone : routeRecord site L b (some (start,C)) = none := by simp [routeRecord,hm]
        simp only [routedHistory,List.foldl_cons] at hr
        rw [hnone,hn] at hr
        cases hr
      | some next =>
        let D := C.observe (site start.1) (departureReport start.2 b)
        have hr' : routedHistory site L next D tail = some (y,R) := by
          simpa [routedHistory,List.foldl_cons,routeRecord,hm,D] using hr
        have hn : z ∉ D.sites := by simp [D,DepartureCylinder.observe,Ne.symm he,hold]
        have hh := (blank_report_after_word site L z next D tail y R hr').mp hblank
        obtain ⟨a,ha⟩ := ih next D hr' hn hh
        exact ⟨a,Or.inr ⟨next,hm,ha⟩⟩

/-- A repeated site in a live common prefix comes with two used
incidences, either from the opening seed record or the routed word. -/
theorem repeated_blank_usedInTape (site : ι → Site d) (L : ExteriorLinks ι d)
    (start y : ι × Port d) (C R : DepartureCylinder d) (word : List (Port d)) (z : Site d)
    (used : Finset (Site d × Port d))
    (hr : routedHistory site L start C word = some (y,R))
    (hnew : z ∈ R.sites) (hblank : (false,Matching.straight d) ∈ R.localReport z)
    (hinit : z ∈ C.sites → (false,Matching.straight d) ∈ C.localReport z →
      ∃ a, straightUsedAt used z a) :
    ∃ a, straightUsedAt (used ∪ traceIncidences site L start word) z a := by
  by_cases hz : z ∈ C.sites
  · obtain ⟨a,ha⟩ := hinit hz ((blank_report_after_word site L z start C word y R hr).mp hblank).1
    exact ⟨a,Finset.mem_union_left _ ha.1,Finset.mem_union_left _ ha.2⟩
  · obtain ⟨a,ha⟩ := priorStraightVisit_of_updated_blank site L start y C R word z hr hnew hz hblank
    have hused := priorStraightVisit_used site L z a start word ha
    exact ⟨a,Finset.mem_union_right _ hused.1,Finset.mem_union_right _ hused.2⟩

/-- Apply the shared fragment bound to the actual physical
incidence test. Parallel fragments are disjoint whenever the
later incoming incidence is fresh and each earlier counted site
was traversed straight. -/
theorem tape_fragment_repeat_budget (F L : ℕ)
    (new : Fin F → ProbeFragment d) (old : Fin L → ProbeFragment d)
    (incoming : Fin F → Site d → Port d) (used : Fin F → Site d → Finset (Site d × Port d))
    (haxis : ∀ i z, z ∈ (new i).sites → (incoming i z).1 = (new i).line.axis)
    (hfresh : ∀ i z, z ∈ (new i).sites → (z,incoming i z) ∉ used i z)
    (hnew : ∀ i j z, j < i → z ∈ (new i).sites → z ∈ (new j).sites →
      ∃ a, a.1 = (new j).line.axis ∧ straightUsedAt (used i z) z a)
    (hold : ∀ i j z, z ∈ (new i).sites → z ∈ (old j).sites →
      ∃ a, a.1 = (old j).line.axis ∧ straightUsedAt (used i z) z a) :
    (∑ i, ((new i).sites ∩ ((Finset.univ.filter fun j => j < i).biUnion
        (fun j => (new j).sites) ∪ Finset.univ.biUnion (fun j => (old j).sites))).card) ≤ F*(F+L) := by
  apply physical_repeat_query_budget F L new old
  · intro i j hij hp
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨a,ha,hu⟩ := hnew i j z hij hz hz'
    exact fresh_incidence_transverse _ z a _ hu (hfresh i z hz) ((haxis i z hz).trans (hp.trans ha.symm))
  · intro i j hp
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨a,ha,hu⟩ := hold i j z hz hz'
    exact fresh_incidence_transverse _ z a _ hu (hfresh i z hz) ((haxis i z hz).trans (hp.trans ha.symm))

end LorentzMirror.Escape.RootLate
