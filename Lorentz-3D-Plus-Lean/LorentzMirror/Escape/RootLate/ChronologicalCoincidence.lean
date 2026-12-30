import LorentzMirror.Escape.RootLate.LinkedCoincidence
import LorentzMirror.Escape.RootLate.RelativeDeficit

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ} {region : Finset (Site d)}
  (L : ExteriorLinks ↥region d) (start : ↥region × Port d)

theorem mem_linkedKnownMarks_iff (η : MarkedEnvironment d) (N : ℕ) (z : Site d) :
    z ∈ linkedKnownMarks L start η N ↔
      ∃ k < N, ∃ a, linkedState L start η k = some a ∧ a.1.val = z ∧ (η z).1 = true := by
  simp only [linkedKnownMarks,Finset.mem_biUnion,Finset.mem_range,Option.mem_toFinset]
  apply exists_congr
  intro k
  apply and_congr_right
  intro _
  cases hk : linkedState L start η k with
  | none => simp [Option.filter]
  | some a =>
    by_cases hm : (η a.1.val).1 = true
    · simp [Option.filter,hm]
      intro hz
      exact hz ▸ hm
    · simp [Option.filter,hm]
      intro hz
      exact hz ▸ Bool.eq_false_of_not_eq_true hm

/-- If the split record contains all preceding marked arrivals, a
relative geometric coincidence at an internal split vertex is a
chronological fresh marked coincidence in the linked exploration. -/
theorem chronological_of_relative (η : MarkedEnvironment d)
    (v : ℕ → Site d) (axis : ℕ → Fin d) (time : ℕ → ℕ)
    (N B vLength : ℕ)
    (hseed : time 0 = N)
    (htime : ∀ i j, i < j → j ≤ vLength → time i < time j)
    (harrival : ∀ i ≤ vLength, ∃ a, linkedState L start η (time i) = some a ∧ a.1.val = v i)
    (hmarked : ∀ i < vLength, (η (v i)).1 = true)
    (haxis : ∀ j < vLength, ∀ a, linkedState L start η (time (j+1)) = some a →
      a.2.1 = axis j)
    (hcover : ∀ j < vLength, ∀ k, N ≤ k → k < time (j+1) →
      ∀ a, linkedState L start η k = some a → (η a.1.val).1 = true →
        a.1.val ∈ visited v j)
    (hcap : ∀ j < vLength, (linkedKnownMarks L start η (time (j+1))).card ≤ B)
    {j : ℕ}
    (hj : j ∈ relativeCoincidences (insert (v 0) (insert (0 : Site d) (linkedKnownMarks L start η N)))
      v axis vLength)
    (hend : v vLength ∈ insert (v 0) (insert (0 : Site d) (linkedKnownMarks L start η N))) :
    η ∈ linkedCoincidence L start B (time (j+1)) ∧ (η (v (j+1))).1 = true := by
  let A := insert (v 0) (insert (0 : Site d) (linkedKnownMarks L start η N))
  obtain ⟨hj',hnew,htag⟩ := Finset.mem_filter.mp hj
  have hjL : j < vLength := Finset.mem_range.mp hj'
  have hjlt : j + 1 < vLength := by
    by_contra! h
    have he : j+1 = vLength := by omega
    apply hnew
    exact Finset.mem_union_left _ (he.symm ▸ hend)
  obtain ⟨a,ha,hav⟩ := harrival (j+1) hjlt.le
  have ham : (η a.1.val).1 = true := hav ▸ hmarked (j+1) hjlt
  refine ⟨⟨hcap j hjL,a,ha,?_,?_,?_⟩,hmarked (j+1) hjlt⟩
  · intro hz
    exact hnew (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (hav.symm.trans hz)))))
  · intro k hk w hw he
    have hsame : w.1.val = v (j+1) := he.trans hav
    have hwm : (η w.1.val).1 = true := he.symm ▸ ham
    apply hnew
    by_cases hkN : k < N
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        ((mem_linkedKnownMarks_iff L start η N _).mpr ⟨k,hkN,w,hw,hsame,hsame ▸ hwm⟩)))
    · exact Finset.mem_union_right _ (hsame ▸ hcover j hjL k (by omega) hk w hw hwm)
  · rw [haxis j hjL a ha,hav]
    obtain ⟨z,hz,hcoord⟩ := mem_coordinates.mp htag
    rcases Finset.mem_union.mp hz with hA | hV
    · rcases Finset.mem_insert.mp hA with rfl | hA
      · obtain ⟨w,hw,hwz⟩ := harrival 0 (by omega)
        exact Or.inr ⟨v 0,(mem_linkedKnownMarks_iff L start η _ _).mpr
          ⟨time 0,htime _ _ (by omega) (by omega),w,hw,hwz,hmarked 0 (by omega)⟩,hcoord⟩
      · rcases Finset.mem_insert.mp hA with he | hpre
        · exact Or.inl (by simpa [he] using hcoord.symm)
        · obtain ⟨k,hk,w,hw,hwz,hm⟩ := (mem_linkedKnownMarks_iff L start η N _).mp hpre
          have ht : N < time (j+1) := hseed ▸ htime _ _ (by omega : 0 < j + 1) (by omega)
          exact Or.inr ⟨z,(mem_linkedKnownMarks_iff L start η _ _).mpr
            ⟨k,hk.trans ht,w,hw,hwz,hm⟩,hcoord⟩
    · obtain ⟨i,hi,rfl⟩ := mem_visited.mp hV
      obtain ⟨w,hw,hwz⟩ := harrival i (by omega)
      exact Or.inr ⟨v i,(mem_linkedKnownMarks_iff L start η _ _).mpr
        ⟨time i,htime _ _ (by omega) (by omega),w,hw,hwz,hmarked i (by omega)⟩,hcoord⟩


/-- A deficit of at least two transports to two distinct actual linked
clock times whenever the chronological splitting conditions hold. -/
theorem two_chronological_of_deficit (η : MarkedEnvironment d)
    (A : Finset (Site d)) (v : ℕ → Site d) (axis : ℕ → Fin d) (time : ℕ → ℕ)
    (K B : ℕ) (hstart : v 0 ∈ A)
    (hstep : ∀ j < K, ∀ i ≠ axis j, v (j+1) i = v j i)
    (hdeficit : deficit (recorded A v K) ≥ deficit A + 2)
    (htime : ∀ i j, i < j → j ≤ K → time i < time j)
    (harrival : ∀ j < K, ∃ a, linkedState L start η (time (j+1)) = some a ∧ a.1.val = v (j+1))
    (htransport : ∀ j ∈ relativeCoincidences A v axis K,
      η ∈ linkedCoincidence L start B (time (j+1)) ∧ (η (v (j+1))).1 = true) :
    ∃ r s, r < s ∧
      (∃ a, linkedState L start η r = some a ∧ (η a.1.val).1 = true) ∧
      (∃ a, linkedState L start η s = some a ∧ (η a.1.val).1 = true) ∧
      η ∈ linkedCoincidence L start B r ∧ η ∈ linkedCoincidence L start B s := by
  have he := relativeCoincidences_eq_deficit A v axis K hstart hstep
  have hn : 1 < (relativeCoincidences A v axis K).card := by omega
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hn
  have hh (i j : ℕ) (hi : i ∈ relativeCoincidences A v axis K)
      (hj : j ∈ relativeCoincidences A v axis K) (hij : i < j) :
      ∃ r s, r < s ∧
        (∃ a, linkedState L start η r = some a ∧ (η a.1.val).1 = true) ∧
        (∃ a, linkedState L start η s = some a ∧ (η a.1.val).1 = true) ∧
        η ∈ linkedCoincidence L start B r ∧ η ∈ linkedCoincidence L start B s := by
    obtain ⟨hic,him⟩ := htransport i hi
    obtain ⟨hjc,hjm⟩ := htransport j hj
    have live_marked (k : ℕ) (hk : k ∈ relativeCoincidences A v axis K) :
        ∃ a, linkedState L start η (time (k+1)) = some a ∧ (η a.1.val).1 = true := by
      have hkr := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      obtain ⟨a,ha,hz⟩ := harrival k hkr
      exact ⟨a,ha,hz ▸ (htransport k hk).2⟩
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact ⟨_,_,htime _ _ (by omega) (by omega),live_marked i hi,live_marked j hj,hic,hjc⟩
  rcases lt_or_gt_of_ne hab with h | h
  · exact hh a b ha hb h
  · exact hh b a hb ha h


/-- Chronological marked opportunities retain their order when
converted to the bounded predictable schedule. -/
theorem linked_marked_pair_to_schedule (η : MarkedEnvironment d) (M K r s : ℕ)
    (eligible : ℕ → Set (MarkedEnvironment d))
    (hrs : r < s) (hsM : s < M) (hr : η ∈ eligible r) (hs : η ∈ eligible s)
    (hmr : η ∈ linkedMarkAtNext L start r) (hms : η ∈ linkedMarkAtNext L start s)
    (hcap : ((Finset.range M).filter fun j => η ∈ eligible j).card ≤ K) :
    ∃ i j : Fin K, i < j ∧
      η ∈ linkedScheduledHit L start eligible M i ∧
      η ∈ linkedScheduledHit L start eligible M j := by
  have hcut : opportunityRank eligible η M ≤ K := hcap
  have hlt := rank_lt_of_eligible eligible hs hsM
  have hrank := rank_lt_of_eligible eligible hr hrs
  let i : Fin K := ⟨opportunityRank eligible η r, by omega⟩
  let j : Fin K := ⟨opportunityRank eligible η s, by omega⟩
  refine ⟨i,j,hrank,?_,?_⟩
  · exact Set.mem_iUnion.mpr ⟨⟨r,hrs.trans hsM⟩,⟨hr,rfl⟩,hmr⟩
  · exact Set.mem_iUnion.mpr ⟨⟨s,hsM⟩,⟨hs,rfl⟩,hms⟩

end LorentzMirror.Escape.RootLate
