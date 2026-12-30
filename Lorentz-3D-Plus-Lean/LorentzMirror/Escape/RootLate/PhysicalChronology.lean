import LorentzMirror.Escape.RootLate.ChronologicalCoincidence
import LorentzMirror.Escape.RootLate.PhysicalLinkedWindow
import LorentzMirror.Escape.Coefficient.PhysicalRunStarts

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ} {region : Finset (Site d)}
  (L : ExteriorLinks ↥region d) (start : ↥region × Port d)

/-- The physical trace cut at all marked sites satisfies the chronological
requirements of the linked coincidence bound inside an interior window. -/
theorem physical_chronological_of_relative (η : MarkedEnvironment d) (hη : ValidMarks η)
    (s : State d) (seed N B : ℕ)
    (hseed : (η s.1).1 = true)
    (hlink : ∀ t ≤ N, ∃ a, linkedState L start η (seed+t) = some a ∧
      a.1.val = (walk s η t).1 ∧
      (∀ ht : 0 < t, a.2.1 = (walk s η (t-1)).2.1))
    (hold : ∀ t, 0 < t → t < N → (walk s η t).1 ≠ s.1)
    (hcap : ∀ t ≤ N, (linkedKnownMarks L start η (seed+t)).card ≤ B)
    (hend : (walk s η N).1 ∈ insert s.1 (insert (0 : Site d) (linkedKnownMarks L start η seed)))
    {j : ℕ}
    (hj : j ∈ relativeCoincidences
      (insert (compressedPoint s η N 0) (insert (0 : Site d) (linkedKnownMarks L start η seed)))
      (compressedPoint s η N) (compressedAxis s η N) (compressedLength s η N)) :
    η ∈ linkedCoincidence L start B (seed + compressedTime s η N (j+1)) ∧
      (η (compressedPoint s η N (j+1))).1 = true := by
  let K := compressedLength s η N
  let T := compressedTime s η N
  have hT (i : ℕ) : T i ≤ N :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (compressedTime_mem s η N i)).1)
  have hT0 : T 0 = 0 := compressedTime_zero s η N
  have hP0 : compressedPoint s η N 0 = s.1 := by rw [compressedPoint,compressedTime_zero]; rfl
  have hTL : T K = N := compressedTime_last s η N
  have hLT (i j : ℕ) (hij : i < j) (hj : j ≤ K) : T i < T j :=
    compressedTime_lt s η N hij hj
  refine chronological_of_relative L start η (compressedPoint s η N)
    (compressedAxis s η N) (fun i => seed+T i) seed B K (by simp [hT0])
    (fun i j hij hj => Nat.add_lt_add_left (hLT i j hij hj) _) ?_ ?_ ?_ ?_
    (fun j _ => hcap _ (hT (j+1))) hj ?_
  · intro i _
    obtain ⟨a,ha,hz,_⟩ := hlink (T i) (hT i)
    exact ⟨a,ha,hz⟩
  · intro i hi
    by_cases hz : i = 0
    · simpa [hz,hP0] using hseed
    · have hp := hLT 0 i (Nat.pos_of_ne_zero hz) hi.le
      have hN := hLT i K hi le_rfl
      rw [hT0] at hp
      rw [hTL] at hN
      have hm := (Finset.mem_filter.mp (compressedTime_mem s η N i)).2
      rcases hm with h | h | h
      · exact False.elim (hold (T i) hp hN h)
      · exact h
      · exact False.elim (hN.ne h)
  · intro j hj a ha
    have hb := hLT j (j+1) (Nat.lt_succ_self _) (Nat.succ_le_of_lt hj)
    obtain ⟨b,hb',_,haxis⟩ := hlink (T (j+1)) (hT (j+1))
    have he : b = a := Option.some.inj (hb'.symm.trans ha)
    rw [← he,haxis (by omega)]
    exact compressed_axis_covers hη hj (by omega : T j ≤ T (j+1)-1)
      (by omega : T (j+1)-1 < T (j+1))
  · intro j hj k hk hk' a ha hm
    let t := k-seed
    have he : seed + t = k := by omega
    have ht : t < T (j+1) := by omega
    obtain ⟨b,hb,hsite,_⟩ := hlink t (ht.le.trans (hT _))
    rw [he] at hb
    have hab : a = b := Option.some.inj (ha.symm.trans hb)
    rw [hab,hsite] at hm ⊢
    have hs : t ∈ separators s η N :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hT (j+1); omega),Or.inr (Or.inl hm)⟩
    obtain ⟨i,hi,hit⟩ := compressedTime_index_of_mem hs
    have hle : i ≤ j := by
      by_contra! hgt
      rcases eq_or_lt_of_le (show j+1 ≤ i by omega) with hEq | hlt
      · subst i
        exact ht.ne hit.symm
      · exact (not_lt_of_ge (show T (j+1) ≤ t from hit ▸ (hLT (j+1) i hlt hi).le)) ht
    exact mem_visited.mpr ⟨i,hle,by simp [compressedPoint,hit]⟩
  · have hlast : compressedPoint s η N K = (walk s η N).1 :=
      congrArg (fun t => (walk s η t).1) hTL
    rwa [hP0,hlast]


/-- Under the physical exterior routing, the same correspondence
applies with a fixed exterior and the actual frozen seed arrival. -/
theorem frozen_root_window_relative_hit (region : Finset (Site d)) (η : MarkedEnvironment d)
    (hη : ValidMarks η) (exterior : Environment d)
    (hexterior : ∀ x ∉ region, exterior x = matchingField η x)
    (keep : Set (Site d)) (hkeep : ∀ x ∈ region, x ∈ keep)
    (start a : GridState region) (seed N B : ℕ)
    (hfirst : linkedState (physicalExteriorLinksWithin region exterior keep) start η seed = some a)
    (hin : ∀ t ≤ N, (nextIncoming (matchingField η) (reverseState (outState region a)) t).1 ∈ region)
    (hseed : (η a.1.val).1 = true) :
    let L := physicalExteriorLinksWithin region exterior keep
    let s : State d := (a.1.val,(η a.1.val).2 a.2)
    let A := insert s.1 (insert (0 : Site d) (linkedKnownMarks L start η seed))
    (∀ t, 0 < t → t < N → (walk s η t).1 ∉ A) →
    (walk s η N).1 ∈ A →
    (∀ t ≤ N, (linkedKnownMarks L start η (seed+t)).card ≤ B) →
    ∀ j ∈ relativeCoincidences A (compressedPoint s η N) (compressedAxis s η N)
        (compressedLength s η N),
      η ∈ linkedCoincidence L start B (seed+compressedTime s η N (j+1)) ∧
        (η (compressedPoint s η N (j+1))).1 = true := by
  intro L s A hold hend hcap j hj
  have hfirstPoint : compressedPoint s η N 0 = s.1 := by
    rw [compressedPoint,compressedTime_zero]
    rfl
  refine physical_chronological_of_relative L start η hη s seed N B hseed ?_ ?_ hcap hend ?_
  · exact linked_interior_from_seed region η exterior hexterior keep hkeep start a seed N hfirst hin
  · intro t ht hN he
    exact hold t ht hN (Finset.mem_insert.mpr (Or.inl he))
  · simpa only [hfirstPoint] using hj


/-- The deficit of a compressed physical suffix supplies two scheduled
hits, provided the actual predictable selection has the indicated cap. -/
theorem physical_deficit_to_scheduled (η : MarkedEnvironment d) (hη : ValidMarks η)
    (s : State d) (seed N B M K : ℕ) (hM : seed+N < M)
    (hseed : (η s.1).1 = true)
    (hlink : ∀ t ≤ N, ∃ a, linkedState L start η (seed+t) = some a ∧
      a.1.val = (walk s η t).1 ∧
      (∀ ht : 0 < t, a.2.1 = (walk s η (t-1)).2.1))
    (hold : ∀ t, 0 < t → t < N → (walk s η t).1 ≠ s.1)
    (hcap : ∀ t ≤ N, (linkedKnownMarks L start η (seed+t)).card ≤ B)
    (hend : (walk s η N).1 ∈ insert s.1 (insert (0 : Site d) (linkedKnownMarks L start η seed)))
    (gate : ℕ → Set (MarkedEnvironment d))
    (hgate : ∀ t ≤ N, η ∈ gate (seed+t)) :
    let A := insert (compressedPoint s η N 0)
      (insert (0 : Site d) (linkedKnownMarks L start η seed))
    let eligible := fun j => gate j ∩ linkedCoincidence L start B j
    ((Finset.range M).filter fun j => η ∈ eligible j).card ≤ K →
    deficit (recorded A (compressedPoint s η N) (compressedLength s η N)) ≥ deficit A + 2 →
    ∃ i j : Fin K, i < j ∧
      η ∈ linkedScheduledHit L start eligible M i ∧
      η ∈ linkedScheduledHit L start eligible M j := by
  intro A eligible hK hdef
  let time := fun j => seed+compressedTime s η N j
  have htN (j : ℕ) : compressedTime s η N j ≤ N :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (compressedTime_mem s η N j)).1)
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (show 1 <
    (relativeCoincidences A (compressedPoint s η N) (compressedAxis s η N)
      (compressedLength s η N)).card by
    have he := relativeCoincidences_eq_deficit A (compressedPoint s η N)
      (compressedAxis s η N) (compressedLength s η N) (Finset.mem_insert_self _ _)
      (fun _ hj _ hax => compressedPoint_axial hη hj hax)
    omega)
  have hit (i : ℕ) (hi : i ∈ relativeCoincidences A (compressedPoint s η N) (compressedAxis s η N)
      (compressedLength s η N)) :
      η ∈ eligible (time (i+1)) ∧ η ∈ linkedMarkAtNext L start (time (i+1)) := by
    obtain ⟨hc,hm⟩ := physical_chronological_of_relative L start η hη s seed N B
      hseed hlink hold hcap hend hi
    obtain ⟨a,ha,hx,_⟩ := hlink (compressedTime s η N (i+1)) (htN (i+1))
    refine ⟨⟨hgate _ (htN (i+1)),hc⟩,?_⟩
    change ∃ b, linkedState L start η (time (i+1)) = some b ∧ (η b.1.val).1 = true
    exact ⟨a,ha,hx ▸ hm⟩
  have schedule (i j : ℕ)
      (hi : i ∈ relativeCoincidences A (compressedPoint s η N) (compressedAxis s η N)
        (compressedLength s η N))
      (hj : j ∈ relativeCoincidences A (compressedPoint s η N) (compressedAxis s η N)
        (compressedLength s η N)) (hl : i < j) :
      ∃ i j : Fin K, i < j ∧
        η ∈ linkedScheduledHit L start eligible M i ∧
        η ∈ linkedScheduledHit L start eligible M j := by
    obtain ⟨he1,hm1⟩ := hit i hi
    obtain ⟨he2,hm2⟩ := hit j hj
    have hjs := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have ht : time (i+1) < time (j+1) :=
      Nat.add_lt_add_left (compressedTime_lt s η N (by omega) (by omega)) seed
    refine linked_marked_pair_to_schedule L start η M K _ _ eligible ht
      (by have := htN (j+1); dsimp [time]; omega) he1 he2 hm1 hm2 ?_
    convert hK using 1
    congr 1
    ext k
    simp only [Finset.mem_filter]
  rcases lt_or_gt_of_ne hij with hl | hl
  · exact schedule i j hi hj hl
  · exact schedule j i hj hi hl

end LorentzMirror.Escape.RootLate
