import LorentzMirror.Escape.Coefficient.EarExclusion
import LorentzMirror.Escape.Coefficient.RegularCircuit

open SimpleGraph

namespace LorentzMirror.Escape.Coefficient

noncomputable section

theorem compressedTime_index_of_mem {s : State d} {η : MarkedEnvironment d} {N t : ℕ}
    (ht : t ∈ separators s η N) :
    ∃ j ≤ compressedLength s η N, compressedTime s η N j = t := by
  have hr := Finset.range_orderEmbOfFin (separators s η N) (separators_card s η N)
  obtain ⟨j,hj⟩ := Set.mem_range.mp (show t ∈ Set.range (compressedTimeEmb s η N) by
    unfold compressedTimeEmb
    rw [hr]
    exact ht)
  exact ⟨j,Nat.le_of_lt_succ j.isLt,
    by rw [compressedTime_eq_index _ _ _ (Nat.le_of_lt_succ j.isLt)]; exact hj⟩

theorem compressedTime_covers {s : State d} {η : MarkedEnvironment d} {N t : ℕ} (ht : t < N) :
    ∃ j < compressedLength s η N, compressedTime s η N j ≤ t ∧
      t < compressedTime s η N (j+1) := by
  classical
  let L := compressedLength s η N
  let T := compressedTime s η N
  have h : ∃ j, j ≤ L ∧ t < T j := ⟨L,le_rfl,by simpa [L,T,compressedTime_last] using ht⟩
  obtain ⟨hj,htj⟩ := Nat.find_spec h
  have hz : Nat.find h ≠ 0 := by
    intro he
    rw [he,show T 0 = 0 from compressedTime_zero s η N] at htj
    omega
  refine ⟨Nat.find h-1,by omega,le_of_not_gt fun h' => ?_,?_⟩
  · exact Nat.find_min h (by omega) ⟨by omega,h'⟩
  · rwa [show Nat.find h-1+1=Nat.find h by omega]

theorem indexedWalk_getVert {V : Type*} {G : SimpleGraph V} (v : ℕ → V) (L : ℕ)
    (hs : ∀ j < L, G.Adj (v j) (v (j+1))) (j n : ℕ) (h : j+n ≤ L) (k : ℕ) (hk : k ≤ n) :
    (indexedWalk v L hs j n h).getVert k = v (j+k) := by
  induction n generalizing j k with
  | zero =>
    have : k = 0 := by omega
    subst k
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [indexedWalk, Walk.getVert_copy, Walk.getVert_cons_succ]
      rw [ih (j+1) (by omega) k (by omega)]
      congr 1
      omega

theorem compressedWalk_length {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    (hη : ValidMarks η) :
    (compressedWalk s η N hη).length = compressedLength s η N := by
  have hlen := congrArg List.length (indexedWalk_edges (compressedPoint s η N)
    (compressedLength s η N) (fun j hj => compressedGraph_adj hη hj) 0
    (compressedLength s η N) (by omega))
  simpa [compressedWalk] using hlen

theorem compressedWalk_getVert {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    (hη : ValidMarks η) {j : ℕ} (hj : j ≤ compressedLength s η N) :
    (compressedWalk s η N hη).getVert j = compressedPoint s η N j := by
  unfold compressedWalk
  rw [Walk.getVert_copy,indexedWalk_getVert _ _ _ _ _ _ _ hj,Nat.zero_add]

theorem closed_compressed_axis_eq {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    (hη : ValidMarks η) (hd : 0 < d)
    (he : compressedPoint s η N (compressedLength s η N) = compressedPoint s η N 0)
    {j : ℕ} (hj : j < compressedLength s η N) :
    walkAxis ((compressedWalk s η N hη).copy rfl he) (compressedGraph_axisAligned hη) hd j =
      compressedAxis s η N j := by
  let w := (compressedWalk s η N hη).copy rfl he
  have hwl : w.length = compressedLength s η N := by simpa [w] using compressedWalk_length hη
  have hj' : j < w.length := hwl ▸ hj
  have hg (k : ℕ) (hk : k ≤ compressedLength s η N) : w.getVert k = compressedPoint s η N k := by
    simpa [w] using compressedWalk_getVert hη hk
  by_contra h
  have hmove : compressedPoint s η N (j+1) ≠ compressedPoint s η N j := compressedPoint_ne hη hj
  apply hmove
  ext k
  by_cases hki : k = compressedAxis s η N j
  · subst k
    have hk := walkAxis_off w (compressedGraph_axisAligned hη) hd hj'
      (compressedAxis s η N j) (Ne.symm h)
    simpa only [hg j hj.le,hg (j+1) (Nat.succ_le_of_lt hj)] using hk
  · exact compressedPoint_axial hη hj hki


theorem compressed_axis_covers {s : State d} {η : MarkedEnvironment d} {N j t : ℕ}
    (hη : ValidMarks η) (hj : j < compressedLength s η N)
    (ha : compressedTime s η N j ≤ t) (hb : t < compressedTime s η N (j+1)) :
    (walk s η t).2.1 = compressedAxis s η N j :=
  congrArg Prod.fst (separator_velocity hη (compressedTime_mem s η N (j+1))
    (compressedTime_gap s η N hj) ha hb)

/-- The incoming segment of a physical turn ends at that turn's site.
A turn at time zero is represented by the endpoint of the final segment. -/
theorem physical_runStart_incoming {s : State d} {η : MarkedEnvironment d} {N t : ℕ}
    (hη : ValidMarks η) (hret : walk s η N = s) (ht : t ∈ runStarts (walk s η) N) :
    ∃ j < compressedLength s η N,
      compressedTime s η N (j+1) = (if t = 0 then N else t) ∧
      compressedPoint s η N (j+1) = (walk s η t).1 ∧
      compressedAxis s η N j = (walk s η (prevTime N t)).2.1 := by
  classical
  obtain ⟨htN,hturn⟩ := Finset.mem_filter.mp ht
  have hn := Finset.mem_range.mp htN
  let T := if t = 0 then N else t
  have hpos : 0 < T := by unfold T; split <;> omega
  have hbound : T ≤ N := by unfold T; split <;> omega
  have hpr : prevTime N t = T-1 := by by_cases h : t = 0 <;> simp [prevTime,T,h]
  have harr : walk s η T = walk s η t := by
    unfold T
    split
    next he => subst t; simpa [walk] using hret
    next => rfl
  have hs : T ∈ separators s η N := by
    by_cases hz : t = 0
    · simpa [T,hz] using end_mem_separators s η N
    · have htstep : walk s η t = step (matchingField η) (walk s η (prevTime N t)) := by
        rw [prevTime,if_neg hz]
        unfold walk
        rw [← stateAt_succ]
        congr 1
        omega
      have hm := turn_at_marked_site hη (walk s η (prevTime N t))
        (show (step (matchingField η) (walk s η (prevTime N t))).2.1 ≠
          (walk s η (prevTime N t)).2.1 from fun h => hturn ((congrArg (fun z : State d => z.2.1) htstep).trans h).symm)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Or.inr (Or.inl ?_)⟩
      change (η (walk s η T).1).1 = true
      rwa [harr,htstep]
  obtain ⟨k,hk,hT⟩ := compressedTime_index_of_mem hs
  have hk₀ : 0 < k := by
    by_contra! hz
    have hz' : k = 0 := by omega
    rw [hz',compressedTime_zero] at hT
    omega
  let j := k-1
  have hjk : j+1 = k := by omega
  have hj : j < compressedLength s η N := by omega
  have hb := compressedTime_lt s η N (show j < k by omega) hk
  refine ⟨j,hj,by rwa [hjk],?_,?_⟩
  · rw [compressedPoint,hjk,hT,harr]
  · symm
    apply compressed_axis_covers hη hj
    · rw [hpr]
      omega
    · rw [hpr,hjk,hT]
      omega

/-- Distinct parallel physical run starts follow from injectivity of arrival
tags on the compressed cycle. -/
theorem distinct_parallel_runStarts {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    (hη : ValidMarks η) (hd : 0 < d) (hret : walk s η N = s)
    (he : compressedPoint s η N (compressedLength s η N) = compressedPoint s η N 0)
    (haxis : (axesOf ((compressedWalk s η N hη).copy rfl he) (compressedGraph_axisAligned hη) hd).card = 2)
    (hinj : let w := (compressedWalk s η N hη).copy rfl he
      Set.InjOn (fun j =>
        let i := walkAxis w (compressedGraph_axisAligned hη) hd j
        (i,w.getVert (j+1) i)) (Finset.range w.length : Set ℕ)) :
    ∀ t ∈ runStarts (walk s η) N, ∀ t' ∈ runStarts (walk s η) N,
      sameLine (walk s η) t t' → t = t' := by
  classical
  let w := (compressedWalk s η N hη).copy rfl he
  let A := axesOf w (compressedGraph_axisAligned hη) hd
  have hw : w.length = compressedLength s η N := by simpa [w] using compressedWalk_length hη
  have hA : A.card = 2 := haxis
  have hm (t : ℕ) (ht : t < N) : (walk s η t).2.1 ∈ A := by
    obtain ⟨j,hj,hlo,hhi⟩ := compressedTime_covers ht
    refine Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by rwa [hw]),?_⟩
    exact (closed_compressed_axis_eq hη hd he hj).trans (compressed_axis_covers hη hj hlo hhi).symm
  intro t ht t' ht' hl
  obtain ⟨htN,hturn⟩ := Finset.mem_filter.mp ht
  obtain ⟨htN',hturn'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨hline,hcoord⟩ := hl
  obtain ⟨j,hj,htj,hpj,haj⟩ := physical_runStart_incoming hη hret ht
  obtain ⟨k,hk,htk,hpk,hak⟩ := physical_runStart_incoming hη hret ht'
  have hmem (j : ℕ) (hj : j < compressedLength s η N) : compressedAxis s η N j ∈ A :=
    Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (hw ▸ hj),closed_compressed_axis_eq hη hd he hj⟩
  have heA : {(walk s η t).2.1,compressedAxis s η N j} = A :=
    Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hm _ (Finset.mem_range.mp htN), Finset.singleton_subset_iff.mpr (hmem j hj)⟩)
      (by rw [hA]; simp [show (walk s η t).2.1 ≠ compressedAxis s η N j
        from fun h => hturn (haj.symm.trans h.symm)])
  have hkA := hmem k hk
  rw [← heA,Finset.mem_insert,Finset.mem_singleton] at hkA
  have hsame : compressedAxis s η N k = compressedAxis s η N j :=
    hkA.resolve_left (fun h => hturn' (hak.symm.trans (h.trans hline)))
  have hg (j : ℕ) (hj : j < compressedLength s η N) :
      w.getVert (j+1) = compressedPoint s η N (j+1) := by
    simpa [w] using compressedWalk_getVert hη (Nat.succ_le_of_lt hj)
  have heIndex : j = k := by
    apply hinj (Finset.mem_range.mpr (show j < w.length by rwa [hw]))
      (Finset.mem_range.mpr (show k < w.length by rwa [hw]))
    simp only [w,closed_compressed_axis_eq hη hd he hj,closed_compressed_axis_eq hη hd he hk]
    change (compressedAxis s η N j,w.getVert (j+1) _) =
      (compressedAxis s η N k,w.getVert (k+1) _)
    rw [hg j hj,hg k hk,hpj,hpk,hsame]
    exact Prod.ext rfl (hcoord _ (fun h => hturn (haj.symm.trans h)))
  subst k
  have heTime := htj.symm.trans htk
  split at heTime <;> split at heTime <;>
    have := Finset.mem_range.mp htN <;> have := Finset.mem_range.mp htN' <;> omega

end

end LorentzMirror.Escape.Coefficient
