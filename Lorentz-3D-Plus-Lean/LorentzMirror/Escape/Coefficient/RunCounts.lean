import LorentzMirror.Escape.Coefficient.PhysicalRunStarts

open Finset

namespace LorentzMirror.Escape.Coefficient

private theorem prevTime_lt {N j : ℕ} (hj : j < N) : prevTime N j < N := by
  unfold prevTime
  split <;> omega

private theorem sum_prevTime (f : ℕ → ℤ) (N : ℕ) :
    (∑ j ∈ range N, f (prevTime N j)) = ∑ j ∈ range N, f j := by
  cases N with
  | zero => simp
  | succ N =>
    rw [sum_range_succ' (fun j => f (prevTime (N+1) j)),sum_range_succ f]
    simp [prevTime]

theorem planar_runCounts_eq {r : ℕ → State d} {N : ℕ} {i k : Fin d}
    (hik : i ≠ k) (haxis : ∀ j < N, (r j).2.1 = i ∨ (r j).2.1 = k) :
    ((runStarts r N).filter fun j => (r j).2.1 = i).card =
      ((runStarts r N).filter fun j => (r j).2.1 = k).card := by
  classical
  let f := fun j => if (r j).2.1 = i then (1 : ℤ) else 0
  have h (j : ℕ) (hj : j ∈ range N) :
      (if j ∈ runStarts r N ∧ (r j).2.1 = i then (1 : ℤ) else 0) -
      (if j ∈ runStarts r N ∧ (r j).2.1 = k then (1 : ℤ) else 0) =
        f j - f (prevTime N j) := by
    rcases haxis j (mem_range.mp hj) with hr | hr <;>
      rcases haxis _ (prevTime_lt (mem_range.mp hj)) with hp | hp <;>
      simp [f,runStarts,hj,hr,hp,hik,Ne.symm hik]
  have he := sum_congr rfl h
  rw [sum_sub_distrib,sum_sub_distrib,sum_prevTime,sub_self] at he
  simp only [← filter_filter, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at he
  have hfilter : (range N).filter (· ∈ runStarts r N) = runStarts r N := by
    ext j
    simp [runStarts]
  rw [hfilter] at he
  omega

private theorem exists_port_runStart {r : ℕ → State d} {N : ℕ} {v : Port d}
    (hprev : ∀ j < N, (r (prevTime N j)).2.1 = (r j).2.1 →
      (r (prevTime N j)).2 = (r j).2)
    (h₁ : ∃ j < N, (r j).2 = v) (h₂ : ∃ j < N, (r j).2 ≠ v) :
    ∃ j ∈ runStarts r N, (r j).2 = v := by
  classical
  by_contra! h
  have he (j : ℕ) (hj : j < N) (hv : (r j).2 = v) : (r (prevTime N j)).2 = v := by
    have ha : (r (prevTime N j)).2.1 = (r j).2.1 := by
      by_contra hh
      exact h j (mem_filter.mpr ⟨mem_range.mpr hj,hh⟩) hv
    exact (hprev j hj ha).trans hv
  have hprefix (j : ℕ) (hj : j < N) (hv : (r j).2 = v) :
      ∀ k ≤ j, (r k).2 = v := by
    induction j with
    | zero =>
      intro k hk
      have hk' : k = 0 := by omega
      subst k
      exact hv
    | succ j ih =>
      intro k hk
      by_cases h' : k = j+1
      · simpa [h'] using hv
      · have hp := he (j+1) hj hv
        exact ih (by omega) (by simpa [prevTime] using hp) k (by omega)
  obtain ⟨j,hj,hv⟩ := h₁
  obtain ⟨k,hk,hne⟩ := h₂
  have hzero := hprefix j hj hv 0 (Nat.zero_le _)
  apply hne
  exact hprefix (N-1) (by omega) (by simpa [prevTime] using he 0 (by omega) hzero) k (by omega)

private theorem physical_sameAxis_prev {ω : Environment d} {s : State d} {N j : ℕ}
    (hret : stateAt ω s N = s) (hj : j < N)
    (he : (stateAt ω s (prevTime N j)).2.1 = (stateAt ω s j).2.1) :
    (stateAt ω s (prevTime N j)).2 = (stateAt ω s j).2 := by
  by_cases hz : j = 0
  · subst j
    have hs : N - 1 + 1 = N := by omega
    rw [prevTime,if_pos rfl]
    have hstep := stateAt_direction_of_same_axis ω s (N-1)
    rw [hs,hret] at hstep
    exact (hstep (by simpa [prevTime] using he)).symm
  · have hs : j - 1 + 1 = j := by omega
    rw [prevTime,if_neg hz] at he ⊢
    have hstep := stateAt_direction_of_same_axis ω s (j-1)
    rw [hs] at hstep
    exact (hstep he).symm

private theorem physical_displacements_sum {ω : Environment d} {s : State d} (N : ℕ) (i : Fin d) :
    ∑ j ∈ range N, (stateAt ω s j).2.displacement i = (stateAt ω s N).1 i - s.1 i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,ih,stateAt_succ]
    change (stateAt ω s N).1 i - s.1 i + (stateAt ω s N).2.displacement i =
      ((stateAt ω s N).1 + (stateAt ω s N).2.displacement) i - s.1 i
    rw [Pi.add_apply]
    omega

private theorem physical_both_signs {ω : Environment d} {s : State d} {N : ℕ}
    (hret : stateAt ω s N = s) (i : Fin d) (hi : ∃ j < N, (stateAt ω s j).2.1 = i)
    (b : Bool) : ∃ j < N, (stateAt ω s j).2 = (i,b) := by
  classical
  let f := fun j => if b then -(stateAt ω s j).2.displacement i else (stateAt ω s j).2.displacement i
  by_contra! h
  have hnonneg (j : ℕ) (hj : j < N) : 0 ≤ f j := by
    by_cases hj' : (stateAt ω s j).2.1 = i
    · have hc : (stateAt ω s j).2.2 ≠ b :=
        fun he => h j hj (Prod.ext hj' he)
      cases b <;> cases he : (stateAt ω s j).2.2 <;> simp_all [f,Port.displacement]
    · simp [f,Port.displacement,Ne.symm hj']
  obtain ⟨j,hj,hji⟩ := hi
  have hjpos : 0 < f j := by
    have hc : (stateAt ω s j).2.2 ≠ b :=
      fun he => h j hj (Prod.ext hji he)
    cases b <;> cases he : (stateAt ω s j).2.2 <;> simp_all [f,Port.displacement]
  have hle := single_le_sum (f := f) (fun j hj => hnonneg j (mem_range.mp hj)) (mem_range.mpr hj)
  have hsum : ∑ j ∈ range N, f j = 0 := by
    have hs := physical_displacements_sum (ω := ω) (s := s) N i
    rw [hret,sub_self] at hs
    cases b <;> simp [f,hs,sum_neg_distrib]
  omega

theorem physical_runCount_ge_two {ω : Environment d} {s : State d} {N : ℕ}
    (hret : stateAt ω s N = s) (i : Fin d) (hi : ∃ j < N, (stateAt ω s j).2.1 = i) :
    2 ≤ ((runStarts (stateAt ω s) N).filter fun j => (stateAt ω s j).2.1 = i).card := by
  have hn := physical_both_signs hret i hi false
  have hp := physical_both_signs hret i hi true
  have hne (b : Bool) : ∃ j < N, (stateAt ω s j).2 ≠ (i,b) := by
    obtain ⟨j,hj,he⟩ := physical_both_signs hret i hi (!b)
    exact ⟨j,hj,by cases b <;> simp [he]⟩
  obtain ⟨j,hj,hej⟩ := exists_port_runStart (fun _ hj => physical_sameAxis_prev hret hj) hn (hne false)
  obtain ⟨k,hk,hek⟩ := exists_port_runStart (fun _ hk => physical_sameAxis_prev hret hk) hp (hne true)
  exact one_lt_card_iff.mpr ⟨j,k,mem_filter.mpr ⟨hj,by simp [hej]⟩,
    mem_filter.mpr ⟨hk,by simp [hek]⟩,fun he => by subst k; have hh := congrArg Prod.snd (hej.symm.trans hek); simp at hh⟩


/-- The actual short physical return has a regular shape off the exceptional
exploration event. This includes the exact run count required by the classes. -/
theorem goodShortReturn_regularShape {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    {p : ℝ} (hη : ValidMarks η) (hN : 0 < N) (hcut : N ≤ cutoff p) (hret : walk s η N = s)
    (hfirst : ∀ j, 0 < j → j < N → walk s η j ≠ s) (hd : 0 < d)
    (hgood : η ∉ badShortExploration s p) :
    ∃ n, RegularShape (walk s η) N s.2.1 n := by
  classical
  obtain ⟨he,_,haxes,hinj⟩ := goodShortReturn_compressed_isCycle hη hN hcut hret hfirst hd hgood
  let w := (compressedWalk s η N hη).copy rfl he
  let A := axesOf w (compressedGraph_axisAligned hη) hd
  have hw : w.length = compressedLength s η N := by simpa [w] using compressedWalk_length hη
  have hA : A.card = 2 := haxes
  have hm (t : ℕ) (ht : t < N) : (walk s η t).2.1 ∈ A := by
    obtain ⟨j,hj,hlo,hhi⟩ := compressedTime_covers ht
    refine mem_image.mpr ⟨j,mem_range.mpr (by rwa [hw]),?_⟩
    exact (closed_compressed_axis_eq hη hd he hj).trans (compressed_axis_covers hη hj hlo hhi).symm
  let i := s.2.1
  have hi : i ∈ A := by simpa [i,walk] using hm 0 hN
  obtain ⟨k,hk,hki⟩ := exists_mem_ne (show 1 < A.card by omega) i
  have hpair : {i,k} = A := eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hk⟩) (by simp [hA,hki.symm])
  have haxis (j : ℕ) (hj : j < N) : (walk s η j).2.1 = i ∨ (walk s η j).2.1 = k := by
    have ht := hm j hj
    rwa [← hpair,mem_insert,mem_singleton] at ht
  have hcount := planar_runCounts_eq hki.symm haxis
  have htwo := physical_runCount_ge_two (ω := matchingField η) hret i
    ⟨0,hN,by simp [i]⟩
  let m := ((runStarts (walk s η) N).filter fun j => (walk s η j).2.1 = i).card
  have hm' : 2 ≤ m := htwo
  refine ⟨m-2,k,hki,haxis,?_ ,?_ ,distinct_parallel_runStarts hη hd hret he haxes hinj⟩
  · change m = _
    omega
  · change m = _ at hcount
    omega

end LorentzMirror.Escape.Coefficient
