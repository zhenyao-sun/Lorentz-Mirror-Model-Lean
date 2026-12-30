import LorentzMirror.Escape.Coefficient.IrregularRate

open Filter MeasureTheory SimpleGraph
open scoped Topology

namespace LorentzMirror.Escape.Coefficient

private theorem runStart_is_marked {s : State d} {η : MarkedEnvironment d} {N j : ℕ}
    (hη : ValidMarks η) (hret : walk s η N = s) (hj : j ∈ runStarts (walk s η) N) :
    (answers s η j).1 = true := by
  obtain ⟨hjN,hturn⟩ := Finset.mem_filter.mp hj
  have hN := Finset.mem_range.mp hjN
  let k := prevTime N j
  have he : walk s η (k+1) = walk s η j := by
    by_cases h : j = 0
    · subst j
      have hk : k+1 = N := by simp [k,prevTime]; omega
      simpa [hk,walk] using hret
    · have hk : k+1 = j := by simp [k,prevTime,h]; omega
      rw [hk]
  have hstep : step (matchingField η) (walk s η k) = walk s η j := by
    exact (stateAt_succ _ _ _).symm.trans he
  have hh : (step (matchingField η) (walk s η k)).2.1 ≠ (walk s η k).2.1 := by
    rw [hstep]
    exact Ne.symm hturn
  have hm := turn_at_marked_site hη (walk s η k) hh
  rw [hstep] at hm
  exact hm

private theorem goodRunStarts_inj {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    {p : ℝ} (hη : ValidMarks η) (hN : 0 < N) (hcut : N ≤ cutoff p) (hret : walk s η N = s)
    (hfirst : ∀ j, 0 < j → j < N → walk s η j ≠ s) (hd : 0 < d)
    (hgood : η ∉ badShortExploration s p) :
    Set.InjOn (fun j => (walk s η j).1) (runStarts (walk s η) N : Set ℕ) := by
  obtain ⟨he,hw,_,_⟩ := goodShortReturn_compressed_isCycle hη hN hcut hret hfirst hd hgood
  let w := (compressedWalk s η N hη).copy rfl he
  have hwl : w.length = compressedLength s η N := by simpa [w] using compressedWalk_length hη
  intro j hj k hk h
  change (walk s η j).1 = (walk s η k).1 at h
  obtain ⟨a,ha,hja,hxp,_⟩ := physical_runStart_incoming hη hret hj
  obtain ⟨b,hb,hkb,hyp,_⟩ := physical_runStart_incoming hη hret hk
  have hq (a : ℕ) (ha : a < compressedLength s η N) :
      w.getVert (a+1) = compressedPoint s η N (a+1) := by
    simpa [w] using compressedWalk_getVert hη (Nat.succ_le_of_lt ha)
  have hab := hw.getVert_injOn
    (show 1 ≤ a+1 ∧ a+1 ≤ w.length from ⟨by omega, by rw [hwl]; omega⟩)
    (show 1 ≤ b+1 ∧ b+1 ≤ w.length from ⟨by omega, by rw [hwl]; omega⟩)
    (show w.getVert (a+1) = w.getVert (b+1) by rw [hq a ha,hq b hb,hxp,hyp,h])
  have hI := congrArg (compressedTime s η N) hab
  rw [hja,hkb] at hI
  have hjN := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hkN := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
  split at hI <;> split at hI <;> omega

/-- Outside the exceptional event the true number of turns is bounded by
the mark budget. This counts a possible turn at the root exactly once. -/
theorem goodShortReturn_runStarts_le_markCap {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    {p : ℝ} (hη : ValidMarks η) (hN : 0 < N) (hcut : N ≤ cutoff p) (hret : walk s η N = s)
    (hfirst : ∀ j, 0 < j → j < N → walk s η j ≠ s) (hd : 0 < d)
    (hgood : η ∉ badShortExploration s p) :
    (runStarts (walk s η) N).card ≤ shortMarkCap p := by
  classical
  rw [← Finset.card_image_of_injOn (goodRunStarts_inj hη hN hcut hret hfirst hd hgood)]
  refine (Finset.card_le_card (show _ ⊆ knownMarks s η (cutoff p) from ?_)).trans ?_
  · rintro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have hjN := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),runStart_is_marked hη hret hj⟩,rfl⟩
  · exact le_of_not_gt fun h => hgood (Or.inl h)

/-- The sum of the two axis-specific turn counts is the number of actual
turn sites in a regular class. -/
theorem regularShape_runStarts_card {s : ℕ → State d} {N n : ℕ} {i : Fin d}
    (h : RegularShape s N i n) : (runStarts s N).card = 2*(n+2) := by
  classical
  obtain ⟨k,hki,ha,hi,hk,_⟩ := h
  let R := runStarts s N
  let A := R.filter fun j => (s j).2.1 = i
  let B := R.filter fun j => (s j).2.1 = k
  have hU : A ∪ B = R := by
    ext j
    simp only [A,B,Finset.mem_union,Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun h => by
      rcases ha j (Finset.mem_range.mp (Finset.mem_filter.mp h).1) with h' | h'
      · exact Or.inl ⟨h,h'⟩
      · exact Or.inr ⟨h,h'⟩⟩
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun j ha hb =>
    hki ((Finset.mem_filter.mp hb).2.symm.trans (Finset.mem_filter.mp ha).2)
  change R.card = _
  rw [← hU,Finset.card_union_of_disjoint hd]
  change _ = 2*(n+2)
  change A.card = n+2 at hi
  change B.card = n+2 at hk
  omega


def overTurnCapEvent (hd : 0 < d) (p : ℝ) : Set (Environment d) :=
  ⋃ n : ℕ, ⋃ _ : shortMarkCap p < 2*(n+2), regularReturnEvent hd (cutoff p) n

theorem overTurnCapEvent_measure_le (hd : 0 < d) (p : ℝ) :
    environmentLaw d p (overTurnCapEvent hd p) ≤
      markedEnvironmentLaw d p (badShortExploration (root hd) p) := by
  have hm : Measurable (matchingField (d := d)) :=
    measurable_pi_iff.mpr (fun x => measurable_snd.comp (measurable_pi_apply x))
  have hE : MeasurableSet (overTurnCapEvent hd p) :=
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => measurableSet_regularReturnEvent hd _ n
  rw [← markedEnvironmentLaw_matching,Measure.map_apply hm hE]
  apply measure_mono_ae
  filter_upwards [validMarks_ae d p] with η hη
  intro h
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
  obtain ⟨hover,T,hT,hcut,⟨hret,hfirst⟩,hr⟩ := Set.mem_iUnion.mp hn
  by_contra hgood
  have hc := goodShortReturn_runStarts_le_markCap hη hT hcut hret hfirst hd hgood
  change (runStarts (stateAt (matchingField η) (root hd)) T).card ≤ shortMarkCap p at hc
  rw [regularShape_runStarts_card hr] at hc
  exact hover.not_ge hc

/-- Truncating the regular classes at their physical turn budget discards
little-o of p, before any estimate on the retained classes is used. -/
theorem overTurnCapEvent_rate (hd : 0 < d) :
    Tendsto (fun p : ℝ => (environmentLaw d p (overTurnCapEvent hd p)).toReal / p)
      (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero' _ _ (badShortExploration_rate (root hd))
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with p hp
    exact div_nonneg ENNReal.toReal_nonneg (show 0 < p from hp).le
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with p hp
    exact div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (measure_ne_top _ _) (overTurnCapEvent_measure_le hd p))
      (show 0 < p from hp).le

end LorentzMirror.Escape.Coefficient
