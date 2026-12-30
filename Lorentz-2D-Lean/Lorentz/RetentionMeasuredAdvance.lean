module

public import Lorentz.RetentionMeasuredBridge

@[expose] public section

namespace Lorentz.UniqueRay

open Function Geometry
open scoped Classical

def filledTime {ω : Config} {e : Dart} (P : PastRetention ω e) (K k j : ℕ) : ℤ :=
  if j ≤ K then -(j : ℤ) else P.time (k+(j-K))

private theorem filledTime_tail {ω : Config} {e : Dart} (P : PastRetention ω e)
    {K k j : ℕ} (hK : -(K : ℤ) = P.time k) (hj : K ≤ j) :
    filledTime P K k j = P.time (k+(j-K)) := by
  by_cases he : K = j
  · subst j
    simpa [filledTime] using hK
  · simp [filledTime, show ¬ j ≤ K by omega]

/-- Fill all omitted gaps up to a specified retained occurrence, keeping
the original retained tail beyond that occurrence. -/
def fillPast {ω : Config} {e : Dart} (P : PastRetention ω e) (k : ℕ) : PastRetention ω e :=
  let K := (-P.time k).toNat
  have hK : -(K : ℤ) = P.time k := by
    have hz := Int.toNat_of_nonneg (show 0 ≤ -P.time k by have := P.time_le k; omega)
    dsimp [K]
    omega
  { time := filledTime P K k
    zero := by simp [filledTime]
    decreasing := by
      intro j
      by_cases hj : j < K
      · simp [filledTime,show j ≤ K by omega,show j+1 ≤ K by omega]
      · rw [filledTime_tail P (j := j+1) hK (by omega),filledTime_tail P (j := j) hK (by omega),
          show k+(j+1-K) = k+(j-K)+1 by omega]
        exact P.decreasing _
    joined := by
      intro j
      by_cases hj : j < K
      · simp only [filledTime,ite_eq_left (show j ≤ K by omega),
          ite_eq_left (show j+1 ≤ K by omega),orbit_head_geometry]
        congr 2
        omega
      · rw [filledTime_tail P (j := j+1) hK (by omega),filledTime_tail P (j := j) hK (by omega),
          show k+(j+1-K) = k+(j-K)+1 by omega]
        exact P.joined _ }

private theorem fillPast_kept {ω : Config} {e : Dart} (P : PastRetention ω e)
    (k : ℕ) {i : ℤ} (hi : P.time k ≤ i) (hi₀ : i ≤ 0) : (fillPast P k).kept i := by
  refine ⟨(-i).toNat,?_⟩
  change filledTime P (-P.time k).toNat k (-i).toNat = i
  rw [filledTime,ite_eq_left (Int.toNat_le_toNat (by omega)),Int.toNat_of_nonneg (by omega)]
  omega

private theorem fillPast_tail_contacts {ω : Config} {e : Dart} (P : PastRetention ω e) (k : ℕ)
    (h : ∃ U : Finset Vertex, ∀ j, (orbit ω e (P.time j)).tail ∈ futureVertices ω e 1 →
      (orbit ω e (P.time j)).tail ∈ U) :
    ∃ U : Finset Vertex, ∀ j, (orbit ω e ((fillPast P k).time j)).tail ∈ futureVertices ω e 1 →
      (orbit ω e ((fillPast P k).time j)).tail ∈ U := by
  obtain ⟨U,hU⟩ := h
  let K := (-P.time k).toNat
  refine ⟨U ∪ (Finset.range K).image (fun j => (orbit ω e ((fillPast P k).time j)).tail),?_⟩
  intro j hj
  by_cases h : j < K
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr h,rfl⟩)
  · have hK : -(K : ℤ) = P.time k := by
      have hz := Int.toNat_of_nonneg (show 0 ≤ -P.time k by have := P.time_le k; omega)
      dsimp [K]
      omega
    have ht : (fillPast P k).time j = P.time (k+(j-K)) := filledTime_tail P (j := j) hK (by omega)
    rw [ht] at hj ⊢
    exact Finset.mem_union_left _ (hU _ hj)

private theorem fillPast_gap_support {ω : Config} {e : Dart} (P : PastRetention ω e)
    (hb : Injective fun i : ℤ => (orbit ω e i).bond) (k : ℕ) (f : Vertex)
    (h : (support fun j => (P.gapTrail hb j).index f).Finite) :
    (support fun j => ((fillPast P k).gapTrail hb j).index f).Finite := by
  let K := (-P.time k).toNat
  have hK : -(K : ℤ) = P.time k := by
    have hz := Int.toNat_of_nonneg (show 0 ≤ -P.time k by have := P.time_le k; omega)
    dsimp [K]
    omega
  refine ((Set.finite_Iio K).union (h.image (fun j => K+(j-k)))).subset ?_
  intro j hj
  by_cases hlt : j < K
  · exact Or.inl hlt
  · right
    refine ⟨k+(j-K),?_,by dsimp; omega⟩
    change ((fillPast P k).gapTrail hb j).index f ≠ 0 at hj
    change (P.gapTrail hb (k+(j-K))).index f ≠ 0
    change trailFaceIndex ((fillPast P k).gapDarts j) f ≠ 0 at hj
    change trailFaceIndex (P.gapDarts (k+(j-K))) f ≠ 0
    unfold PastRetention.gapDarts at hj ⊢
    change trailFaceIndex (orbitIntervalDarts ω e
      (filledTime P K k (j+1)+1) (filledTime P K k j-(filledTime P K k (j+1)+1)).toNat) f ≠ 0 at hj
    rw [filledTime_tail P (j := j+1) hK (by omega),filledTime_tail P (j := j) hK (by omega),
      show k+(j+1-K) = k+(j-K)+1 by omega] at hj
    exact hj

private theorem shiftedPast_outward {ω : Config} {e : Dart} (R : CutRetentions ω e) (j : ℕ) :
    R.shiftedPast.outward (j+1) = R.past.outward j := by
  unfold PastRetention.outward
  change (orbit ω (successor ω e) (R.past.time j-1)).reverse = _
  rw [orbit_successor_root,sub_add_cancel]

private theorem shiftedPast_finite_contacts {ω : Config} {e : Dart} (R : CutRetentions ω e)
    (h : ∃ U : Finset Vertex, ∀ j, (R.past.outward j).tail ∈ fullHalfVertices ω e.reverse →
      (R.past.outward j).tail ∈ U) :
    ∃ U : Finset Vertex, ∀ j,
      (R.shiftedPast.outward j).tail ∈ fullHalfVertices ω (successor ω e).reverse →
      (R.shiftedPast.outward j).tail ∈ U := by
  obtain ⟨U,hU⟩ := h
  refine ⟨insert (R.shiftedPast.outward 0).tail U,?_⟩
  rintro (j | j) hj
  · exact Finset.mem_insert_self _ _
  · rw [shiftedPast_outward] at hj ⊢
    apply Finset.mem_insert_of_mem
    apply hU j
    obtain ⟨i,hi,hh⟩ := hj
    refine ⟨i-1,by omega,?_⟩
    simpa only [orbit_reverse_successor_root] using hh

private theorem shifted_finite_contours {ω : Config} {e : Dart} (R : CutRetentions ω e)
    (hk : R.retainedTime 1)
    (hb : Injective fun i : ℤ => (orbit ω e i).bond)
    (hb' : Injective fun i : ℤ => (orbit ω (successor ω e) i).bond) (f : Vertex)
    (hC : (support fun C : PhysicalContour ω => C.trail.index f).Finite)
    (hP : (support fun j => (R.past.gapTrail hb j).index f).Finite)
    (hM : (support fun j => (R.future.gapTrail
      (CutRetentions.reverse_orbit_bond_injective hb) j).index f).Finite) :
    (support fun c => ((R.shift hk).contours hb' c).index f).Finite := by
  apply finite_cut_contour_support _ hb' _ hC
  · apply (hP.image Nat.succ).subset
    rintro (j | j) hj
    · change trailFaceIndex (R.shiftedPast.gapDarts 0) f ≠ 0 at hj
      rw [R.shiftedPast_gap_zero] at hj
      exact (hj rfl).elim
    · refine ⟨j,?_ ,rfl⟩
      change trailFaceIndex (R.shiftedPast.gapDarts (j+1)) f ≠ 0 at hj
      rwa [R.shiftedPast_gap] at hj
  · apply hM.preimage Nat.succ_injective.injOn |>.subset
    intro j hj
    change trailFaceIndex ((R.shiftedFuture hk).gapDarts j) f ≠ 0 at hj
    rwa [R.shiftedFuture_gap] at hj

private theorem finite_crossing_near_cut {ω : Config} {e : Dart} (R : CutRetentions ω e)
    (he : ¬ Periodic ω e)
    (h : ∃ U : Finset Vertex, ∀ j, (orbit ω e (R.past.time j)).tail ∈ futureVertices ω e 1 →
      (orbit ω e (R.past.time j)).tail ∈ U)
    (k : ℤ) (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1) :
    (support (cutCrossingBit (RetainedCrossing ω e {t | R.retainedTime t}) k)).Finite := by
  obtain ⟨U,hU⟩ := h
  let V := insert (orbit ω e 1).tail U
  have hf := finite_orbit_visits he V
  apply (hf.prod hf).subset
  rintro ⟨a,b⟩ hz
  have hc : RetainedCrossing ω e {t | R.retainedTime t} (a,b) ∧ a ≤ k ∧ k < b := by
    by_contra hn
    exact hz (by simp [cutCrossingBit,hn])
  obtain ⟨⟨_,hv,_,_,ha,_,_⟩,hle,hlt⟩ := hc
  have hmem : (orbit ω e a).tail ∈ V := by
    by_cases ha₁ : a = 1
    · simp [V,ha₁]
    · have hap : R.past.kept a := by
        rcases ha with h | ⟨j,hj⟩
        · exact h
        · have hj' := R.future.time_le j
          have hzero : a = 0 := by omega
          exact ⟨0,R.past.zero.trans hzero.symm⟩
      obtain ⟨j,hj⟩ := hap
      have hF : (orbit ω e (R.past.time j)).tail ∈ futureVertices ω e 1 :=
        ⟨b,by omega,hv.symm.trans (by rw [hj])⟩
      exact Finset.mem_insert_of_mem (hj ▸ hU j hF)
  refine ⟨hmem,?_⟩
  change (orbit ω e b).tail ∈ V
  rwa [← hv]

private theorem common_stretch {ω : Config} {e : Dart} (R : CutRetentions ω e)
    (he : ¬ Periodic ω e) :
    ∃ k : ℕ, let S : CutRetentions ω e := ⟨fillPast R.past k,fillPast R.future k⟩
      S.retainedTime 1 ∧
        ∀ i, (orbit ω e i).tail = (orbit ω e 1).tail →
          S.retainedTime (i-1) ∧ S.retainedTime i := by
  let visits := {i : ℤ | (orbit ω e i).tail = (orbit ω e 1).tail}
  have hf : visits.Finite := by simpa [visits] using finite_orbit_visits he {(orbit ω e 1).tail}
  obtain ⟨a,ha⟩ := hf.bddBelow
  obtain ⟨b,hb⟩ := hf.bddAbove
  obtain ⟨k,hk⟩ := exists_nat_gt (max (1-a) (max b 1))
  let S : CutRetentions ω e := ⟨fillPast R.past k, fillPast R.future k⟩
  have hkeep (j : ℤ) (hj₁ : -(k : ℤ) ≤ j) (hj₂ : j ≤ k) : S.retainedTime j := by
    by_cases h : j ≤ 0
    · exact Or.inl (fillPast_kept _ _ ((R.past.time_le k).trans hj₁) h)
    · exact Or.inr (fillPast_kept _ _ ((R.future.time_le k).trans (by omega)) (by omega))
  refine ⟨k,hkeep 1 (by omega) (by omega),?_⟩
  intro i hi
  have hiL : a ≤ i := ha hi
  have hiH : i ≤ b := hb hi
  exact ⟨hkeep (i-1) (by omega) (by omega),hkeep i (by omega) (by omega)⟩

theorem GoodRetainedPair.retainedContourSign_advance {code : Dart ↪ ℕ} {ω : Config}
    {e : Dart} {p m p' m' : ℕ → ℤ} (hu : HasUniqueDoubleRay ω) (he : ¬ Periodic ω e)
    (h : GoodRetainedPair code ω e p m) (h' : GoodRetainedPair code ω (successor ω e) p' m') :
    retainedContourSign code ω (successor ω e) p' m' = retainedContourSign code ω e p m := by
  let next := successor ω e
  have hn : ¬ Periodic ω next := (periodic_orbit_iff ω e 1).not.mpr he
  rw [h'.retainedContourSign_eq_physicalSign hn,h.retainedContourSign_eq_physicalSign he]
  apply congrArg retentionBitSign
  let R := h.cuts
  obtain ⟨k,hk,hstretch⟩ := common_stretch R he
  let S : CutRetentions ω e := ⟨fillPast R.past k,fillPast R.future k⟩
  let hb := orbit_bond_injective he
  let hb' := orbit_bond_injective hn
  have hR : ∀ f, (support fun c => (R.contours hb c).index f).Finite := h.finite_contours hb
  have hC (f : Vertex) : (support fun C : PhysicalContour ω => C.trail.index f).Finite :=
    finite_physicalContour_index_support (h.physical_support f)
  have hP (f : Vertex) : (support fun j => (S.past.gapTrail hb j).index f).Finite := by
    apply fillPast_gap_support
    simpa only [omittedIndex_compat, R,GoodRetainedPair.cuts] using h.past_support f
  have hM (f : Vertex) : (support fun j => (S.future.gapTrail
      (CutRetentions.reverse_orbit_bond_injective hb) j).index f).Finite := by
    apply fillPast_gap_support
    simpa only [omittedIndex_compat,R,GoodRetainedPair.cuts] using h.future_support f
  have hS (f : Vertex) := finite_cut_contour_support S hb f (hC f) (hP f) (hM f)
  let T := S.shift hk
  have hT (f : Vertex) := shifted_finite_contours S hk hb hb' f (hC f) (hP f) (hM f)
  have hpast := fillPast_tail_contacts R.past k h.past_contacts
  have hfuture := fillPast_tail_contacts R.future k h.future_contacts
  obtain ⟨U,hU⟩ := finite_outward_contacts_of_tail_contacts R.past h.past_contacts
  obtain ⟨V,hV⟩ := finite_outward_contacts_of_tail_contacts S.future hfuture
  have hre : ¬ Periodic ω e.reverse := (periodic_reverse ω e).not.mpr he
  have hRS := R.physicalRetentionSignBit_independent S hb (orbit_visit_cap he) U V
    (finite_orbit_visits he) (finite_orbit_visits hre) hU (by simpa using hV) (hR _) (hS _)
  have hu' : ∀ d, ¬ Periodic ω d → SameTrajectory ω e d := by
    obtain ⟨root,_,hroot⟩ := hu
    exact fun d hd => (sameTrajectory_iff_sameRay ω e d).mpr ((hroot e he).symm.trans (hroot d hd))
  have hTS := S.physicalRetentionSignBit_shift hb hb' he hu' hk hstretch
    (fun i j hi hj hᵢ hⱼ => orbit_visit_cap he i j 1 hi hj hᵢ hⱼ)
    (finite_crossing_near_cut S he hpast 0 (by decide) (by decide))
    (finite_crossing_near_cut S he hpast 1 (by decide) (by decide))
    (hS _) (hS _) (hT _)
  obtain ⟨X,hX⟩ := shiftedPast_finite_contacts S
    (finite_outward_contacts_of_tail_contacts S.past hpast)
  obtain ⟨Y,hY⟩ := finite_outward_contacts_of_tail_contacts h'.cuts.future h'.future_contacts
  have hrn : ¬ Periodic ω next.reverse := (periodic_reverse ω next).not.mpr hn
  have hTH := T.physicalRetentionSignBit_independent h'.cuts hb' (orbit_visit_cap hn) X Y
    (finite_orbit_visits hn) (finite_orbit_visits hrn) hX (by simpa using hY)
    (hT _) (h'.finite_contours _ _)
  exact hTH.symm.trans (hTS.trans hRS.symm)

end Lorentz.UniqueRay
