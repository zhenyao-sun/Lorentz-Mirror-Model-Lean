import LorentzMirror.Escape.RootLate.ChronologicalCoincidence
import LorentzMirror.Escape.RootLate.PhysicalRouting
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

open MeasureTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d : ℕ} {region : Finset (Site d)}
  (L : ExteriorLinks ↥region d) (start : GridState region)

def linkedFreshMark (j : ℕ) : Set (MarkedEnvironment d) :=
  {η | linkedFreshLive L start η j} ∩ linkedMarkAtNext L start j

theorem linkedFreshLive_history (j : ℕ) :
    linkedHistoryEvent L start j {η | linkedFreshLive L start η j} := by
  intro η ξ h
  unfold linkedFreshLive
  apply exists_congr
  intro a
  rw [linkedState_history_eq L start h le_rfl]
  refine and_congr_right fun _ => forall_congr' fun k => ?_
  refine imp_congr_right fun hk => ?_
  exact forall_congr' fun y => by rw [linkedState_history_eq L start h hk.le]

theorem linkedFreshMark_history (j : ℕ) :
    linkedHistoryEvent L start (j+1) (linkedFreshMark L start j) :=
  ((linkedFreshLive_history L start j).mono_time (Nat.le_succ _)).inter (linkedMarkAtNext_history L start j)

def linkedJointMarks (I : Finset ℕ) : Set (MarkedEnvironment d) :=
  {η | ∀ i ∈ I, η ∈ linkedFreshMark L start i}

theorem linkedJointMarks_le {p : ℝ} (hp : p ∈ Set.Icc 0 1) (I : Finset ℕ) :
    Coefficient.markedEnvironmentLaw d p (linkedJointMarks L start I) ≤ (ENNReal.ofReal p)^I.card := by
  induction I using Finset.induction_on_max with
  | empty =>
    rw [show linkedJointMarks L start ∅ = Set.univ by ext η; simp [linkedJointMarks],
      measure_univ,Finset.card_empty,pow_zero]
  | insert j I hI ih =>
    have hj : j ∉ I := fun h => (hI j h).false
    let A : Set (MarkedEnvironment d) := linkedJointMarks L start I ∩ {η | linkedFreshLive L start η j}
    have hpre : linkedHistoryEvent L start j (linkedJointMarks L start I) := by
      intro η ξ h
      exact forall_congr' fun k => forall_congr' fun hk =>
        ((linkedFreshMark_history L start k).mono_time (hI k hk)) h
    have hA : linkedHistoryEvent L start j A := hpre.inter (linkedFreshLive_history L start j)
    have he : linkedJointMarks L start (insert j I) = A ∩ linkedMarkAtNext L start j := by
      ext η
      simp [A,linkedJointMarks,linkedFreshMark,Finset.forall_mem_insert,and_assoc,and_left_comm,and_comm]
    rw [he,linked_predictable_mark L start hp hA (fun _ h => h.2),Finset.card_insert_of_notMem hj,pow_succ]
    exact mul_le_mul' ((measure_mono Set.inter_subset_left).trans ih) le_rfl

noncomputable def linkedDiscoveryTimes (η : MarkedEnvironment d) (M : ℕ) : Finset ℕ :=
  (Finset.range M).filter fun j => η ∈ linkedFreshMark L start j

theorem linkedKnownMarks_card_eq_discoveries (η : MarkedEnvironment d) (M : ℕ) :
    (linkedKnownMarks L start η M).card = (linkedDiscoveryTimes L start η M).card := by
  induction M with
  | zero => simp [linkedKnownMarks,linkedDiscoveryTimes]
  | succ n ih =>
    have he : linkedKnownMarks L start η (n+1) =
        linkedKnownMarks L start η n ∪
          (((linkedState L start η n).filter (fun a => (η a.1.val).1)).map fun a => a.1.val).toFinset := by
      unfold linkedKnownMarks
      rw [Finset.range_add_one,Finset.biUnion_insert,Finset.union_comm]
      congr 2
    have hd : linkedDiscoveryTimes L start η (n+1) =
        if η ∈ linkedFreshMark L start n then insert n (linkedDiscoveryTimes L start η n)
        else linkedDiscoveryTimes L start η n := by
      unfold linkedDiscoveryTimes
      rw [Finset.range_add_one,Finset.filter_insert]
    have hn : n ∉ linkedDiscoveryTimes L start η n := fun h =>
      (Finset.mem_range.mp (Finset.mem_filter.mp h).1).false
    rw [he,hd]
    cases hs : linkedState L start η n with
    | none =>
      have hnot : η ∉ linkedFreshMark L start n := fun h => by
        obtain ⟨x,hx,_⟩ := h.2
        rw [hs] at hx
        cases hx
      simpa [hnot,hs] using ih
    | some a =>
      by_cases hm : (η a.1.val).1 = true
      · have hiff : η ∈ linkedFreshMark L start n ↔ a.1.val ∉ linkedKnownMarks L start η n := by
          constructor
          · rintro ⟨⟨b,hb,hf⟩,_⟩ hknown
            have he := Option.some.inj (hb.symm.trans hs)
            subst a
            obtain ⟨k,hk,y,hy,hz,_⟩ := (mem_linkedKnownMarks_iff L start η n _).mp hknown
            exact hf k hk y hy hz
          · intro hnot
            refine ⟨⟨a,hs,?_⟩,a,hs,hm⟩
            intro k hk y hy he
            apply hnot
            exact (mem_linkedKnownMarks_iff L start η n _).mpr ⟨k,hk,y,hy,he,he.symm ▸ hm⟩
        rw [if_congr hiff rfl rfl]
        simp only [hs,hm,Option.filter_some,if_true,Option.map_some,Option.toFinset_some,
          Finset.union_singleton]
        by_cases hz : a.1.val ∈ linkedKnownMarks L start η n
        · simpa [hz,Finset.insert_eq_of_mem hz] using ih
        · rw [if_pos hz,Finset.card_insert_of_notMem hn,Finset.card_insert_of_notMem hz,ih]
      · have hnot : η ∉ linkedFreshMark L start n := by
          rintro ⟨_,b,hb,hf⟩
          have he := Option.some.inj (hb.symm.trans hs)
          exact hm (he ▸ hf)
        simpa [hs,Bool.eq_false_of_not_eq_true hm,hnot,Option.filter] using ih

/-- Exponential mark tail at the exact factor-two threshold for linked
first discoveries, obtained from the predictable finite joint masses. -/
theorem linkedDiscovery_tail (M cap : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    let μ := Coefficient.markedEnvironmentLaw d p
    μ {η | cap ≤ (linkedKnownMarks L start η M).card} ≤
      (1+ENNReal.ofReal p)^M / 2^cap := by
  intro μ
  let U := (Finset.range M).powerset
  let event := {η | cap ≤ (linkedKnownMarks L start η M).card}
  have hj (I : Finset ℕ) : MeasurableSet (linkedJointMarks L start I) := by
    rw [show linkedJointMarks L start I = ⋂ i ∈ I, linkedFreshMark L start i by
      ext η
      simp [linkedJointMarks]]
    exact MeasurableSet.biInter I.countable_toSet (fun i _ => (linkedFreshMark_history L start i).measurableSet)
  have hpoint (η : MarkedEnvironment d) :
      (∑ I ∈ U, (linkedJointMarks L start I).indicator (fun _ => (1:ℝ≥0∞)) η) =
        2^(linkedDiscoveryTimes L start η M).card := by
    have hf : U.filter (fun I => η ∈ linkedJointMarks L start I) =
        (linkedDiscoveryTimes L start η M).powerset := by
      ext I
      simp only [U,Finset.mem_powerset,Finset.mem_filter]
      exact ⟨fun ⟨hI,h⟩ j hj' => Finset.mem_filter.mpr ⟨hI hj',h j hj'⟩,
        fun h => ⟨fun j hj' => (Finset.mem_filter.mp (h hj')).1,
          fun j hj' => (Finset.mem_filter.mp (h hj')).2⟩⟩
    simp_rw [Set.indicator_apply]
    rw [← Finset.sum_filter,hf,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_powerset,Nat.cast_pow]
    norm_num
  have hev : MeasurableSet event := by
    have he : event = ⋃ I : ↥((Finset.range M).powersetCard cap), linkedJointMarks L start I.val := by
      ext η
      change cap ≤ (linkedKnownMarks L start η M).card ↔ _
      rw [linkedKnownMarks_card_eq_discoveries L start η M]
      constructor
      · intro h
        obtain ⟨I,hI,hcard⟩ := Finset.exists_subset_card_eq h
        exact Set.mem_iUnion.mpr ⟨⟨I,Finset.mem_powersetCard.mpr
          ⟨hI.trans (Finset.filter_subset _ _),hcard⟩⟩,
          fun j hj' => (Finset.mem_filter.mp (hI hj')).2⟩
      · intro h
        obtain ⟨⟨I,hI⟩,hi⟩ := Set.mem_iUnion.mp h
        obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hI
        rw [← hcard]
        exact Finset.card_le_card (fun j hj' => Finset.mem_filter.mpr ⟨hsub hj',hi j hj'⟩)
    rw [he]
    exact MeasurableSet.iUnion fun i => hj i.val
  have hmoment : (2:ℝ≥0∞)^cap * μ event ≤ (1+ENNReal.ofReal p)^M := by
    calc
      _ = ∫⁻ η, event.indicator (fun _ => (2:ℝ≥0∞)^cap) η ∂μ := by
        rw [lintegral_indicator hev,lintegral_const,Measure.restrict_apply MeasurableSet.univ,
          Set.univ_inter]
      _ ≤ ∫⁻ η, ∑ I ∈ U, (linkedJointMarks L start I).indicator (fun _ => (1:ℝ≥0∞)) η ∂μ := by
        apply lintegral_mono
        intro η
        change event.indicator _ η ≤ ∑ I ∈ U, (linkedJointMarks L start I).indicator _ η
        rw [hpoint,Set.indicator_apply]
        split
        next h =>
          have h' : cap ≤ (linkedDiscoveryTimes L start η M).card := by
            rw [← linkedKnownMarks_card_eq_discoveries L start η M]
            exact h
          exact pow_le_pow_right₀ (by norm_num) h'
        next _ => exact zero_le
      _ = ∑ I ∈ U, μ (linkedJointMarks L start I) := by
        rw [lintegral_finsetSum U (fun i _ => measurable_const.indicator (hj i))]
        apply Finset.sum_congr rfl
        intro I _
        rw [lintegral_indicator (hj I),lintegral_const,Measure.restrict_apply MeasurableSet.univ,
          Set.univ_inter,one_mul]
      _ ≤ ∑ I ∈ U, (ENNReal.ofReal p)^I.card := Finset.sum_le_sum fun I _ => linkedJointMarks_le L start hp I
      _ = _ := by
        simpa only [U,Finset.prod_const,Finset.card_range,one_pow,mul_one,mul_comm,add_comm] using (Finset.prod_add (s := Finset.range M)
          (f := fun _ => ENNReal.ofReal p) (g := fun _ => (1:ℝ≥0∞))).symm
  exact (ENNReal.le_div_iff_mul_le (Or.inr (by positivity)) (Or.inr (by finiteness))).mpr (by simpa [mul_comm] using hmoment)

end LorentzMirror.Escape.RootLate
