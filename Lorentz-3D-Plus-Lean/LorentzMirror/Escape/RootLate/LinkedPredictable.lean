import LorentzMirror.Escape.RootLate.LinkedRecord

open MeasureTheory
open scoped ENNReal Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ} {region : Finset (Site d)}
  (L : ExteriorLinks ↥region d) (start : ↥region × Port d)

def linkedAnswer (η : MarkedEnvironment d) (n : ℕ) : MarkedSite d :=
  (linkedState L start η n).elim (false,Matching.straight d) (fun a => η a.1.val)

def linkedHistory (η ξ : MarkedEnvironment d) (N : ℕ) : Prop :=
  ∀ k < N, linkedAnswer L start η k = linkedAnswer L start ξ k

def linkedHistoryEvent (N : ℕ) (A : Set (MarkedEnvironment d)) : Prop :=
  ∀ ⦃η ξ⦄, linkedHistory L start η ξ N → (η ∈ A ↔ ξ ∈ A)

theorem linkedRecord_state_eq {η : MarkedEnvironment d} {answer : ℕ → MarkedSite d} {N : ℕ}
    (h : η ∈ linkedRecord L start answer N) (k : ℕ) (hk : k ≤ N) :
    linkedState L start η k = linkedReplay L start answer k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [linkedReplay,linkedState,← ih (by omega)]
    cases he : linkedState L start η k with
    | none => rfl
    | some a =>
      have hh := h k (by omega) a he
      simp [hh]

private def extendAnswers {N : ℕ} (a : Fin N → MarkedSite d) : ℕ → MarkedSite d :=
  fun k => if h : k < N then a ⟨k,h⟩ else (false,Matching.straight d)

private def historyVector (η : MarkedEnvironment d) (N : ℕ) : Fin N → MarkedSite d :=
  fun i => linkedAnswer L start η i.val

private theorem belongs_to_vector (η : MarkedEnvironment d) (N : ℕ) :
    η ∈ linkedRecord L start (extendAnswers (historyVector L start η N)) N := by
  intro n hn a ha
  simp [extendAnswers,hn,historyVector,linkedAnswer,ha]

private theorem compatible_records_history {η ξ : MarkedEnvironment d} {N : ℕ}
    {answer : ℕ → MarkedSite d}
    (hη : η ∈ linkedRecord L start answer N) (hξ : ξ ∈ linkedRecord L start answer N) :
    linkedHistory L start η ξ N := by
  intro k hk
  have he := (linkedRecord_state_eq L start hη k hk.le).trans
    (linkedRecord_state_eq L start hξ k hk.le).symm
  unfold linkedAnswer
  rw [← he]
  cases hw : linkedState L start η k with
  | none => rfl
  | some a =>
    exact (hη k hk a hw).trans (hξ k hk a (he.symm.trans hw)).symm

private abbrev usedVectors (N : ℕ) (A : Set (MarkedEnvironment d)) :=
  {a : Fin N → MarkedSite d // ∃ η ∈ A, historyVector L start η N = a}

private theorem usedVector_linkedRecord {N : ℕ} {A : Set (MarkedEnvironment d)}
    (a : usedVectors L start N A) {η : MarkedEnvironment d} :
    η ∈ linkedRecord L start (extendAnswers a.val) N ↔ historyVector L start η N = a.val := by
  obtain ⟨ξ,_,hξ⟩ := a.property
  have hξ' := belongs_to_vector L start ξ N
  rw [hξ] at hξ'
  constructor
  · intro hη
    rw [← hξ]
    funext k
    exact compatible_records_history L start hη hξ' k.val k.isLt
  · intro h
    rw [← h]
    exact belongs_to_vector L start η N

theorem measurableSet_linkedRecord (N : ℕ) (a : ℕ → MarkedSite d) :
    MeasurableSet (linkedRecord L start a N) := by
  rw [linkedRecord_eq_cylinder]
  exact MeasurableSet.pi (linkedSites L start a N).countable_toSet
    (fun z _ => measurable_linkedConstraints L start a N z)

private theorem history_eq_linkedRecords {N : ℕ} {A : Set (MarkedEnvironment d)}
    (hA : linkedHistoryEvent L start N A) :
    A = ⋃ a : usedVectors L start N A, linkedRecord L start (extendAnswers a.val) N := by
  ext η
  constructor
  · intro hη
    exact Set.mem_iUnion.mpr ⟨⟨historyVector L start η N,η,hη,rfl⟩,belongs_to_vector L start η N⟩
  · intro hη
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hη
    obtain ⟨ξ,hξ,he⟩ := a.property
    have hx := belongs_to_vector L start ξ N
    rw [he] at hx
    exact (hA (compatible_records_history L start hx ha)).mp hξ

variable {L start} in
theorem linkedHistoryEvent.measurableSet {N : ℕ} {A : Set (MarkedEnvironment d)}
    (hA : linkedHistoryEvent L start N A) : MeasurableSet A := by
  rw [history_eq_linkedRecords L start hA]
  exact MeasurableSet.iUnion fun a => measurableSet_linkedRecord L start N (extendAnswers a.val)

variable {L start} in
theorem linkedHistoryEvent.mono_time {i j : ℕ} (hij : i ≤ j)
    {A : Set (MarkedEnvironment d)} (hA : linkedHistoryEvent L start i A) :
    linkedHistoryEvent L start j A :=
  fun {_ _} h => hA (fun k hk => h k (hk.trans_le hij))

variable {L start} in
theorem linkedHistoryEvent.inter {j : ℕ} {A B : Set (MarkedEnvironment d)}
    (hA : linkedHistoryEvent L start j A) (hB : linkedHistoryEvent L start j B) :
    linkedHistoryEvent L start j (A ∩ B) :=
  fun {_ _} h => and_congr (hA h) (hB h)

def linkedMarkAtNext (N : ℕ) : Set (MarkedEnvironment d) :=
  {η | ∃ x, linkedState L start η N = some x ∧ (η x.1.val).1 = true}

theorem linkedMarkAtNext_history (N : ℕ) :
    linkedHistoryEvent L start (N+1) (linkedMarkAtNext L start N) := by
  intro η ξ h
  have hc (ζ : MarkedEnvironment d) :
      ζ ∈ linkedMarkAtNext L start N ↔ (linkedAnswer L start ζ N).1 = true := by
    unfold linkedMarkAtNext linkedAnswer
    cases he : linkedState L start ζ N with
    | none => simp [he]
    | some a =>
      change (∃ x, linkedState L start ζ N = some x ∧ (ζ x.1.val).1 = true) ↔ (ζ a.1.val).1 = true
      rw [he]
      constructor
      · rintro ⟨x,hx,hm⟩
        exact (Option.some.inj hx).symm ▸ hm
      · intro hm
        exact ⟨a,rfl,hm⟩
  rw [hc,hc,h N (Nat.lt_succ_self _)]

def linkedFreshLive (η : MarkedEnvironment d) (N : ℕ) : Prop :=
  ∃ x, linkedState L start η N = some x ∧
    ∀ k < N, ∀ y, linkedState L start η k = some y → y.1.val ≠ x.1.val

/-- The actual live interior mark factors from a predictable event of
the linked history, even when the event selects histories adaptively. -/
theorem linked_predictable_mark {N : ℕ} {A : Set (MarkedEnvironment d)}
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (hA : linkedHistoryEvent L start N A)
    (hf : ∀ η ∈ A, linkedFreshLive L start η N) :
    markedEnvironmentLaw d p (A ∩ linkedMarkAtNext L start N) =
      markedEnvironmentLaw d p A * ENNReal.ofReal p := by
  classical
  let I := usedVectors L start N A
  let C := fun a : I => linkedRecord L start (extendAnswers a.val) N
  have hx (a : I) : ∃ x,
      linkedReplay L start (extendAnswers a.val) N = some x ∧
      x.1.val ∉ linkedSites L start (extendAnswers a.val) N := by
    obtain ⟨η,hη,he⟩ := a.property
    have hr := (usedVector_linkedRecord L start a).mpr he
    obtain ⟨x,hx,hfresh⟩ := hf η hη
    refine ⟨x,(linkedRecord_state_eq L start hr N le_rfl).symm.trans hx,?_⟩
    intro hm
    obtain ⟨k,hk,hq⟩ := Finset.mem_biUnion.mp hm
    have hkN := Finset.mem_range.mp hk
    rw [← linkedRecord_state_eq L start hr k hkN.le] at hq
    cases he : linkedState L start η k with
    | none => simp [he] at hq
    | some y => exact hfresh k hkN y he (by simpa [he,eq_comm] using hq)
  let x := fun a : I => Classical.choose (hx a)
  let M := fun a : I => {η : MarkedEnvironment d | (η (x a).1.val).1 = true}
  have he : A ∩ linkedMarkAtNext L start N = ⋃ a : I, C a ∩ M a := by
    rw [history_eq_linkedRecords L start hA,Set.iUnion_inter]
    apply Set.iUnion_congr
    intro a
    ext η
    refine and_congr_right ?_
    intro hη
    have hh := (linkedRecord_state_eq L start hη N le_rfl).trans (Classical.choose_spec (hx a)).1
    change (∃ y, linkedState L start η N = some y ∧ (η y.1.val).1 = true) ↔
      (η (x a).1.val).1 = true
    change linkedState L start η N = some (x a) at hh
    constructor
    · rintro ⟨y,hy,hm⟩
      have he := Option.some.inj (hy.symm.trans hh)
      exact he ▸ hm
    · intro hm
      exact ⟨x a,hh,hm⟩
  have hd : Pairwise (fun a b : I => Disjoint (C a) (C b)) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro η ha hb
    exact hab (Subtype.ext (((usedVector_linkedRecord L start a).mp ha).symm.trans
      ((usedVector_linkedRecord L start b).mp hb)))
  have hc (a : I) : MeasurableSet (C a) := measurableSet_linkedRecord L start N _
  have hm (a : I) : MeasurableSet (M a) :=
    (measurable_fst.comp (measurable_pi_apply _)) (measurableSet_singleton true)
  rw [he,measure_iUnion (fun a b hab => (hd hab).mono Set.inter_subset_left Set.inter_subset_left)
    (fun a => (hc a).inter (hm a)),history_eq_linkedRecords L start hA,measure_iUnion hd hc,
    ← ENNReal.tsum_mul_right]
  exact tsum_congr fun a => linkedRecord_fresh_mark L start (extendAnswers a.val) N hp _
    (Classical.choose_spec (hx a)).2

end LorentzMirror.Escape.RootLate
