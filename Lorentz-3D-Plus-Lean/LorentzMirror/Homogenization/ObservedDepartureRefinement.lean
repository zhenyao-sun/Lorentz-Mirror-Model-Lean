import LorentzMirror.Homogenization.ObservedDepartureDensity

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- One increasing family of actual finite observations generates the
departure readout. The labels are membership bits for the same countable
cylinder generators on every refinement. -/
theorem exists_refiningDeparturePartitions_including
    (J : Set (Set (RootedZeroSignedSample b d))) (hJ : J.Countable)
    (hJC : J ⊆ observedSignCylinders (b := b) (d := d)) :
    ∃ (E : ℕ → Set (RootedZeroSignedSample b d)) (S : ℕ → Finset (State d))
      (D : ∀ n, DeparturePartition b d (S n) (Fin n → Bool)) (hS : Monotone S),
      MeasurableSpace.generateFrom (Set.range E) =
        (inferInstance : MeasurableSpace (RootedZeroSignedSample b d)) ∧
      J ⊆ Set.range E ∧
      (∀ n L M K slope (z : RootedZeroSignedSample b d) (j : Fin n),
        (D n).zero (B := B) L M K slope z j = decide (zeroDepartureView (B := B) L M K slope z ∈ E j)) ∧
      (∀ a : State d, ∃ j : ℕ, E j = {z : RootedZeroSignedSample b d | z.2 a = true}) ∧
      (∀ n L M K slope (z : RootedSignedSample b d) (j : Fin n),
        (D n).positive (B := B) L M K slope z j =
          decide ((forgetRootedCuts z, fun a => positiveObservedOutgoing (B := B) L M K slope a z) ∈ E j)) ∧
      (∀ n m (h : n ≤ m) L M K slope,
        (∀ z : RootedSignedSample b d, ∀ j : Fin n,
          (D n).positive (B := B) L M K slope z j =
            (D m).positive (B := B) L M K slope z (Fin.castLE h j)) ∧
        (∀ z : RootedZeroSignedSample b d, ∀ j : Fin n,
          (D n).zero (B := B) L M K slope z j =
            (D m).zero (B := B) L M K slope z (Fin.castLE h j))) := by
  obtain ⟨G,hGc,hG,hsub⟩ := exists_countableDepartureCylinderGenerators (b := b) (d := d)
  have hEmpty : ∅ ∈ observedSignCylinders (b := b) (d := d) :=
    ⟨∅,∅,MeasurableSet.empty,preimage_empty.symm⟩
  let C (a : State d) := {z : RootedZeroSignedSample b d | z.2 a = true}
  have hC (a : State d) : C a ∈ observedSignCylinders (b := b) (d := d) := by
    let S := ({a} : Finset (State d))
    let i : S := ⟨a, Finset.mem_singleton_self a⟩
    refine ⟨S,{v : RootedZeroCutSample b d × (S → Bool) | v.2 i = true},
      measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd) measurable_const, rfl⟩
  let H := insert ∅ ((G ∪ Set.range C) ∪ J)
  have hH : H.Countable := ((hGc.union (Set.countable_range C)).union hJ).insert ∅
  let E := enumerateCountable hH ∅
  have hErange : Set.range E = H := range_enumerateCountable_of_mem _ (mem_insert _ _)
  have hGsub : G ⊆ Set.range E := by
    rw [hErange]
    exact (subset_union_left : G ⊆ G ∪ Set.range C).trans (subset_union_left.trans (subset_insert _ _))
  have hE (j : ℕ) : E j ∈ observedSignCylinders (b := b) (d := d) := by
    have hj : E j ∈ H := hErange ▸ ⟨j,rfl⟩
    rcases Set.mem_insert_iff.mp hj with hj | hj
    · exact hj ▸ hEmpty
    · rcases hj with (hj | ⟨a,ha⟩) | hj
      · exact hsub hj
      · exact ha ▸ hC a
      · exact hJC hj
  choose T U hU hTU using hE
  let S (n : ℕ) := (Finset.range n).biUnion T
  have hS : Monotone S := by
    intro n m h a ha
    obtain ⟨j,hj,hja⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_biUnion.mpr ⟨j,Finset.range_mono h hj,hja⟩
  have hT (n : ℕ) (j : Fin n) : T j ⊆ S n :=
    Finset.subset_biUnion_of_mem T (Finset.mem_range.mpr j.isLt)
  let D (n : ℕ) : DeparturePartition b d (S n) (Fin n → Bool) :=
    { probe := Subtype.val
      read := fun z s j => decide ((z, fun a : T j => s ⟨a.val,hT n j a.property⟩) ∈ U j)
      measurable_read := by
        apply measurable_pi_iff.mpr
        intro j
        have hread : Measurable (fun x : RootedZeroCutSample b d × ((S n) → Bool) =>
            (x.1,fun a : T j => x.2 ⟨a.val,hT n j a.property⟩)) :=
          measurable_fst.prodMk (measurable_pi_iff.mpr fun a =>
            (measurable_pi_apply _).comp measurable_snd)
        have hm : Measurable (fun x : RootedZeroCutSample b d × ((S n) → Bool) =>
            if (x.1,fun a : T j => x.2 ⟨a.val,hT n j a.property⟩) ∈ U j then true else false) :=
          measurable_const.ite (hread (hU j)) measurable_const
        convert hm using 1
        funext x
        by_cases hx : (x.1,fun a : T j => x.2 ⟨a.val,hT n j a.property⟩) ∈ U j <;>
          simp [Function.uncurry_def,hx] }
  refine ⟨E,S,D,hS,?_,?_,?_,?_,?_,?_⟩
  · apply le_antisymm
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨j,rfl⟩
      rw [hTU j]
      exact (measurable_fst.prodMk (measurable_pi_iff.mpr fun i : T j =>
        (measurable_pi_apply i.val).comp measurable_snd)) (hU j)
    · rw [← hG]
      exact MeasurableSpace.generateFrom_mono hGsub
  · rw [hErange]
    exact subset_union_right.trans (subset_insert _ _)
  · intro n L M K slope z j
    apply Bool.eq_iff_iff.mpr
    rw [hTU j]
    simp only [D,DeparturePartition.zero,zeroDepartureView,decide_eq_true_eq,Set.mem_preimage]
    rfl
  · intro a
    change C a ∈ Set.range E
    rw [hErange]
    exact Set.mem_insert_of_mem _ (Or.inl (Or.inr ⟨a,rfl⟩))
  · intro n L M K slope z j
    apply Bool.eq_iff_iff.mpr
    rw [hTU j]
    simp only [D,DeparturePartition.positive,decide_eq_true_eq,Set.mem_preimage]
    rfl
  · intro n m h L M K slope
    exact ⟨fun z j => rfl,fun z j => rfl⟩

/-- The default exhaustively refining departure observations. -/
theorem exists_refiningDeparturePartitions :
    ∃ (E : ℕ → Set (RootedZeroSignedSample b d)) (S : ℕ → Finset (State d))
      (D : ∀ n, DeparturePartition b d (S n) (Fin n → Bool)) (hS : Monotone S),
      MeasurableSpace.generateFrom (Set.range E) =
        (inferInstance : MeasurableSpace (RootedZeroSignedSample b d)) ∧
      (∀ n L M K slope (z : RootedZeroSignedSample b d) (j : Fin n),
        (D n).zero (B := B) L M K slope z j = decide (zeroDepartureView (B := B) L M K slope z ∈ E j)) ∧
      (∀ a : State d, ∃ j : ℕ, E j = {z : RootedZeroSignedSample b d | z.2 a = true}) ∧
      (∀ n L M K slope (z : RootedSignedSample b d) (j : Fin n),
        (D n).positive (B := B) L M K slope z j =
          decide ((forgetRootedCuts z, fun a => positiveObservedOutgoing (B := B) L M K slope a z) ∈ E j)) ∧
      (∀ n m (h : n ≤ m) L M K slope,
        (∀ z : RootedSignedSample b d, ∀ j : Fin n,
          (D n).positive (B := B) L M K slope z j =
            (D m).positive (B := B) L M K slope z (Fin.castLE h j)) ∧
        (∀ z : RootedZeroSignedSample b d, ∀ j : Fin n,
          (D n).zero (B := B) L M K slope z j =
            (D m).zero (B := B) L M K slope z (Fin.castLE h j))) := by
  obtain ⟨E,S,D,hS,hgen,_,hzero,hflag,hpositive,hrefine⟩ :=
    exists_refiningDeparturePartitions_including (B := B) (b := b) (d := d) ∅ countable_empty
      (empty_subset _)
  exact ⟨E,S,D,hS,hgen,hzero,hflag,hpositive,hrefine⟩

end LorentzMirror.Homogenization
