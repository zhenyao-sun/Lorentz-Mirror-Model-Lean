import LorentzMirror.Homogenization.SpatialVerifiedCycle
import LorentzMirror.Homogenization.ObservedDepartureRefinement

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

local instance physicalCycleCylinderOptionSpace : MeasurableSpace (Option (PhysicalDart d)) := ⊤
local instance physicalCycleCylinderOptionSingleton : MeasurableSingletonClass (Option (PhysicalDart d)) := ⟨fun _ => trivial⟩

/-- Geometry and departure flags sufficient to recognize a finite
list of physical arrows with specified named heads. -/
def namedArrowCylinder (L M K slope : ℝ) (A : List (State d × State d)) :
    Set (RootedZeroSignedSample b d) :=
  {z | ∀ u ∈ A, z.2 u.1 = true ∧ Nonreturning (fun x => (z.1.2 x).2) u.1 ∧
    observedZeroEndpoint (B := B) L M K slope u.1 z = some (.inl u.2)}

theorem namedArrowCylinder_mem_observedSignCylinders
    (L M K slope : ℝ) (A : List (State d × State d)) :
    namedArrowCylinder (B := B) (b := b) L M K slope A ∈ observedSignCylinders := by
  induction A with
  | nil =>
    have h : univ ∈ observedSignCylinders (b := b) (d := d) :=
      ⟨∅,univ,MeasurableSet.univ,preimage_univ.symm⟩
    simpa [namedArrowCylinder] using h
  | cons u A ih =>
    let S : Finset (State d) := {u.1}
    let i : S := ⟨u.1,Finset.mem_singleton_self _⟩
    let R : Set (RootedZeroCutSample b d × (S → Bool)) :=
      {v | v.2 i = true ∧ Nonreturning (fun x => (v.1.2 x).2) u.1 ∧
        observedZeroEndpoint (B := B) L M K slope u.1 (v.1,fun _ => false) = some (.inl u.2)}
    have hm : Measurable (fun v : RootedZeroCutSample b d × (S → Bool) => fun x => (v.1.2 x).2) :=
      measurable_pi_iff.mpr fun x =>
        measurable_snd.comp ((measurable_pi_apply x).comp (measurable_snd.comp measurable_fst))
    have he := (measurable_observedZeroEndpoint (B := B) (b := b) L M K slope u.1).comp
      (measurable_fst.prodMk (measurable_const : Measurable (fun _ : RootedZeroCutSample b d ×
        (S → Bool) => (fun _ : State d => false))))
    have hR : MeasurableSet R := (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd)
      measurable_const).inter ((hm (measurableSet_nonreturning u.1)).inter
        (measurableSet_eq_fun he measurable_const))
    let E : Set (RootedZeroSignedSample b d) := (fun z => (z.1,S.restrict z.2)) ⁻¹' R
    have hE : E ∈ observedSignCylinders (b := b) (d := d) := ⟨S,R,hR,rfl⟩
    have h := isSetRing_observedSignCylinders (b := b) (d := d) |>.inter_mem hE ih
    convert h using 1
    ext z
    simp only [namedArrowCylinder,Set.mem_setOf_eq,List.mem_cons,forall_eq_or_imp,Set.mem_inter_iff,E,
      Set.mem_preimage,R]
    rfl

/-- Every specified cycle is read by one of the cylinder bits in an
observation family containing the countable family of finite arrow lists. -/
theorem PhysicalCycle.presentReadout_iff_mem_namedArrowCylinder
    (C : PhysicalCycle d) (L M K slope : ℝ) (z : RootedZeroSignedSample b d) :
    C.presentReadout (B := B) L M K slope z.1 z.2 ↔
      z ∈ namedArrowCylinder (B := B) L M K slope
        (List.ofFn fun i : Fin C.length => (C.slot i,C.head i)) := by
  simp only [PhysicalCycle.presentReadout,namedArrowCylinder,Set.mem_setOf_eq,List.mem_ofFn]
  constructor
  · rintro h _ ⟨i,rfl⟩
    exact h i i.isLt
  · intro h i hi
    exact h _ ⟨⟨i,hi⟩,rfl⟩

/-- The finite named-arrow readouts are a countable collection of
physical cylinders and may all be included in one refining system. -/
theorem namedArrowCylinder_range_countable (L M K slope : ℝ) :
    (Set.range (namedArrowCylinder (B := B) (b := b) (d := d) L M K slope)).Countable :=
  Set.countable_range _

theorem namedArrowCylinder_range_subset (L M K slope : ℝ) :
    Set.range (namedArrowCylinder (B := B) (b := b) (d := d) L M K slope) ⊆ observedSignCylinders := by
  rintro _ ⟨A,rfl⟩
  exact namedArrowCylinder_mem_observedSignCylinders (B := B) L M K slope A

/-- At every sufficiently fine depth, the named cycle bit reads its
original presence event on both physical samples. -/
theorem PhysicalCycle.exists_refiningMask
    (C : PhysicalCycle d) (L M K slope : ℝ)
    (E : ℕ → Set (RootedZeroSignedSample b d)) (S : ℕ → Finset (State d))
    (D : ∀ n, DeparturePartition b d (S n) (Fin n → Bool))
    (hinclude : Set.range (namedArrowCylinder (B := B) (b := b) (d := d) L M K slope) ⊆ Set.range E)
    (hzero : ∀ n (z : RootedZeroSignedSample b d) (j : Fin n),
      (D n).zero (B := B) L M K slope z j = decide (zeroDepartureView (B := B) L M K slope z ∈ E j))
    (hplus : ∀ n (z : RootedSignedSample b d) (j : Fin n),
      (D n).positive (B := B) L M K slope z j =
        decide ((forgetRootedCuts z, fun a => positiveObservedOutgoing (B := B) L M K slope a z) ∈ E j))
    (m : ℕ → ℕ) (hm : StrictMono m) :
    ∃ β : ∀ n, (Fin (m n) → Bool) → Bool, ∀ᶠ n in atTop,
      (∀ z, β n ((D (m n)).zero (B := B) L M K slope z) = true ↔
        C.presentReadout (B := B) L M K slope z.1
          (fun a => zeroObservedOutgoing (B := B) L M K slope a z)) ∧
      (∀ z, β n ((D (m n)).positive (B := B) L M K slope z) = true ↔
        C.presentReadout (B := B) L M K slope (forgetRootedCuts z)
          (fun a => positiveObservedOutgoing (B := B) L M K slope a z)) := by
  classical
  obtain ⟨j,hj⟩ := hinclude (Set.mem_range_self
    (List.ofFn fun i : Fin C.length => (C.slot i,C.head i)))
  refine ⟨fun n v => if h : j < m n then v ⟨j,h⟩ else false, ?_⟩
  filter_upwards [hm.tendsto_atTop.eventually (eventually_gt_atTop j)] with n hn
  constructor
  · intro z
    rw [dif_pos hn,hzero,decide_eq_true_eq,show E (⟨j,hn⟩ : Fin (m n)) = _ from hj]
    exact (C.presentReadout_iff_mem_namedArrowCylinder (B := B) L M K slope
      (zeroDepartureView (B := B) L M K slope z)).symm
  · intro z
    rw [dif_pos hn,hplus,decide_eq_true_eq,show E (⟨j,hn⟩ : Fin (m n)) = _ from hj]
    exact (C.presentReadout_iff_mem_namedArrowCylinder (B := B) L M K slope
      (forgetRootedCuts z,fun a => positiveObservedOutgoing (B := B) L M K slope a z)).symm

end LorentzMirror.Homogenization
