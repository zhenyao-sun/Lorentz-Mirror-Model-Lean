import LorentzMirror.Homogenization.ZeroCutOrbitSigns
import LorentzMirror.Homogenization.SpatialStationarity

open Filter MeasureTheory
open scoped Classical ENNReal

namespace LorentzMirror.Homogenization

variable {d : ℕ}

/-- Translation on the original directed physical states. -/
def shiftStateEquiv (x : Site d) : State d ≃ State d where
  toFun := shiftState x
  invFun := shiftState (-x)
  left_inv a := by simp [shiftState,← add_assoc]
  right_inv a := by simp [shiftState,← add_assoc]

theorem previous_shiftState (ω : Environment d) (x : Site d) (a : State d) :
    shiftState x (previous (translate x ω) a) = previous ω (shiftState x a) := by
  apply (stepEquiv ω).injective
  change step ω _ = step ω _
  rw [← step_shiftState,step_previous,step_previous]

theorem stateAtInt_shiftState (ω : Environment d) (x : Site d) (a : State d) (n : ℤ) :
    shiftState x (stateAtInt (translate x ω) a n) = stateAtInt ω (shiftState x a) n := by
  cases n with
  | ofNat n => exact stateAt_shiftState ω x a n
  | negSucc n =>
    have hs : Function.Semiconj (shiftState x) (previous (translate x ω)) (previous ω) :=
      previous_shiftState ω x
    exact hs.iterate_right (n+1) a

/-- Each complete uncut orbit is transported as a set of original
physical bonds under spatial translation. -/
theorem trajectoryBonds_shiftState (ω : Environment d) (x : Site d) (a : State d) :
    shiftBond x '' trajectoryBonds (translate x ω) a = trajectoryBonds ω (shiftState x a) := by
  ext e
  constructor
  · rintro ⟨_,⟨n,rfl⟩,rfl⟩
    exact ⟨n,(congrArg physicalBond (stateAtInt_shiftState ω x a n)).symm.trans
      (physicalBond_shiftState x _)⟩
  · rintro ⟨n,rfl⟩
    refine ⟨physicalBond (stateAtInt (translate x ω) a n),⟨n,rfl⟩,?_⟩
    exact (physicalBond_shiftState x _).symm.trans (congrArg physicalBond (stateAtInt_shiftState ω x a n))

/-- Rank names and the original fair bits can be transported
together while preserving the exact direction of the sampled path. -/
theorem zeroPathForward_translate_rank (rank : State d → ℕ) (hr : Function.Injective rank)
    (bits : State d → Bool) (ω : Environment d) (x : Site d) (a : State d) :
    zeroPathForward (rank ∘ shiftState x) (bits ∘ shiftState x) (translate x ω) a =
      zeroPathForward rank bits ω (shiftState x a) := by
  let k := zeroPathKey (rank ∘ shiftState x) (translate x ω) a
  let k' := zeroPathKey rank ω (shiftState x a)
  have hk : shiftState x k = k' := by
    apply hr
    apply le_antisymm
    · let t := (shiftStateEquiv x).symm k'
      have ht : shiftState x t = k' := (shiftStateEquiv x).apply_symm_apply _
      have ht' : physicalBond t ∈ trajectoryBonds (translate x ω) a := by
        have hp := zeroPathKey_mem rank ω (shiftState x a)
        change physicalBond k' ∈ _ at hp
        rw [← ht,physicalBond_shiftState,← trajectoryBonds_shiftState] at hp
        obtain ⟨_,h,hEq⟩ := hp
        exact (shiftBond x).injective hEq ▸ h
      have h := zeroPathKey_min (rank ∘ shiftState x) (translate x ω) a t ht'
      change rank (shiftState x k) ≤ rank (shiftState x t) at h
      exact ht ▸ h
    · apply zeroPathKey_min
      rw [physicalBond_shiftState,← trajectoryBonds_shiftState]
      exact ⟨physicalBond k,zeroPathKey_mem _ _ _,rfl⟩
  have hor : (∃ n, stateAtInt (translate x ω) a n = k) ↔
      ∃ n, stateAtInt ω (shiftState x a) n = k' := by
    apply exists_congr
    intro n
    rw [← stateAtInt_shiftState,← hk,(shiftState_injective x).eq_iff]
  change (if ∃ n, stateAtInt (translate x ω) a n = k then bits (shiftState x k)
    else !bits (shiftState x k)) =
    if ∃ n, stateAtInt ω (shiftState x a) n = k' then bits k' else !bits k'
  rw [hor,hk]

private theorem sign_read_from_trajectory (rank : State d → ℕ)
    (hr : Function.Injective rank) (ω : Environment d) (a t : State d)
    (h : trajectoryBonds ω t = trajectoryBonds ω a) (bits : State d → Bool) :
    zeroPathForward rank bits ω a =
      if ∃ n, stateAtInt ω t n = a then zeroPathForward rank bits ω t
      else !zeroPathForward rank bits ω t := by
  by_cases ha : ∃ n, stateAtInt ω t n = a
  · obtain ⟨n,hn⟩ := ha
    rw [ite_eq_left ⟨n,hn⟩,← hn]
    exact zeroPathForward_shift rank hr bits ω t n
  · have hb := (trajectoryBonds_eq_iff_mem ω t a).mp h
    obtain ⟨n,hn⟩ := hb
    change physicalBond (stateAtInt ω t n) = physicalBond a at hn
    rcases physicalBond_eq_iff.mp hn with he | he
    · exact (ha ⟨n,he.symm⟩).elim
    · rw [ite_eq_right ha]
      have ho := zeroPathForward_shift rank hr bits ω t n
      rw [he,zeroPathForward_reverse rank hr bits ω _,ho]

/-- The entire conditional finite joint law of the observed uncut
directions is independent of the enumeration used to pick keys.
Repeated slots of a single trajectory preserve their relations. -/
theorem zeroPathForward_rank_joint_map {A : Type*} [Fintype A]
    (rank other : State d → ℕ)
    (hr : Function.Injective rank) (ho : Function.Injective other)
    (ω : Environment d) (a : A → State d) :
    (commonSignLaw d).map (fun bits j => zeroPathForward rank bits ω (a j)) =
      (commonSignLaw d).map (fun bits j => zeroPathForward other bits ω (a j)) := by
  let S := Finset.univ.image fun j : A => zeroPathKey rank ω (a j)
  let rep (j : A) : S := ⟨zeroPathKey rank ω (a j),Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
  have hrep (j : A) : trajectoryBonds ω (rep j).val = trajectoryBonds ω (a j) :=
    ((trajectoryBonds_eq_iff_mem ω (a j) (rep j).val).mpr (zeroPathKey_mem _ _ _)).symm
  have hkeys (q : S) : zeroPathKey rank ω q.val = q.val := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp q.property
    exact ((zeroPathKey_eq_iff rank hr ω _ _).mpr (hj ▸ hrep j)).trans hj
  have htr : Function.Injective (fun q : S => trajectoryBonds ω q.val) := by
    intro q t h
    apply Subtype.ext
    rw [← hkeys q,← hkeys t]
    exact (zeroPathKey_eq_iff rank hr ω _ _).mpr h
  let read (bits : S → Bool) (j : A) :=
    if ∃ n, stateAtInt ω (rep j).val n = a j then bits (rep j) else !bits (rep j)
  have hmeas : Measurable read := measurable_of_countable _
  have hm (r : State d → ℕ) (hinj : Function.Injective r) :
      Measurable (fun bits (q : S) => zeroPathForward r bits ω q.val) :=
    measurable_pi_iff.mpr fun q =>
      (measurable_zeroPathForward r hinj q.val).comp (measurable_const.prodMk measurable_id)
  have heq (r : State d → ℕ) (hinj : Function.Injective r) :
      (fun bits j => zeroPathForward r bits ω (a j)) =
      read ∘ (fun bits (q : S) => zeroPathForward r bits ω q.val) := by
    funext bits j
    exact sign_read_from_trajectory r hinj ω (a j) (rep j).val (hrep j) bits
  rw [heq rank hr,heq other ho,← Measure.map_map hmeas (hm rank hr),
    ← Measure.map_map hmeas (hm other ho)]
  rw [zeroPathForward_map rank hr ω _ htr,zeroPathForward_map other ho ω _ htr]


/-- Conditional distribution of the full physical sign readout,
independent of the reference rank on every measurable event. -/
theorem zeroPathForward_rank_map (rank other : State d → ℕ)
    (hr : Function.Injective rank) (ho : Function.Injective other) (ω : Environment d) :
    (commonSignLaw d).map (fun bits a => zeroPathForward rank bits ω a) =
      (commonSignLaw d).map (fun bits a => zeroPathForward other bits ω a) := by
  let μ := commonSignLaw d
  let _ : IsProbabilityMeasure μ := by unfold μ commonSignLaw; infer_instance
  let F (r : State d → ℕ) (bits : State d → Bool) : State d → Bool :=
    fun a => zeroPathForward r bits ω a
  have hm (r : State d → ℕ) (h : Function.Injective r) : Measurable (F r) :=
    measurable_pi_iff.mpr fun a =>
      (measurable_zeroPathForward r h a).comp (measurable_const.prodMk measurable_id)
  change μ.map (F rank) = μ.map (F other)
  refine Measure.ext_of_generateFrom_of_iUnion (measurableCylinders (fun _ : State d => Bool))
     (fun _ => Set.univ) generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
     (by ext; simp) ?_ ?_ ?_
  · intro _
    exact (mem_measurableCylinders _).mpr ⟨∅,Set.univ,MeasurableSet.univ,(cylinder_univ _).symm⟩
  · intro _
    rw [Measure.map_apply (hm rank hr) MeasurableSet.univ,Set.preimage_univ,measure_univ]
    norm_num
  · intro C hC
    obtain ⟨s,U,hU,rfl⟩ := (mem_measurableCylinders _).mp hC
    have hs : Measurable (fun f : State d → Bool => fun a : s => f a.val) :=
      measurable_pi_iff.mpr fun a => measurable_pi_apply a.val
    have eqm := zeroPathForward_rank_joint_map rank other hr ho ω (fun a : s => a.val)
    calc
      _ = ((μ.map (F rank)).map (fun f : State d → Bool => fun a : s => f a.val)) U :=
        (Measure.map_apply hs hU).symm
      _ = ((μ.map (F other)).map (fun f : State d → Bool => fun a : s => f a.val)) U := by
        rw [Measure.map_map hs (hm rank hr),Measure.map_map hs (hm other ho)]
        exact congrArg (fun m => m U) eqm
      _ = _ := Measure.map_apply hs hU

end LorentzMirror.Homogenization
