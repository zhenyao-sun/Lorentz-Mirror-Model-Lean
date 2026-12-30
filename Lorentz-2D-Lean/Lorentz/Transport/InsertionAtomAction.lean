module

public import Lorentz.Transport.InsertionAtomDecomposition
public import Lorentz.NominatedSwitchLaw

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry MeasureTheory Surgery
open scoped Classical ENNReal

/-- The clock and nomination edits actually used by a two-output contact. -/
inductive InsertionAtomAction (ι : Type*) where
  | unchanged
  | shift (center : ι)
  | clear (center : ι)
  deriving DecidableEq, Fintype

namespace InsertionAtomAction

variable {ι : Type*} [Fintype ι] {tile : ι → NominationTile} {sites : Finset Vertex}

noncomputable def clocks (act : InsertionAtomAction ι) : (ι ⊕ ι → ℝ) → (ι ⊕ ι → ℝ) :=
  match act with
  | .shift i => insertionClockShift i
  | .clear _ | .unchanged => id

noncomputable def output (act : InsertionAtomAction ι) (input : InsertionLawAtom tile sites)
    (w : sites) (p : Pairing) : InsertionLawAtom tile sites where
  field := Function.update input.field w p
  retained := input.retained
  nominee := match act with
    | .clear i => Function.update input.nominee i none
    | .shift _ | .unchanged => input.nominee
  support := by
    intro i hi
    cases act with
    | clear k =>
      by_cases h : i = k
      · subst k
        apply Function.update_self
      · change Function.update input.nominee k none i = none
        rw [Function.update_of_ne h]
        exact input.support i hi
    | shift _ | unchanged => exact input.support i hi

@[simp] theorem output_field (act : InsertionAtomAction ι) (input : InsertionLawAtom tile sites)
    (w : sites) (p : Pairing) (exterior : Config) :
    fill sites exterior (act.output input w p).field = switch (fill sites exterior input.field) w.val p :=
  ArmCollisionSums.fill_update_eq_switch exterior input.field w p

@[simp] theorem output_retained (act : InsertionAtomAction ι) (input : InsertionLawAtom tile sites)
    (w : sites) (p : Pairing) : (act.output input w p).retained = input.retained := rfl

theorem measurable_clocks (act : InsertionAtomAction ι) : Measurable act.clocks := by
  cases act with
  | shift i => exact measurable_insertionClockShift i
  | clear _ | unchanged => exact measurable_id

@[simp] theorem retainedClocks (act : InsertionAtomAction ι) (S : ℝ) (t : ι ⊕ ι → ℝ) :
    insertionRetainedCenters S (act.clocks t) = insertionRetainedCenters S t := by
  cases act with
  | shift i => exact insertionRetainedCenters_shift S i t
  | clear _ | unchanged => rfl

theorem clockFiber_output_iff (act : InsertionAtomAction ι) (input : InsertionLawAtom tile sites)
    (w : sites) (p : Pairing) (S : ℝ) (t : ι ⊕ ι → ℝ) :
    act.clocks t ∈ (act.output input w p).clockFiber S ↔ t ∈ input.clockFiber S := by
  simp [InsertionLawAtom.clockFiber]

@[simp] theorem shift_output_nomination (input : InsertionLawAtom tile sites) (w : sites)
    (p : Pairing) (i : ι) : ((.shift i : InsertionAtomAction ι).output input w p).nomination = input.nomination := rfl

@[simp] theorem unchanged_output_nomination (input : InsertionLawAtom tile sites) (w : sites)
    (p : Pairing) : ((.unchanged : InsertionAtomAction ι).output input w p).nomination = input.nomination := rfl

@[simp] theorem clear_output_nomination (input : InsertionLawAtom tile sites) (w : sites)
    (p : Pairing) (i : ι) : ((.clear i : InsertionAtomAction ι).output input w p).nomination =
      Function.update input.nomination i none := by
  funext k
  by_cases h : k = i
  · subst k
    simp [InsertionLawAtom.nomination,output]
  · simp [InsertionLawAtom.nomination,output,Function.update_of_ne h]

/-- For one fixed discrete insertion lane, changing variables to its
actual output clock measure preserves the entire weighted score. -/
theorem output_lintegral (act : InsertionAtomAction ι) (input : InsertionLawAtom tile sites)
    (w : sites) (p : Pairing) (S : ℝ) (μ : Measure (ι ⊕ ι → ℝ)) (source : Set (ι ⊕ ι → ℝ))
    (hsource : source ⊆ input.clockFiber S) (score : (ι ⊕ ι → ℝ) → ℝ≥0∞) (hscore : Measurable score) :
    (∫⁻ t in (act.output input w p).clockFiber S, score t ∂(μ.restrict source).map act.clocks) =
      ∫⁻ t in source, score (act.clocks t) ∂μ := by
  have ha : ∀ᵐ t ∂μ.restrict source, act.clocks t ∈ (act.output input w p).clockFiber S := by
    apply (ae_mono (Measure.restrict_mono_set μ hsource))
    exact (ae_restrict_mem (input.measurableSet_clockFiber S)).mono fun t ht ↦
      (act.clockFiber_output_iff input w p S t).mpr ht
  have hb : ∀ᵐ t ∂(μ.restrict source).map act.clocks, t ∈ (act.output input w p).clockFiber S :=
    (ae_map_iff act.measurable_clocks.aemeasurable ((act.output input w p).measurableSet_clockFiber S)).mpr ha
  rw [Measure.restrict_eq_self_of_ae_mem hb,lintegral_map hscore act.measurable_clocks]

/-- The restoration record retains only the nominee removed by the
clear action. The other two actions preserve every nomination. -/
def oldNomination (act : InsertionAtomAction ι) (input : InsertionLawAtom tile sites) : Option Vertex :=
  match act with
  | .clear i => input.nomination i
  | .shift _ | .unchanged => none

/-- With an output atom and a fixed action, the recovered old
physical field and the removed nominee determine the entire source
atom. This prevents duplicate source weights at a marked output. -/
theorem sourceAtom_eq_of_output (act : InsertionAtomAction ι)
    (a b : InsertionLawAtom tile sites) (w : sites) (p : Pairing)
    (hout : act.output a w p = act.output b w p)
    (hold : a.field w = b.field w)
    (hnom : act.oldNomination a = act.oldNomination b) : a = b := by
  classical
  have hret : a.retained = b.retained := by
    simpa only [output_retained] using congrArg (fun a : InsertionLawAtom tile sites ↦ a.retained) hout
  have hField : a.field = b.field := by
    funext z
    by_cases hz : z = w
    · simpa only [hz] using hold
    · have h := congrArg (fun s : InsertionLawAtom tile sites ↦ s.field z) hout
      change Function.update a.field w p z = Function.update b.field w p z at h
      simpa only [Function.update_of_ne hz] using h
  have hNomOut := congrArg InsertionLawAtom.nomination hout
  have hNom : a.nomination = b.nomination := by
    cases act with
    | unchanged => exact hNomOut
    | shift _ => exact hNomOut
    | clear i =>
      rw [clear_output_nomination,clear_output_nomination] at hNomOut
      change a.nomination i = b.nomination i at hnom
      funext j
      by_cases hj : j = i
      · simpa only [hj] using hnom
      · simpa only [Function.update_of_ne hj] using congrFun hNomOut j
  cases a with
  | mk aField aNom aRetained aSupport =>
    cases b with
    | mk bField bNom bRetained bSupport =>
      simp only at hret hField
      subst bField
      subst bRetained
      congr 1
      funext i
      have h := congrFun hNom i
      change (aNom i).map Subtype.val = (bNom i).map Subtype.val at h
      exact (Option.map_injective Subtype.val_injective) h

end InsertionAtomAction

end Lorentz.Transport
