import LorentzMirror.Homogenization.SignedPhysicalInputLaw
import LorentzMirror.Homogenization.ZeroObservedStationarity

open Filter MeasureTheory
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical

namespace LorentzMirror.Homogenization

variable {b d : ℕ} [NeZero b]

theorem signedCellState_stateAtInt (B : ℕ) (e : Equiv.Perm (Fin d))
    (flip : Fin d → Bool) (f : Site d → Bool × Matching d) (a : State d) (j : ℤ) :
    stateAtInt (fun x => (signedMarkedEnvironment B e flip f x).2) (signedCellState B e flip a) j =
      signedCellState B e flip (stateAtInt (fun x => (f x).2) a j) := by
  let S := signedCellState B e flip
  let old : Environment d := fun x => (f x).2
  let new : Environment d := fun x => (signedMarkedEnvironment B e flip f x).2
  have hstep : Function.Semiconj S (step old) (step new) :=
    fun a => (signedCellState_step B e flip f a).symm
  have hprev : Function.Semiconj S (previous old) (previous new) := by
    intro a
    apply (stepEquiv new).injective
    change step new (S (previous old a)) = step new (previous new (S a))
    rw [← hstep,step_previous,step_previous]
  cases j with
  | ofNat j => exact (hstep.iterate_right j a).symm
  | negSucc j => exact (hprev.iterate_right (j+1) a).symm

theorem signedCellBond_trajectoryBonds (B : ℕ) (e : Equiv.Perm (Fin d))
    (flip : Fin d → Bool) (f : Site d → Bool × Matching d) (a : State d) :
    signedCellBondEquiv B e flip '' trajectoryBonds (fun x => (f x).2) a =
      trajectoryBonds (fun x => (signedMarkedEnvironment B e flip f x).2) (signedCellState B e flip a) := by
  ext u
  constructor
  · rintro ⟨_,⟨j,rfl⟩,rfl⟩
    exact ⟨j,by dsimp only; rw [signedCellState_stateAtInt,signedCellState_bond]⟩
  · rintro ⟨j,rfl⟩
    exact ⟨_,⟨j,rfl⟩,by dsimp only; rw [signedCellState_stateAtInt,signedCellState_bond]⟩

/-- Moving a directed state, its rank key and its bit preserves the
orientation readout on the same physical orbit. -/
theorem zeroPathForward_signedCellState (B : ℕ) (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (f : Site d → Bool × Matching d) (rank : State d → ℕ) (hr : Function.Injective rank)
    (bits : State d → Bool) (a : State d) :
    zeroPathForward (rank ∘ (signedCellState B e flip).symm)
      (bits ∘ (signedCellState B e flip).symm)
      (fun x => (signedMarkedEnvironment B e flip f x).2) (signedCellState B e flip a) =
      zeroPathForward rank bits (fun x => (f x).2) a := by
  let S := signedCellState B e flip
  let E := signedCellBondEquiv B e flip
  let old : Environment d := fun x => (f x).2
  let new : Environment d := fun x => (signedMarkedEnvironment B e flip f x).2
  let k := zeroPathKey rank old a
  let k' := zeroPathKey (rank ∘ S.symm) new (S a)
  have hOrb : E '' trajectoryBonds old a = trajectoryBonds new (S a) :=
    signedCellBond_trajectoryBonds B e flip f a
  have hmem (t : State d) : physicalBond (S t) ∈ trajectoryBonds new (S a) ↔
      physicalBond t ∈ trajectoryBonds old a := by
    change physicalBond (signedCellState B e flip t) ∈ trajectoryBonds new (S a) ↔ _
    rw [signedCellState_bond,← hOrb]
    constructor
    · rintro ⟨u,hu,he⟩
      exact E.injective he ▸ hu
    · exact fun h => ⟨_,h,rfl⟩
  have hk : S.symm k' = k := by
    apply hr
    apply le_antisymm
    · have h := zeroPathKey_min (rank ∘ S.symm) new (S a) (S k)
        ((hmem k).mpr (zeroPathKey_mem rank old a))
      change rank (S.symm k') ≤ rank (S.symm (S k)) at h
      simpa only [Equiv.symm_apply_apply] using h
    · apply zeroPathKey_min
      apply (hmem (S.symm k')).mp
      rw [Equiv.apply_symm_apply]
      exact zeroPathKey_mem _ _ _
  have hk' : k' = S k := by rw [← hk,Equiv.apply_symm_apply]
  have hdir : (∃ j, stateAtInt new (S a) j = k') ↔ (∃ j, stateAtInt old a j = k) := by
    apply exists_congr
    intro j
    change stateAtInt (fun x => (signedMarkedEnvironment B e flip f x).2)
      (signedCellState B e flip a) j = k' ↔ _
    rw [signedCellState_stateAtInt,hk']
    exact S.injective.eq_iff
  change (if ∃ j, stateAtInt new (S a) j = k' then bits (S.symm k')
    else !bits (S.symm k')) =
      if ∃ j, stateAtInt old a j = k then bits k else !bits k
  rw [hk,hdir]

/-- The realized zero-cut sample is reindexed with the same sites,
ports, hierarchies and original mark flags. -/
def signedZeroObserved (B : ℕ) (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (z : RootedZeroSignedSample b d) : RootedZeroSignedSample b d :=
  ((signedGridDigits e flip z.1.1,signedMarkedEnvironment B e flip z.1.2),
    z.2 ∘ (signedCellState B e flip).symm)

theorem signedZeroObserved_preserves (B : ℕ) (e : Equiv.Perm (Fin d))
    (flip : Fin d → Bool) (p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) :
    MeasurePreserving (signedZeroObserved (b := b) B e flip)
      (zeroObservedLaw b d p rank) (zeroObservedLaw b d p rank) := by
  let S := signedCellState B e flip
  let T := signedZeroObserved (b := b) B e flip
  let other := rank ∘ S.symm
  have hother : Function.Injective other := hr.comp S.symm.injective
  let : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have hTape : MeasurePreserving (fun bits : State d → Bool => bits ∘ S.symm)
      (commonSignLaw d) (commonSignLaw d) := by
    simpa [Function.comp_def] using
      (commonSignLaw_reindex_flip_preserves S.symm (fun _ => false))
  have hGeometry := (signedGridDigits_preserves (b := b) e flip).prod
    (signedMarkedEnvironment_preserves B e flip p)
  have hT : MeasurePreserving T (rootedZeroSignedLaw b d p) (rootedZeroSignedLaw b d p) :=
    hGeometry.prod hTape
  have he : T ∘ observeZeroSigns rank = observeZeroSigns other ∘ T := by
    funext z
    refine Prod.ext (by rfl) ?_
    funext a
    obtain ⟨a,rfl⟩ := S.surjective a
    change zeroPathForward rank z.2 (fun y => (z.1.2 y).2) (S.symm (S a)) =
      zeroPathForward other (z.2 ∘ S.symm) (fun y => (signedMarkedEnvironment B e flip z.1.2 y).2) (S a)
    rw [Equiv.symm_apply_apply]
    exact (zeroPathForward_signedCellState B e flip z.1.2 rank hr z.2 a).symm
  refine ⟨hT.measurable,?_⟩
  unfold zeroObservedLaw at *
  rw [Measure.map_map hT.measurable (measurable_observeZeroSigns rank hr),he,
    ← Measure.map_map (measurable_observeZeroSigns other hother) hT.measurable,hT.map_eq]
  exact zeroObservedLaw_rank_eq p other rank hother hr

end LorentzMirror.Homogenization
