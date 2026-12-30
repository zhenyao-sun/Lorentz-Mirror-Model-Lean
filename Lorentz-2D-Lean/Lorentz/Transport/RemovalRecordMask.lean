module

public import Lorentz.Transport.RemovalChart
public import Lorentz.Transport.RemovalRecordJump

@[expose] public section

namespace Lorentz.Transport

open Exposure MeasureTheory Network.PhysicalEnergy
open scoped Classical ENNReal

variable {ι : Type*} [Fintype ι]

/-- The nominees seen at the later time in the record's visible field.
The short-step invariance theorem identifies this with the actual
later active set under every permitted hidden completion. -/
noncomputable def removalRecordFuture (R : FreshExposureRecord ι) (t : ℝ)
    (v : ι ⊕ ι → ℝ) : Finset Vertex :=
  ((R.test.atTime t).observe v).activeNominees

private theorem removalRecord_active_predecessor (R : FreshExposureRecord ι)
    {t : ℝ} (ht : R.test.time ≤ t) (v : ι ⊕ ι → ℝ) (i : ι)
    (h : (R.test.atTime t).active (fun j ↦ v (.inl j)) (fun j ↦ v (.inr j)) i) :
    R.test.active (fun j ↦ v (.inl j)) (fun j ↦ v (.inr j)) i := by
  obtain ⟨he,x,hx,hn,hr⟩ := h
  refine ⟨eligible_of_eligible_later _ _ _ _ _ ht he,x,hx,hn,fun h ↦ hr ?_⟩
  apply h.mono Set.Subset.rfl
  intro trace htrace e he f hf u hu w hw
  exact (htrace e he f hf u hu w hw).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (R.threshold_mono ht)
      (Real.exp_pos _).le) R.alpha_nonneg)

/-- Each old active center identifies exactly one physical site in
the hidden set of the record. -/
noncomputable def removalRecordSite (R : FreshExposureRecord ι)
    (hhidden : R.nominal.hidden = R.observation.activeNominees) (i : R.observation.active) : R.nominal.hidden :=
  let h := ((R.observation.active_iff i.val).mp i.property).2
  ⟨h.choose,hhidden.symm ▸ (FreshExposureRecord.mem_activeNominees _ _).mpr
    ⟨i.val,i.property,h.choose_spec.2.1⟩⟩

theorem removalRecordSite_nomination (R : FreshExposureRecord ι)
    (hhidden : R.nominal.hidden = R.observation.activeNominees) (i : R.observation.active) :
    R.test.nomination i.val = some (removalRecordSite R hhidden i).val :=
  ((R.observation.active_iff i.val).mp i.property).2.choose_spec.2.1

private theorem removalRecord_nominee_injective (R : FreshExposureRecord ι)
    {i j : ι} {x : Vertex} (hi : R.test.nomination i = some x)
    (hj : R.test.nomination j = some x) : i = j := by
  by_contra hn
  rw [R.test_nomination] at hi hj
  exact Finset.disjoint_left.mp (R.nominal.pairwise_disjoint hn)
    ((R.nominal.tile i).choices_subset _ (R.choice i x hi))
    ((R.nominal.tile j).choices_subset _ (R.choice j x hj))

/-- The later physical active mask is exactly the set of original
nominees whose centers do not undergo the actual removal test. -/
theorem mem_removalRecordFuture_iff (R : FreshExposureRecord ι)
    (hhidden : R.nominal.hidden = R.observation.activeNominees) (v : ι ⊕ ι → ℝ)
    (hv : v ∈ R.test.maskEvent R.observation.alive R.observation.active) {h : ℝ}
    (hh : 0 ≤ h) (x : Vertex) :
    x ∈ removalRecordFuture R (R.test.time+h) v ↔
      ∃ i : R.observation.active, (removalRecordSite R hhidden i).val = x ∧
        v ∉ R.observation.branchRemoved h i := by
  unfold removalRecordFuture
  rw [FreshExposureRecord.mem_activeNominees]
  constructor
  · rintro ⟨i,hi,hx⟩
    have hiLater := (((R.test.atTime (R.test.time+h)).observe v).active_iff i).mp hi
    have hp := removalRecord_active_predecessor R (by linarith only [hh]) v i hiLater
    let j : R.observation.active := ⟨i,(hv.2 i).mp hp⟩
    exact ⟨j,Option.some.inj ((removalRecordSite_nomination R hhidden j).symm.trans hx),
      fun hn ↦ hn hiLater⟩
  · rintro ⟨i,hi,hn⟩
    refine ⟨i.val,(((R.test.atTime (R.test.time+h)).observe v).active_iff i.val).mpr ?_,
      (removalRecordSite_nomination R hhidden i).trans (congrArg some hi)⟩
    exact not_not.mp hn

theorem removalRecordFuture_eq_of_noRemovals (R : FreshExposureRecord ι)
    (hhidden : R.nominal.hidden = R.observation.activeNominees) (v : ι ⊕ ι → ℝ)
    (hv : v ∈ R.test.maskEvent R.observation.alive R.observation.active) {h : ℝ}
    (hh : 0 ≤ h) (hn : ∀ i, v ∉ R.observation.branchRemoved h i) :
    removalRecordFuture R (R.test.time+h) v = R.nominal.hidden := by
  ext x
  have hnom : x ∈ R.nominal.hidden ↔ ∃ i ∈ R.observation.active, R.test.nomination i = some x := by
    rw [hhidden,FreshExposureRecord.mem_activeNominees]
  rw [mem_removalRecordFuture_iff R hhidden v hv hh,hnom]
  constructor
  · rintro ⟨i,hi,_⟩
    exact ⟨i.val,i.property,(removalRecordSite_nomination R hhidden i).trans (congrArg some hi)⟩
  · rintro ⟨i,hi,hix⟩
    let j : R.observation.active := ⟨i,hi⟩
    exact ⟨j,Option.some.inj ((removalRecordSite_nomination R hhidden j).symm.trans hix),hn j⟩

/-- A single removed center erases precisely its own physical site
from the active mask. Distinct tiles prevent duplicate nominations. -/
theorem removalRecordFuture_eq_erase (R : FreshExposureRecord ι)
    (hhidden : R.nominal.hidden = R.observation.activeNominees) (v : ι ⊕ ι → ℝ)
    (hv : v ∈ R.test.maskEvent R.observation.alive R.observation.active) {h : ℝ}
    (hh : 0 ≤ h) (i : R.observation.active) (hi : v ∈ R.observation.branchRemoved h i)
    (honly : v ∉ R.observation.branchDoubleRemoval h) :
    removalRecordFuture R (R.test.time+h) v =
      R.nominal.hidden.erase (removalRecordSite R hhidden i).val := by
  ext x
  rw [mem_removalRecordFuture_iff R hhidden v hv hh,Finset.mem_erase]
  constructor
  · rintro ⟨j,hj,hno⟩
    refine ⟨?_,hj ▸ (removalRecordSite R hhidden j).property⟩
    intro he
    have hj' : R.test.nomination j.val = some (removalRecordSite R hhidden i).val :=
      (removalRecordSite_nomination R hhidden j).trans (congrArg some (hj.trans he))
    have hIdent := Subtype.ext (removalRecord_nominee_injective R hj' (removalRecordSite_nomination R hhidden i))
    exact hno (hIdent.symm ▸ hi)
  · rintro ⟨hne,hx⟩
    obtain ⟨j,hj,hjx⟩ := (FreshExposureRecord.mem_activeNominees _ _).mp (hhidden ▸ hx)
    let jj : R.observation.active := ⟨j,hj⟩
    have hby : (removalRecordSite R hhidden jj).val = x :=
      Option.some.inj ((removalRecordSite_nomination R hhidden jj).symm.trans hjx)
    have hij : i ≠ jj := fun he ↦ hne (hby.symm.trans (congrArg (fun z ↦ (removalRecordSite R hhidden z).val) he.symm))
    exact ⟨jj,hby,fun hR ↦ honly (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨⟨jj,hij⟩,hi,hR⟩⟩)⟩

end Lorentz.Transport
