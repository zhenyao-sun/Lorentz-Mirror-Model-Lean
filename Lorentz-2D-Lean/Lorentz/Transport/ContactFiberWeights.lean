module

public import Lorentz.Transport.ContactLaneFibers

@[expose] public section

namespace Lorentz.Transport.ContactSourceLane

open Exposure Geometry MeasureTheory ScaleParameterBudget
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}
variable {input : EnergyInput q hq n j} {code : Dart ↪ ℕ} {v : ℕ} {hanchor : input.anchor = 0}

local notation "I" => Center q hq n j
local notation "Lane" => ContactSourceLane input code v hanchor
local notation "cut" => square input.anchor (energyRadius n j)

/-- A measured clock source may be restricted to the nonnegative
mark support before applying the physical inverse certificates. -/
def nonnegativeMarks : Set (I ⊕ I → ℝ) := {t | ∀ i, 0 ≤ t (.inr i)}

theorem measurableSet_nonnegativeMarks : MeasurableSet (nonnegativeMarks (q := q) (hq := hq) (n := n) (j := j)) := by
  have he : nonnegativeMarks (q := q) (hq := hq) (n := n) (j := j) =
      ⋂ i : I, {t : I ⊕ I → ℝ | 0 ≤ t (.inr i)} := by ext t; simp [nonnegativeMarks]
  rw [he]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const
    (measurable_pi_apply (Sum.inr i : I ⊕ I))

theorem restrict_inter_nonnegativeMarks (W : ℝ≥0∞) (E : Set (I ⊕ I → ℝ)) (hE : MeasurableSet E) :
    (W • clockLaw I).restrict (E ∩ nonnegativeMarks) = (W • clockLaw I).restrict E := by
  have h : ∀ᵐ t ∂clockLaw I, t ∈ (nonnegativeMarks : Set (I ⊕ I → ℝ)) :=
    clockLaw_ae_nonnegative.mono (fun _ ht i ↦ ht (.inr i))
  rw [Measure.restrict_smul,Measure.restrict_smul,
    ← Measure.restrict_restrict hE,Measure.restrict_eq_self_of_ae_mem h]

/-- A cleared branch restores just its removed nominee. A translated
or unchanged branch retains the completed nomination vector. -/
def TransportKey.sourceNomination (key : TransportKey input) : I → Option Vertex :=
  match key.edit with
  | .clear i => Function.update key.output.nomination i key.restoredNomination
  | .shift _ | .unchanged => key.output.nomination

theorem transportKey_sourceNomination (x : Lane) (hv : 530 ≤ v) (hin : cut ⊆ input.sites) :
    (x.transportKey hv hin).sourceNomination = x.1.source.nomination := by
  let a := x.1.source
  change (match x.2.2.2.1 with
    | .clear i => Function.update (x.outputAtom hv hin).nomination i (x.2.2.2.1.oldNomination a)
    | .shift _ | .unchanged => (x.outputAtom hv hin).nomination) = a.nomination
  unfold outputAtom
  cases he : x.2.2.2.1 with
  | unchanged => rfl
  | shift i => rfl
  | clear i =>
    simp only [InsertionAtomAction.clear_output_nomination, InsertionAtomAction.oldNomination]
    funext k
    by_cases he : k = i
    · subst k
      simp only [Function.update_self]
    · unfold Function.update
      simp only [dif_neg he]
      rfl

/-- Weight of a branch of the inverse, expressed solely in recovered
output data. This preserves the original conditional nomination mass. -/
noncomputable def TransportKey.sourceWeight (key : TransportKey input) : ℝ≥0∞ :=
  insertionAtomWeight input.exterior input.tile q input.mass key.output.retained
    (fun w : input.sites ↦ key.oldField w.val) key.sourceNomination

theorem transportKey_sourceWeight (x : Lane) (hv : 530 ≤ v) (hin : cut ⊆ input.sites) :
    (x.transportKey hv hin).sourceWeight =
      insertionAtomWeight input.exterior input.tile q input.mass x.1.source.retained x.1.source.field x.1.source.nomination := by
  unfold TransportKey.sourceWeight
  rw [transportKey_sourceNomination]
  have hF : (fun w : input.sites ↦ (x.transportKey hv hin).oldField w.val) = x.1.source.field := by
    funext w
    change fill input.sites input.exterior x.1.source.field w.val = x.1.source.field w
    simp [fill,w.property]
  rw [hF]
  rfl

/-- The measurable branch for one output key. Only clocks in its
physical source event are included, with nonnegative marks. -/
noncomputable def sourceForKey (F : Finset Lane) (hv : 530 ≤ v) (hin : cut ⊆ input.sites)
    (s : ℝ) (count : ℕ) (small : Bool) (key : TransportKey input) : Set (I ⊕ I → ℝ) :=
  unionSourceEvent (F.filter fun x ↦ x.transportKey hv hin = key) hv s count small ∩ nonnegativeMarks

theorem mem_sourceForKey_iff (F : Finset Lane) (hv : 530 ≤ v) (hin : cut ⊆ input.sites)
    (s : ℝ) (count : ℕ) (small : Bool) (key : TransportKey input) (t : I ⊕ I → ℝ) :
    t ∈ sourceForKey F hv hin s count small key ↔
      (∀ i, 0 ≤ t (.inr i)) ∧ ∃ x ∈ F, x.transportKey hv hin = key ∧ t ∈ x.sourceEvent hv s count small := by
  constructor
  · rintro ⟨ht,hN⟩
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp ht
    obtain ⟨hF,hKey⟩ := Finset.mem_filter.mp x.property
    exact ⟨hN,x.val,hF,hKey,hx⟩
  · rintro ⟨hN,x,hF,hKey,hx⟩
    exact ⟨Set.mem_iUnion.mpr ⟨⟨x,Finset.mem_filter.mpr ⟨hF,hKey⟩⟩,hx⟩,hN⟩

set_option maxHeartbeats 500000 in
/-- The grouped clock measure for an arbitrary key has the actual
recovered old atom weight, including when the source branch is empty. -/
theorem transportedClockLaw_sum_forKey (F : Finset Lane) (hv : 530 ≤ v) (hin : cut ⊆ input.sites)
    (s : ℝ) (hs : startTime q hq n j ≤ s) (hM : 0 < moderate q hq n j)
    (count : ℕ) (small : Bool) (key : TransportKey input) :
    (∑ x ∈ F.filter (fun x ↦ x.transportKey hv hin = key), x.transportedClockLaw hv s count small) =
      ((key.sourceWeight • clockLaw I).restrict (sourceForKey F hv hin s count small key)).map key.edit.clocks := by
  classical
  let A := F.filter (fun x ↦ x.transportKey hv hin = key)
  by_cases hA : A.Nonempty
  · obtain ⟨x,hx⟩ := hA
    have hK : x.transportKey hv hin = key := (Finset.mem_filter.mp hx).2
    have hF (y : Lane) (hy : y ∈ A) : y.transportKey hv hin = x.transportKey hv hin :=
      (Finset.mem_filter.mp hy).2.trans hK.symm
    change (∑ x ∈ A, x.transportedClockLaw hv s count small) = _
    rw [← Finset.sum_attach]
    change (∑ x : A, x.val.transportedClockLaw hv s count small) = _
    rw [transportedClockLaw_sum_fiber A hv hin s hs hM count small x hF]
    have hW := congrArg TransportKey.sourceWeight hK
    rw [transportKey_sourceWeight] at hW
    have hEdit := congrArg TransportKey.edit hK
    change x.2.2.2.1 = key.edit at hEdit
    rw [hW,hEdit]
    unfold sourceForKey
    rw [restrict_inter_nonnegativeMarks _ _ (measurableSet_unionSourceEvent A hv s hs hM count small)]
  · have he := Finset.not_nonempty_iff_eq_empty.mp hA
    change (∑ x ∈ A, x.transportedClockLaw hv s count small) = _
    have hU : sourceForKey F hv hin s count small key = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨_,x,hF,hK,_⟩ := (mem_sourceForKey_iff F hv hin s count small key t).mp ht
      have hx : x ∈ A := Finset.mem_filter.mpr ⟨hF,hK⟩
      simpa only [he,Finset.notMem_empty] using hx
    simp only [he,hU,Finset.sum_empty,Measure.restrict_empty,Measure.map_zero]

end Lorentz.Transport.ContactSourceLane
