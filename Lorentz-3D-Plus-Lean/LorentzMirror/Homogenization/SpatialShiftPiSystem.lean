import LorentzMirror.Homogenization.SpatialShiftCylinders
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- Countable cylinder closure provides all translated rectangle tests
needed to separate fields in the realized departure sigma algebra. -/
theorem exists_shiftPiSystem_observedSignCylinders
    (A : Set (Set (RootedZeroSignedSample b d))) (hA : A.Countable)
    (hmem : A ⊆ observedSignCylinders) :
    ∃ E : Set (Set (RootedZeroSignedSample b d)), E.Countable ∧ A ⊆ E ∧
      E ⊆ observedSignCylinders ∧ IsPiSystem E ∧ Set.univ ∈ E ∧
      MeasurableSpace.generateFrom E = (inferInstance : MeasurableSpace (RootedZeroSignedSample b d)) ∧
      ∀ q C, C ∈ E → shiftZeroObserved (B := B) q ⁻¹' C ∈ E := by
  obtain ⟨G,hGc,hG,hGsub⟩ := exists_countableDepartureCylinderGenerators (b := b) (d := d)
  have hu : (Set.univ : Set (RootedZeroSignedSample b d)) ∈ observedSignCylinders :=
    ⟨∅,Set.univ,MeasurableSet.univ,Set.preimage_univ.symm⟩
  let K := insert Set.univ (A ∪ G)
  obtain ⟨E,hEc,hKsub,hE,hshift⟩ := exists_shiftClosed_observedSignCylinders (B := B)
    K ((hA.union hGc).insert _) (insert_subset_iff.mpr ⟨hu,union_subset hmem hGsub⟩)
  let T := generatePiSystem E
  let _ : Countable E := hEc.to_subtype
  let P (l : List E) : Set (RootedZeroSignedSample b d) := l.foldr (fun a S => a.1 ∩ S) Set.univ
  have hP (l k : List E) : P (l ++ k) = P l ∩ P k := by
    induction l with
    | nil => simp [P]
    | cons a l ih =>
      change a.1 ∩ P (l ++ k) = (a.1 ∩ P l) ∩ P k
      rw [ih,Set.inter_assoc]
  have hTc : T.Countable := (Set.countable_range P).mono (fun s hs => by
    change s ∈ generatePiSystem E at hs
    induction hs using generatePiSystem_induction with
    | base c hc => exact ⟨[⟨c,hc⟩],by simp [P]⟩
    | inter c u hc hu hne hc' hu' =>
      obtain ⟨l,rfl⟩ := hc'
      obtain ⟨k,rfl⟩ := hu'
      exact ⟨l ++ k,hP l k⟩)
  have hTo : T ⊆ observedSignCylinders :=
    generatePiSystem_min hE (fun _ hs _ ht _ => isSetRing_observedSignCylinders.inter_mem hs ht)
  have huE : (Set.univ : Set (RootedZeroSignedSample b d)) ∈ T :=
    subset_generatePiSystem_self _ (hKsub (Set.mem_insert _ _))
  refine ⟨T,hTc,?_,hTo,isPiSystem_generatePiSystem _,huE,?_,?_⟩
  · exact (Set.subset_union_left.trans (Set.subset_insert _ _)).trans (hKsub.trans (subset_generatePiSystem_self E))
  · apply le_antisymm
    · rw [← generateFrom_observedSignCylinders]
      exact MeasurableSpace.generateFrom_mono hTo
    · rw [← hG]
      exact MeasurableSpace.generateFrom_mono
        ((Set.subset_union_right.trans (Set.subset_insert _ _)).trans (hKsub.trans (subset_generatePiSystem_self E)))
  · intro q s hs
    change s ∈ generatePiSystem E at hs
    induction hs using generatePiSystem_induction with
    | base c hc => exact subset_generatePiSystem_self _ (hshift q c hc)
    | inter c u hc hu hne hc' hu' =>
      rw [Set.preimage_inter]
      apply isPiSystem_generatePiSystem _ _ hc' _ hu'
      obtain ⟨z,hz⟩ := hne
      refine ⟨shiftZeroObserved (B := B) (-q) z,?_⟩
      change shiftZeroObserved (B := B) q (shiftZeroObserved (B := B) (-q) z) ∈ c ∩ u
      simpa [shiftZeroObserved_add] using hz

end LorentzMirror.Homogenization

open MeasurableSpace

/-- Integrable fields on a product law are determined by rectangles
from a generating pi-system in the second coordinate. -/
theorem MeasureTheory.Integrable.ae_eq_of_rectangle_tests {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure (X × Y))
    (E : Set (Set Y)) (hE : generateFrom E = (inferInstance : MeasurableSpace Y)) (hPi : IsPiSystem E) (hu : univ ∈ E)
    (f g : X × Y → ℂ) (hf : Integrable f μ) (hg : Integrable g μ)
    (ht : ∀ A B, MeasurableSet A → B ∈ E → (∫ v in A ×ˢ B, f v ∂μ) = ∫ v in A ×ˢ B, g v ∂μ) :
    f =ᵐ[μ] g := by
  have hEm (B : Set Y) (hB : B ∈ E) : MeasurableSet B :=
    Eq.mp (congrArg (fun m => @MeasurableSet Y m B) hE) (measurableSet_generateFrom hB)
  have hSpan : IsCountablySpanning E := ⟨fun _ => univ,fun _ => hu,by ext x; simp⟩
  apply hf.ae_eq_of_withDensityᵥ_eq hg
  refine VectorMeasure.ext_of_generateFrom (image2 (· ×ˢ ·) {A : Set X | MeasurableSet A} E) ?_
    (generateFrom_eq_prod generateFrom_measurableSet hE isCountablySpanning_measurableSet hSpan).symm
    (isPiSystem_measurableSet.prod hPi) ?_
  · rintro _ ⟨A,hA,B,hB,rfl⟩
    rw [withDensityᵥ_apply hf (hA.prod (hEm _ hB)),withDensityᵥ_apply hg (hA.prod (hEm _ hB))]
    exact ht A B hA hB
  · rw [← Set.univ_prod_univ]
    rw [withDensityᵥ_apply hf (MeasurableSet.univ.prod MeasurableSet.univ),
      withDensityᵥ_apply hg (MeasurableSet.univ.prod MeasurableSet.univ)]
    exact ht univ univ MeasurableSet.univ hu
