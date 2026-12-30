import LorentzMirror.Homogenization.ObservedDepartureRefinement
import LorentzMirror.Homogenization.ObservedSpatialWindows

open Filter MeasureTheory Set
open scoped Classical ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- Whole-cell pullback preserves the finite departure cylinder class.
The translated sign coordinates carry their original physical names. -/
theorem observedSignCylinders_preimage_shift (q : Site d)
    {E : Set (RootedZeroSignedSample b d)} (hE : E ∈ observedSignCylinders) :
    shiftZeroObserved (B := B) q ⁻¹' E ∈ observedSignCylinders := by
  obtain ⟨S,U,hU,rfl⟩ := hE
  let e : State d ↪ State d := ⟨shiftState (cellOffset B q),shiftState_injective _⟩
  let T := S.map e
  let f (z : RootedZeroCutSample b d × (T → Bool)) :=
    (translateZeroGeometry (B := B) q z.1,fun s : S =>
      z.2 ⟨e s.val,Finset.mem_map.mpr ⟨s.val,s.property,rfl⟩⟩)
  have hf : Measurable f :=
    (((translateZeroGeometry_preserves (B := B) (b := b) 0 q).measurable).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun s => (measurable_pi_apply _).comp measurable_snd)
  exact ⟨T,f ⁻¹' U,hf hU,rfl⟩

/-- The countable departure tests can be made simultaneously stable
under all whole-cell translations. -/
theorem exists_shiftClosed_observedSignCylinders
    (A : Set (Set (RootedZeroSignedSample b d))) (hA : A.Countable)
    (hmem : A ⊆ observedSignCylinders) :
    ∃ E : Set (Set (RootedZeroSignedSample b d)), E.Countable ∧
      A ⊆ E ∧ E ⊆ observedSignCylinders ∧
      ∀ q C, C ∈ E → shiftZeroObserved (B := B) q ⁻¹' C ∈ E := by
  let E := ⋃ q : Site d, (fun C => shiftZeroObserved (B := B) q ⁻¹' C) '' A
  refine ⟨E,Set.countable_iUnion fun q => hA.image _,?_,?_,?_⟩
  · intro C hC
    exact Set.mem_iUnion.mpr ⟨0,C,hC,by ext z; simp⟩
  · intro C hC
    obtain ⟨q,D,hD,rfl⟩ := Set.mem_iUnion.mp hC
    exact observedSignCylinders_preimage_shift q (hmem hD)
  · intro q C hC
    obtain ⟨r,D,hD,rfl⟩ := Set.mem_iUnion.mp hC
    refine Set.mem_iUnion.mpr ⟨q+r,D,hD,?_⟩
    ext z
    change shiftZeroObserved (B := B) (q+r) z ∈ D ↔
      shiftZeroObserved (B := B) r (shiftZeroObserved (B := B) q z) ∈ D
    rw [shiftZeroObserved_add]

/-- The positive sampled departure view transforms by the same
whole-cell pullback as the uncut view, almost surely on the exact
signed positive observed law. -/
theorem ae_positiveDepartureView_shift
    (L M K h p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) :
    ∀ᵐ z ∂positiveObservedLaw b d p rate rank, ∀ q : Site d,
      (forgetRootedCuts (shiftPositiveObserved (B := B) q z), fun a =>
        positiveObservedOutgoing (B := B) L M K h a (shiftPositiveObserved (B := B) q z)) =
      shiftZeroObserved (B := B) q (forgetRootedCuts z,fun a =>
        positiveObservedOutgoing (B := B) L M K h a z) := by
  filter_upwards [ae_positiveObservedOutgoing_translate (B := B) L M K h p rate hpos rank hr hb] with z hz
  exact fun q => Prod.ext rfl (funext (hz q))

theorem ae_zeroDepartureView_shift (L M K h p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) :
    ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ q : Site d,
      zeroDepartureView (B := B) L M K h (shiftZeroObserved (B := B) q z) =
        shiftZeroObserved (B := B) q (zeroDepartureView (B := B) L M K h z) := by
  filter_upwards [ae_zeroObservedOutgoing_translate (B := B) L M K h p rank hr hb] with z hz
  exact fun q => Prod.ext rfl (funext (hz q))

end LorentzMirror.Homogenization
