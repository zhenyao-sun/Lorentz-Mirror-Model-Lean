import LorentzMirror.Homogenization.PhysicalFluxAffineCylinder
import LorentzMirror.Homogenization.PhysicalFluxCylinderLevels

open MeasureTheory Filter
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b d B : ℕ} [NeZero b] [NeZero B]

namespace RealDepartureCylinder

noncomputable def positiveObserved (F : RealDepartureCylinder b d) (L M K h : ℝ)
    (z : RootedSignedSample b d) : ℝ :=
  F.eval (forgetRootedCuts z,fun a => positiveObservedOutgoing (B := B) L M K h a.val z)

noncomputable def zeroObserved (F : RealDepartureCylinder b d) (L M K h : ℝ)
    (z : RootedZeroSignedSample b d) : ℝ :=
  F.eval (z.1,fun a => zeroObservedOutgoing (B := B) L M K h a.val z)

theorem measurable_positiveObserved (F : RealDepartureCylinder b d) (L M K h : ℝ) :
    Measurable (F.positiveObserved (B := B) L M K h) :=
  F.measurable_eval.comp (measurable_forgetRootedCuts.prodMk
    (measurable_pi_iff.mpr fun a => measurable_positiveObservedOutgoing (B := B) L M K h a.val))

theorem measurable_zeroObserved (F : RealDepartureCylinder b d) (L M K h : ℝ) :
    Measurable (F.zeroObserved (B := B) L M K h) :=
  F.measurable_eval.comp (measurable_fst.prodMk
    (measurable_pi_iff.mpr fun a => measurable_zeroObservedOutgoing (B := B) L M K h a.val))

theorem positiveObserved_pullback (F : RealDepartureCylinder b d) (L M K h : ℝ)
    (rank : State d → ℕ) (z : RootedSignedSample b d) :
    F.positiveObserved (B := B) L M K h (observePositiveSigns rank z) =
      F.positive (B := B) L M K h rank z := rfl

theorem zeroObserved_pullback (F : RealDepartureCylinder b d) (L M K h : ℝ)
    (rank : State d → ℕ) (z : RootedZeroSignedSample b d) :
    F.zeroObserved (B := B) L M K h (observeZeroSigns rank z) =
      F.zero (B := B) L M K h rank z := by
  have he (t : State d) : zeroObservedOutgoing (B := B) L M K h t (observeZeroSigns rank z) =
      rootedZeroOutgoing (B := B) L M K h rank t z := by
    apply Bool.eq_iff_iff.mpr
    simp only [zeroObservedOutgoing,zeroOutgoing,observeZeroSigns,rootedZeroOutgoing,
      decide_eq_true_eq,Bool.and_eq_true]
    exact ⟨@of_decide_eq_true _ (Classical.propDecidable _), @decide_eq_true _ (Classical.propDecidable _)⟩
  unfold zeroObserved zero
  simp only [he]
  rfl

end RealDepartureCylinder

/-- The exact L² cost of an observed coefficient comparison is
unchanged by pulling it back to the original signed environment.
This allows use of the verified rooted cylinder approximation in
the tested slot chart without changing the measured coefficient. -/
theorem rootedAffineCylinder_observedL2_eq
    (L M K h p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (rate : I)
    (C : RealDepartureCylinder b d)
    (F : RootedSignedSample b d → ℝ) (F₀ : RootedZeroSignedSample b d → ℝ)
    (hF : Measurable F) (hF₀ : Measurable F₀) :
    eLpNorm (F - C.positiveObserved (B := B) L M K h) 2 (positiveObservedLaw b d p rate rank) =
      eLpNorm (F ∘ observePositiveSigns rank - C.positive (B := B) L M K h rank)
        2 (rootedSignedLaw b d p rate) ∧
    eLpNorm (F₀ - C.zeroObserved (B := B) L M K h) 2 (zeroObservedLaw b d p rank) =
      eLpNorm (F₀ ∘ observeZeroSigns rank - C.zero (B := B) L M K h rank)
        2 (rootedZeroSignedLaw b d p) := by
  constructor
  · rw [← eLpNorm_comp_measurePreserving
      (hF.sub (C.measurable_positiveObserved (B := B) L M K h)).aestronglyMeasurable
      (observePositiveSigns_preserves p rate rank)]
    rfl
  · rw [← eLpNorm_comp_measurePreserving
      (hF₀.sub (C.measurable_zeroObserved (B := B) L M K h)).aestronglyMeasurable
      (observeZeroSigns_preserves p rank hr)]
    congr 1
    funext z
    simp only [Function.comp_apply,Pi.sub_apply,C.zeroObserved_pullback]

end LorentzMirror.Homogenization
