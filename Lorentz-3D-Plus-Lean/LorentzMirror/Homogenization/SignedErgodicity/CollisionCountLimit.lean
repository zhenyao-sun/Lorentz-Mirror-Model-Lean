import LorentzMirror.Homogenization.SignedErgodicity.RootedBlockCollision

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

open Moments Retention Affine.Raw

/-- The actual infinite core collision count is a finite sum of
measurable named occupancy and frozen-orbit events. -/
theorem measurable_zeroCoreCollisionCount {b d B : ℕ} [NeZero b] [NeZero B]
    (L K M : ℕ) (slope : ℝ) (S : Finset (State d)) :
    Measurable (fun z : RootedZeroCutSample b d =>
      zeroCoreCollisionCount (fun y => (z.2 y).2) (zeroSampleCore (B := B) L M K slope z) S) := by
  let f (z : RootedZeroCutSample b d) : Environment d := fun y => (z.2 y).2
  have hm : Measurable f := measurable_pi_iff.mpr fun y =>
    measurable_snd.comp ((measurable_pi_apply y).comp measurable_snd)
  let A (a b' : State d) : Set (RootedZeroCutSample b d) :=
    {z | a.1 ∈ zeroSampleCore (B := B) L M K slope z ∧
      b'.1 ∈ zeroSampleCore (B := B) L M K slope z ∧
      Nonreturning (f z) a ∧ Nonreturning (f z) b' ∧
      trajectoryBonds (f z) a = trajectoryBonds (f z) b'}
  have hA (a b' : State d) : MeasurableSet (A a b') :=
    (measurableSet_zeroSampleCore L M K slope a.1).inter
      ((measurableSet_zeroSampleCore L M K slope b'.1).inter
        ((hm (measurableSet_nonreturning a)).inter
          ((hm (measurableSet_nonreturning b')).inter (hm (measurableSet_trajectoryBonds_eq a b')))))
  have hcount (z : RootedZeroCutSample b d) :
      zeroCoreCollisionCount (f z) (zeroSampleCore (B := B) L M K slope z) S =
        ∑ pair ∈ S ×ˢ S, if z ∈ A pair.1 pair.2 then (1 : ℕ) else 0 := by
    unfold zeroCoreCollisionCount
    rw [Finset.sum_boole]
    rfl
  change Measurable (fun z => zeroCoreCollisionCount (f z)
    (zeroSampleCore (B := B) L M K slope z) S)
  simp_rw [hcount]
  exact Finset.measurable_sum _ fun pair _ => measurable_const.ite (hA pair.1 pair.2) measurable_const

theorem lintegral_le_of_eventual_dominators {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f : α → ℝ≥0∞) (g : ℕ → α → ℝ≥0∞) (C : ℝ≥0∞)
    (hg : ∀ n, Measurable (g n))
    (ha : ∀ᵐ z ∂μ, ∀ᶠ n in atTop, f z ≤ g n z)
    (hC : ∀ᶠ n in atTop, ∫⁻ z, g n z ∂μ ≤ C) :
    ∫⁻ z, f z ∂μ ≤ C := by
  have hh : ∀ᵐ z ∂μ, f z ≤ liminf (fun n => g n z) atTop :=
    ha.mono fun z hz => le_liminf_of_le (by isBoundedDefault) hz
  exact (lintegral_mono_ae hh).trans
    ((lintegral_liminf_le hg).trans ((liminf_le_limsup).trans (limsup_le_of_le (by isBoundedDefault) hC)))

end LorentzMirror.Homogenization
