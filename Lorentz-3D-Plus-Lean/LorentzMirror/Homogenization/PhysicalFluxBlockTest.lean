import LorentzMirror.Homogenization.ObservedSpatialWindows
import LorentzMirror.Homogenization.PhysicalSlopeOscillation

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention LorentzMirror.Moments.CutVolume

variable {b d B : ℕ} [NeZero b] [NeZero B]

set_option maxHeartbeats 450000 in
/-- First choose a fixed large block on the original uncut signed
law, then send the actual cut rate to zero. A bounded finite
physical observation has the same limiting block discrepancy.
The error against any desired center includes its exact zero-law
mean error. -/
theorem observedDepartureBlock_eventually_near_mean {P : Type*} [Fintype P]
    (L M K h p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (hblock : LatticeBlockMeanConclusions (zeroObservedLaw b d p rank) (shiftZeroObserved (B := B)))
    (probe : P → State d) (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (test : RootedZeroCutSample b d → (P → Bool) → ℝ)
    (htest : Measurable (Function.uncurry test)) (C : ℝ) (hC : ∀ z v, ‖test z v‖ ≤ C)
    (center : ℝ) (corner : ℕ → Site d) (η : ℝ) (hη : 0 < η) :
    let F (z : RootedSignedSample b d) := test (forgetRootedCuts z)
      (fun j => positiveObservedOutgoing (B := B) L M K h (probe j) z)
    let F₀ (z : RootedZeroSignedSample b d) := test z.1
      (fun j => zeroObservedOutgoing (B := B) L M K h (probe j) z)
    ∃ R : ℕ, ∀ᶠ n in atTop,
      (∫ z, |latticeMeasureAverage (shiftPositiveObserved (B := B))
          (cellSites (corner (R+1)) (R+1)) F z - center|
        ∂positiveObservedLaw b d p (rates n) rank) <
      |(∫ z, F₀ z ∂zeroObservedLaw b d p rank)-center| + η := by
  intro F F₀
  let μ₀ := zeroObservedLaw b d p rank
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (rootedZeroSignedLaw b d p) := by unfold rootedZeroSignedLaw; infer_instance
  let _ : IsProbabilityMeasure μ₀ := by unfold μ₀ zeroObservedLaw; infer_instance
  have hF₀ : Measurable F₀ := htest.comp (measurable_fst.prodMk
    (measurable_pi_iff.mpr fun j => measurable_zeroObservedOutgoing (B := B) L M K h (probe j)))
  have hI : Integrable F₀ μ₀ := Integrable.of_bound hF₀.aestronglyMeasurable C
    (Eventually.of_forall fun z => hC z.1 _)
  have hl := hblock.integrable corner F₀ hI
  have hm : 0 < η / 2 := by positivity
  obtain ⟨R,hR⟩ := (hl.eventually (gt_mem_nhds hm)).exists
  let S := cellSites (corner (R+1)) (R+1)
  let G := latticeMeasureAverage (shiftZeroObserved (B := B)) S F₀
  let mean := ∫ z, F₀ z ∂μ₀
  have hG : Integrable G μ₀ := by
    unfold G latticeMeasureAverage
    apply Integrable.const_mul
    exact integrable_finsetSum S fun q _ => (shiftZeroObserved_preserves (B := B) p q rank hr).integrable_comp_of_integrable hI
  have hbnd : (∫ z, |G z-center| ∂μ₀) < |mean-center| + η := by
    calc
      _ ≤ ∫ z, (|G z-mean| + |mean-center|) ∂μ₀ := by
        refine integral_mono (hG.sub (integrable_const _)).abs
          (((hG.sub (integrable_const _)).abs).add (integrable_const _)) ?_
        intro z
        linarith only [abs_sub_le (G z) mean center]
      _ = (∫ z, |G z-mean| ∂μ₀) + |mean-center| := by
        have hInt : Integrable (fun z => |G z-mean|) μ₀ := (hG.sub (integrable_const mean)).abs
        rw [integral_add hInt (integrable_const |mean-center|),integral_const,probReal_univ,one_smul]
      _ < _ := by
        change (∫ z, |G z-mean| ∂μ₀) < η/2 at hR
        linarith
  refine ⟨R,?_⟩
  exact (observedDepartureBlock_integrals (B := B) L M K h rank hr hb p hmiss probe rates hpos
    hlim test htest C hC center S).eventually (gt_mem_nhds hbnd)

end LorentzMirror.Homogenization
