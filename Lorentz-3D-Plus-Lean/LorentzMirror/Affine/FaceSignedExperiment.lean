import LorentzMirror.Affine.FacePairIdealLaw
import LorentzMirror.Affine.ChronologicalFaceCrossing
import LorentzMirror.Affine.MarkedSignedExperiment
import LorentzMirror.Affine.MarkedFairTrialLaw

open MeasureTheory ProbabilityTheory
open scoped Classical unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention

noncomputable section

variable {d : ℕ} {sites : Finset (Site d)}

def faceSignedForest {lo₁ lo₂ : Site d} {normal : Fin d} {K : ℕ} (cutoff n : ℕ)
    (rank : StagePort (initial lo₁ lo₂ normal K) ↪ ℕ)
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (z : SignedStageSection sites (initial lo₁ lo₂ normal K) K) :
    DecoratedStageForest (initial lo₁ lo₂ normal K) K :=
  let s := initial lo₁ lo₂ normal K
  let actual := midpointStageData (sampleVolume sites z.1) cutoff n lo₁ lo₂ normal K rank (embed z.1) z.2.1
  paddedStageForest K (midpointStage_address_length_le lo₁ lo₂ normal K)
    (actual.1, fun j => actual.2 (discoveryLabel s j)) z.2.2

/-- The four padded trees on a signed face section have their exact
joint ideal law at every cut table. -/
theorem faceSignedForest_withCuts_measurePreserving (lo₁ lo₂ : Site d) (normal : Fin d) (K cutoff n : ℕ)
    (p rate : I) (hp : p ≠ 0)
    (rank : StagePort (initial lo₁ lo₂ normal K) ↪ ℕ)
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ) :
    let s := initial lo₁ lo₂ normal K
    MeasurePreserving (fun z : SignedStageSection sites s K =>
        (z.1,faceSignedForest cutoff n rank embed z))
      (signedStageSectionLaw sites s K p rate)
      ((cutLaw sites rate).prod (Measure.pi fun _ : Fin s.pending.length => idealFaceHalfLaw d p K)) := by
  intro s
  have h (c : CutSample sites) := actualMidpointForest_measurePreserving (sampleVolume sites c)
    cutoff n lo₁ lo₂ normal K K p hp rank (embed c) (midpointStage_address_length_le lo₁ lo₂ normal K)
  exact (MeasurePreserving.id (cutLaw sites rate)).skew_product
    (measurable_from_prod_countable_right (fun c => (h c).measurable))
    (ae_of_all _ (fun c => (h c).map_eq))

theorem faceSignedForest_measurePreserving (lo₁ lo₂ : Site d) (normal : Fin d) (K cutoff n : ℕ)
    (p rate : I) (hp : p ≠ 0) (rank : StagePort (initial lo₁ lo₂ normal K) ↪ ℕ)
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ) :
    let s := initial lo₁ lo₂ normal K
    MeasurePreserving (faceSignedForest cutoff n rank embed)
      (signedStageSectionLaw sites s K p rate)
      (Measure.pi fun _ : Fin s.pending.length => idealFaceHalfLaw d p K) :=
  measurePreserving_snd.comp
    (faceSignedForest_withCuts_measurePreserving lo₁ lo₂ normal K cutoff n p rate hp rank embed)

/-- The signed geometric face section projects to the original
environment and cuts with independent ambient physical path coins. -/
theorem faceSignedOriginal_measurePreserving (s : SearchState d) (K : ℕ) (p rate : I) :
    MeasurePreserving (fun z : SignedStageSection sites s K =>
      (faceExperimentPhysical (signedStageBase z),fun j : ℕ => z.2.1.2.1 (.inl j)))
      (signedStageSectionLaw sites s K p rate)
      (((markedEnvironmentLaw d (p : ℝ)).prod (cutLaw sites rate)).prod
        (Measure.infinitePi (fun _ : ℕ => fairCoin))) := by
  have h : MeasurePreserving (faceExperimentPhysical (sites := sites)) (faceExperimentLaw sites p rate)
      ((markedEnvironmentLaw d (p : ℝ)).prod (cutLaw sites rate)) :=
    ⟨faceExperimentPhysical_measurable sites,faceExperimentPhysical_map sites p rate⟩
  let : IsProbabilityMeasure (markedEnvironmentLaw d (p : ℝ)) := by
    unfold markedEnvironmentLaw
    infer_instance
  exact (h.prod (MeasurePreserving.id _)).comp (signedStageBase_withCoins_measurePreserving s K p rate)

/-- The joint centered payoff has expectation zero on the very same
signed coupling used for the two physical crossings. -/
theorem faceSigned_centered_product_zero (lo₁ lo₂ : Site d) (axis normal : Fin d) (K cutoff n k : ℕ)
    (hk : k ≤ K+1) (p rate : I) (hp : 0 < (p : ℝ))
    (rank : StagePort (initial lo₁ lo₂ normal K) ↪ ℕ)
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ) :
    let s := initial lo₁ lo₂ normal K
    let score (z : SignedStageSection sites s K) (b : Bool) :=
      let F := faceSignedForest cutoff n rank embed z
      idealFaceMidpointScore p axis normal K k hk
        (F (midpointRootSlot lo₁ lo₂ normal K b false)) (F (midpointRootSlot lo₁ lo₂ normal K b true)) -
        idealFaceMean p axis normal k
    (∫ z, score z false * score z true ∂signedStageSectionLaw sites s K p rate) = 0 := by
  intro s score
  let F (t : DecoratedStageForest s K) (b : Bool) :=
    idealFaceMidpointScore p axis normal K k hk (t (midpointRootSlot lo₁ lo₂ normal K b false))
      (t (midpointRootSlot lo₁ lo₂ normal K b true)) - idealFaceMean p axis normal k
  let G (t : DecoratedStageForest s K) := F t false * F t true
  have hp0 : p ≠ 0 := fun h => hp.ne' (congrArg Subtype.val h)
  have h := faceSignedForest_measurePreserving lo₁ lo₂ normal K cutoff n p rate hp0 rank embed
  change (∫ z, G (faceSignedForest cutoff n rank embed z) ∂signedStageSectionLaw sites s K p rate) = 0
  rw [← integral_map h.measurable.aemeasurable (measurable_of_countable G).aestronglyMeasurable, h.map_eq]
  exact midpointForest_centered_product_zero lo₁ lo₂ normal axis K K k hk p hp

end
end LorentzMirror.Affine.Raw
