import LorentzMirror.Affine.FaceWeightedComparison

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention
open _root_.LorentzMirror.Affine.CutVolume

noncomputable section

variable {d B : ℕ} [NeZero B] {sites : Finset (Site d)}

variable (corners : MarkedSample sites × CutSample sites → Finset (Site d))
variable (inside : ∀ w c, c ∈ corners w → Moments.CutVolume.cellSites c B ⊆ (sampleVolume sites w.2).sites)

/-- Uniform fourth moments for deterministic orientation selections
give the same bound under the independent ambient path-coin tape.
Every fixed tape is an allowed orientation selection. -/
theorem physicalFaceScore_fourth_of_orientations
    (p rate : I) (axis normal : Fin d) (k : ℕ) (x : sites)
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ) (J : ℝ) :
    let V (w : MarkedSample sites × CutSample sites) := sampleVolume sites w.2
    let ω (w : MarkedSample sites × CutSample sites) := profileEnvironment sites w.1
    let C (w : MarkedSample sites × CutSample sites) := markedBulkCore corners inside w
    (∀ (O : ∀ w, (V w).Orientation (ω w) (C w)),
      let f w :=
        let G := (V w).directed (ω w) (C w) (O w)
        let a e := (p : ℝ)*(V w).displacement (ω w) (C w) (O w) axis e
        bondScore (V w) (ω w) (C w) (O w) (G.fluxWeight a (trial G a k)) (x,(normal,true))
      (∫ w, |f w|^4 ∂markedFiniteLaw sites p rate) ≤ J) →
    (∫ z, |physicalFaceScore corners inside embed axis normal (p : ℝ) k x z|^4
      ∂facePhysicalCoinsLaw sites p rate) ≤ J := by
  intro V ω C h
  let μ := markedFiniteLaw sites p rate
  let τ := Measure.infinitePi fun _ : ℕ => fairCoin
  let f (z : FacePhysicalCoins sites) := |physicalFaceScore corners inside embed axis normal (p : ℝ) k x z|^4
  have hf : Integrable f (μ.prod τ) :=
    (physicalFaceScore_payoff corners inside embed axis normal p rate k x x (fun z => |z.1|^4)).2
  calc
    _ = ∫ u, ∫ w, f (w,u) ∂μ ∂τ := integral_prod_symm f hf
    _ ≤ J := by
      have : IsProbabilityMeasure τ := by unfold τ; infer_instance
      have hJ : (∫ _ : ℕ → Bool, J ∂τ) = J := by simp
      rw [← hJ]
      apply integral_mono hf.integral_prod_right (integrable_const J)
      intro u
      let O w := (V w).orientationFromSigns (ω w) (C w)
        ((V w).signsOfCoins (ω w) (fun q => u (embed w.2 q.val.val.val)))
      exact h O

end
end LorentzMirror.Affine.Raw
