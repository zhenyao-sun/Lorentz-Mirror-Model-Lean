import LorentzMirror.Affine.FaceFullBoxMoment

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention

noncomputable section

variable {d B : ℕ} [NeZero B] {sites : Finset (Site d)}
variable (corners : MarkedSample sites × CutSample sites → Finset (Site d))
variable (inside : ∀ w c, c ∈ corners w → CutVolume.cellSites c B ⊆ (sampleVolume sites w.2).sites)

theorem physicalCenteredBond_fourth_le {R : Type*}
    (root : R → sites) (embed : ∀ cuts : CutSample sites, (sampleVolume sites cuts).Dart ↪ ℕ)
    (axis normal : Fin d) (p rate : I) (k : ℕ) (x : R) (J : ℝ)
    (hJ : (∫ z, |physicalFaceScore corners inside embed axis normal (p : ℝ) k (root x) z|^4
      ∂facePhysicalCoinsLaw sites p rate) ≤ J) :
    (∫ z, (physicalCenteredBond corners inside root embed axis normal p k x z)^4
      ∂facePhysicalCoinsLaw sites p rate) ≤ 8*(J+(idealFaceMean p axis normal k)^4) := by
  let ν := facePhysicalCoinsLaw sites p rate
  let S := physicalFaceScore corners inside embed axis normal (p : ℝ) k (root x)
  let X := physicalCenteredBond corners inside root embed axis normal p k x
  let c := idealFaceMean p axis normal k
  have hS : Integrable (fun z => |S z|^4) ν :=
    (physicalFaceScore_payoff corners inside embed axis normal p rate k (root x) (root x)
      (fun z => |z.1|^4)).2
  have hX : Integrable (fun z => (X z)^4) ν :=
    (physicalFaceScore_payoff corners inside embed axis normal p rate k (root x) (root x)
      (fun z => (z.1-c)^4)).2
  calc
    _ ≤ ∫ z, 8*(|S z|^4+c^4) ∂ν := by
      apply integral_mono hX ((hS.add (integrable_const (c^4))).const_mul 8)
      intro z
      change (S z-c)^4 ≤ 8*(|S z|^4+c^4)
      have h₁ : (S z-c)^2 ≤ 2*((S z)^2+c^2) := by nlinarith only [sq_nonneg (S z+c)]
      have h₂ := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
      have h₃ : ((S z)^2+c^2)^2 ≤ 2*((S z)^4+c^4) :=
        by nlinarith only [sq_nonneg ((S z)^2-c^2)]
      simp only [show (4 : ℕ) = 2*2 by decide,pow_mul,sq_abs]
      nlinarith only [h₂,h₃]
    _ = 8*((∫ z, |S z|^4 ∂ν)+c^4) := by
      rw [integral_const_mul,integral_add hS (integrable_const _),integral_const,probReal_univ,one_smul]
    _ ≤ _ := by linarith only [hJ]

end
end LorentzMirror.Affine.Raw
