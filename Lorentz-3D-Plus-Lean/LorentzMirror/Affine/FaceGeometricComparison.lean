import LorentzMirror.Affine.FaceWeightedComparison
import LorentzMirror.Affine.GeometricFaceSampling
import LorentzMirror.Affine.PhysicalFaceFourth

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention
open _root_.LorentzMirror.Affine.CutVolume

noncomputable section

variable {d B : ℕ} [NeZero B] {sites : Finset (Site d)}

def originalFaceRoot (origin center : Site d) (normal : Fin d)
    (hcell : Moments.CutVolume.cellSites (scaledCellCorner origin B center) B ⊆ sites)
    (L : Moments.CutVolume.FacePort normal B) : sites :=
  (geometricFaceBondEquiv (sampleVolume sites (fun _ => false)) origin center normal hcell L).val.1

theorem originalFaceRoot_bond (origin center : Site d) (normal : Fin d)
    (hcell : Moments.CutVolume.cellSites (scaledCellCorner origin B center) B ⊆ sites)
    (cuts : CutSample sites) (L : Moments.CutVolume.FacePort normal B) :
    (geometricFaceBondEquiv (sampleVolume sites cuts) origin center normal hcell L).val =
      (originalFaceRoot origin center normal hcell L,(normal,true)) := rfl

theorem originalFaceRoot_injective (origin center : Site d) (normal : Fin d)
    (hcell : Moments.CutVolume.cellSites (scaledCellCorner origin B center) B ⊆ sites) :
    Function.Injective (fun L => (originalFaceRoot origin center normal hcell L).val) := by
  intro L R h
  apply (geometricFaceBondEquiv (sampleVolume sites (fun _ => false)) origin center normal hcell).injective
  apply Subtype.ext
  rw [originalFaceRoot_bond,originalFaceRoot_bond]
  exact Prod.ext (Subtype.ext h) rfl

variable (corners : MarkedSample sites × CutSample sites → Finset (Site d))
variable (inside : ∀ w c, c ∈ corners w → Moments.CutVolume.cellSites c B ⊆ (sampleVolume sites w.2).sites)

/-- With the actual transverse labels, the original signed score
average is exactly the geometric grid face flux in the affine trial. -/
theorem physicalCenteredFace_eq_gridFlux (origin center : Site d) (normal axis : Fin d)
    (hcell : Moments.CutVolume.cellSites (scaledCellCorner origin B center) B ⊆ sites)
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (p : I) (k : ℕ) (z : FacePhysicalCoins sites) :
    let V := sampleVolume sites z.1.2
    let ω := profileEnvironment sites z.1.1
    let core := markedBulkCore corners inside z.1
    let S := V.signsOfCoins ω (fun q => z.2 (embed z.1.2 q.val.val.val))
    let O := V.orientationFromSigns ω core S
    let G := V.directed ω core O
    let a := increment V ω core S axis (p : ℝ)
    physicalCenteredFace corners inside (originalFaceRoot origin center normal hcell) embed axis normal p k z =
      actualGridFlux V ω core O origin (B : ℤ) (G.fluxWeight a (trial G a k)) (center,normal) /
        ((B : ℝ)^(d-1)) - idealFaceMean p axis normal k := by
  intro V ω core S O G a
  let w := G.fluxWeight a (trial G a k)
  let e := geometricFaceBondEquiv V origin center normal hcell
  let c := idealFaceMean p axis normal k
  have hs :
      (∑ L : Moments.CutVolume.FacePort normal B,
        physicalFaceScore corners inside embed axis normal (p : ℝ) k
          (originalFaceRoot origin center normal hcell L) z) =
      actualGridFlux V ω core O origin B w (center,normal) := by
    rw [actualGridFlux_eq_sum_bondScore, ← Finset.sum_attach (faceBonds V origin B (center,normal))]
    exact e.sum_comp (fun q => bondScore V ω core O w q.val)
  unfold physicalCenteredFace physicalCenteredBond
  rw [Finset.sum_sub_distrib,hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sub_div,
    Moments.CutVolume.card_facePort,Nat.cast_pow]
  have hB : (0 : ℝ) < B := by exact_mod_cast NeZero.pos B
  have h : (B : ℝ) ^ (d-1) ≠ 0 := (pow_pos hB _).ne'
  rw [mul_comm _ c,mul_div_assoc,div_self h,mul_one]

end
end LorentzMirror.Affine.Raw
