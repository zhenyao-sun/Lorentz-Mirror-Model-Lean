import LorentzMirror.Affine.FaceSignedMomentTransfer
import LorentzMirror.Affine.FullBoxScoreMoments

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention
open _root_.LorentzMirror.Moments.CutVolume

noncomputable section

/-- The full-box witness controls the fourth moment of the physical
score on the very signed law used in the two-crossing comparison. -/
theorem fullBox_signedFaceScore_fourth {d B b : ℕ} [NeZero B]
    (p rate : I) (hp : 0 < (p : ℝ)) (hB : 6 ≤ B) (hb : 16*(3^d+2) ≤ b)
    (hd : 0 < d) (transverse : Fin d → Fin d) (offAxis : ∀ i, transverse i ≠ i)
    (L slice M N : ℕ) (hbudget : 2*d*N + (2*(M+1))*slice ≤ B/3+1)
    (h c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c + Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ) ≤ (flagLowerMass d p).toReal*N)
    (axis normal : Fin d) (k : ℕ) (hseries : (b : ℝ)^(d+4)*Real.exp (-min c κ) ≤ 1/2)
    (anchor : Site d) (top : ℕ)
    (w : FullBoxWitnessBound anchor B b top p L slice M h (ENNReal.ofReal (Real.exp (-κ)))) :
    let C := 2*b*B
    let A : ℝ := 4 + (2*3^d : ℕ)*2
    let q := Real.exp (-min c κ)
    let sites := cellSites anchor (B*b^top)
    let base := sampledCellBase sites anchor B L slice M h true
    let corners z := frontierCorners anchor B b top (base z)
    let inside z := frontierCorners_inside (B := B) (top := top) anchor
      (show 0 < b from (show 0 < 16*(3^d+2) by positivity).trans_le hb) (base z)
    let F := ((2*d : ℕ) : ℝ) * (7*((k+1 : ℕ) : ℝ)*(C : ℝ))^d
    ∀ (embed : ∀ cuts : CutSample sites, (sampleVolume sites cuts).Dart ↪ ℕ) (x : sites),
    (∫ z, |physicalFaceScore corners inside embed axis normal (p : ℝ) k x z|^4
      ∂facePhysicalCoinsLaw sites p rate) ≤
        ((2*(k : ℝ)+1)*(p : ℝ)*(C*b : ℕ))^4 *
          (1+2*(F*A)*(b : ℝ)^4*((b : ℝ)^d*q)^2) := by
  intro C A q sites base corners inside F embed x
  apply physicalFaceScore_fourth_of_orientations corners inside p rate axis normal k x embed
  intro O
  exact fullBox_bondScore_moment_of_witness (p : ℝ) (by rw [density_of_mem p.property]; exact hp)
    hB hb hd transverse offAxis L slice M N hbudget h c κ hc hκ hsmall hcost axis k 4 hseries
    anchor top rate w O (x,(normal,true))

end
end LorentzMirror.Affine.Raw
