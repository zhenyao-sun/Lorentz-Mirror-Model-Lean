import LorentzMirror.Affine.FullBoxFaceObservation

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention
open _root_.LorentzMirror.Moments.CutVolume
open _root_.LorentzMirror.Affine.CutVolume

noncomputable section

variable {d B b top : ℕ} [NeZero B]

/-- A single positive box face has a bounded fourth payoff, including
both exterior faces and all failed interior couplings. -/
theorem fullBox_centeredFace_fourth
    (p rate : I) (hp : 0 < (p : ℝ)) (hB : 6 ≤ B) (hb : 16*(3^d+2) ≤ b)
    (hd : 0 < d) (transverse : Fin d → Fin d) (offAxis : ∀ i, transverse i ≠ i)
    (L slice M N : ℕ) (hbudget : 2*d*N + (2*(M+1))*slice ≤ B/3+1)
    (h c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c + Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ) ≤ (flagLowerMass d p).toReal*N)
    (axis : Fin d) (k : ℕ) (hseries : (b : ℝ)^(d+4)*Real.exp (-min c κ) ≤ 1/2)
    (anchor : Site d) (j : BoxFaceIndex d (b^top))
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
    let J₀ := ((2*(k : ℝ)+1)*(p : ℝ)*(C*b : ℕ))^4 * (1+2*(F*A)*(b : ℝ)^4*((b : ℝ)^d*q)^2)
    let J := 8*(J₀+(idealFaceMean p axis j.1.1 k)^4)
    ∀ [MeasurableSpace (FacePort j.1.1 B)] [MeasurableSingletonClass (FacePort j.1.1 B)]
      (embed : ∀ cuts : CutSample sites, (sampleVolume sites cuts).Dart ↪ ℕ),
    let U := signedBoxFaceCentered corners inside anchor j axis p k embed
    Measurable U ∧ Integrable (fun z => (U z)^4) (facePhysicalCoinsLaw sites p rate) ∧
      (∫ z, (U z)^4 ∂facePhysicalCoinsLaw sites p rate) ≤ J := by
  intro C A q sites base corners inside F J₀ J _ _ embed U
  let ν := facePhysicalCoinsLaw sites p rate
  have hb₀ : 0 < b := (show 0 < 16*(3^d+2) by positivity).trans_le hb
  have hJ₀ : 0 ≤ J₀ := by dsimp [J₀,C,A,F,q]; positivity
  by_cases hj : j.2.val = 0
  · have he : U = fun _ => -idealFaceMean p axis j.1.1 k :=
      funext (signedBoxFaceCentered_exterior corners inside anchor j axis p k embed rfl (Or.inl hj))
    rw [he]
    refine ⟨measurable_const,integrable_const _,?_⟩
    simp only [integral_const,probReal_univ,one_smul]
    rw [Even.neg_pow (by decide : Even 4)]
    dsimp only [J]
    nlinarith only [hJ₀,show 0 ≤ (idealFaceMean p axis j.1.1 k)^4 by positivity]
  · let root := originalFaceRoot anchor (boxFaceIndex d (b^top) j).1 j.1.1
      (fullBoxFace_lowerCellFits (B := B) hb₀ j hj anchor)
    let R := FacePort j.1.1 B
    have hR : Nonempty R := Fintype.card_pos_iff.mp (by
      change 0 < Fintype.card (FacePort j.1.1 B)
      rw [card_facePort]
      exact Nat.pow_pos (NeZero.pos B))
    let V := physicalCenteredFace corners inside root embed axis j.1.1 p k
    have he : U = V := funext (signedBoxFaceCentered_eq_faceScore corners inside anchor j axis p k embed _)
    rw [he]
    let X := physicalCenteredBond corners inside root embed axis j.1.1 p k
    have hX (r : R) : Measurable (X r) :=
      (physicalFaceScore_payoff corners inside embed axis j.1.1 p rate k (root r) (root r)
        (fun z => z.1 - idealFaceMean p axis j.1.1 k)).1
    have hVm : Measurable V := (Finset.measurable_sum _ (fun r _ => hX r)).div measurable_const
    obtain ⟨hV,hJ⟩ := physicalCenteredFace_fourth corners inside root embed axis j.1.1 p rate k
    have hi : Integrable (fun z => (V z)^4) ν := by
      have hi := hV.integrable_norm_pow (p := 4) (by decide)
      have he (v : ℝ) : ‖v‖^4 = v^4 := by
        rw [Real.norm_eq_abs,show (4 : ℕ) = 2*2 by decide,pow_mul,pow_mul,sq_abs]
      simpa only [he] using hi
    refine ⟨hVm,hi,hJ.trans ?_⟩
    have hm (a : R) : (∫ z, (X a z)^4 ∂ν) ≤ J :=
      physicalCenteredBond_fourth_le corners inside root embed axis j.1.1 p rate k a J₀
        (fullBox_signedFaceScore_fourth p rate hp hB hb hd transverse offAxis L slice M N hbudget
          h c κ hc hκ hsmall hcost axis j.1.1 k hseries anchor top w embed (root a))
    apply (div_le_iff₀ (show (0 : ℝ) < Fintype.card R by positivity)).mpr
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm J] using
      (Finset.sum_le_sum (fun a _ => hm a) : (∑ a : R, _) ≤ ∑ _ : R, J)

end
end LorentzMirror.Affine.Raw
