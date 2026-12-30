import LorentzMirror.Affine.FaceCenteredMoment
import LorentzMirror.Affine.FaceGeometricComparison

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention
open _root_.LorentzMirror.Moments.CutVolume
open _root_.LorentzMirror.Affine.CutVolume

noncomputable section

/-- The physical projection weight and the actual post-cut
signed grid flux satisfy the weighted comparison on a common full-box
sample. The only probability still visible is the four-gate failure
mass of that particular geometric face. -/
theorem fullBox_weighted_signedFace_le {d b : ℕ} (hd : 0 < d)
    (hb : 0 < b) (hb' : 16*(3^d+2) ≤ b) (hs : 3 ≤ b^d) (routeDecay : ℝ)
    (hrouteDecay : 0 < routeDecay) (hrouteSmall : ENNReal.ofReal (Real.exp (-routeDecay)) ≤ 1/2) (post : Bool := false) :
    ∃ T : ℝ, ∀ {B : ℕ} [NeZero B] (hB : 6 ≤ B)
      (anchor : Site d) (p rate : I) (hp : 0 < (p : ℝ))
      (top L slice M N : ℕ) (hbudget : 2*d*N + (2*(M+1))*slice ≤ B/3+1)
      (transverse : Fin d → Fin d) (offAxis : ∀ i, transverse i ≠ i)
      (h c κ : ℝ) (hc : 0 < c) (hDecay : routeDecay ≤ κ)
      (hcost : c + Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ) ≤ (flagLowerMass d p).toReal*N)
      (hseries : (b : ℝ)^(d+4)*Real.exp (-min c κ) ≤ 1/2)
      (witness : FullBoxWitnessBound anchor B b top p L slice M h (ENNReal.ofReal (Real.exp (-κ))))
      (x : FullBottom b top ({0} : Finset (Site d))) (y : Option (FullBottom b top {0}))
      (normal axis : Fin d) (K k cutoff len : ℕ)
      (hcut : 1 < cutoff) (hlen : cutoff*(4*searchBudget d K) ≤ len) (hk : k ≤ K) (hK : 0 < K)
      [MeasurableSpace (FacePort normal B)] [MeasurableSingletonClass (FacePort normal B)],
      let sites := cellSites anchor (B*b^top)
      let R := FacePort normal B
      let old := sampledCellBase sites anchor B L slice M h post
      let W z := (b : ℝ)^((2*d+1)*max (sampledProjectionDepth hb hs (old z) x)
        ((y.map (sampledProjectionDepth hb hs (old z))).getD 0))
      let base := sampledCellBase sites anchor B L slice M h true
      let corners z := frontierCorners anchor B b top (base z)
      let inside z := frontierCorners_inside (B := B) (top := top) anchor hb (base z)
      let C := 2*b*B
      let A : ℝ := 4 + (2*3^d : ℕ)*2
      let F := ((2*d : ℕ) : ℝ) * (7*((k+1 : ℕ) : ℝ)*(C : ℝ))^d
      let J := 8*(((2*(k : ℝ)+1)*(p : ℝ)*(C*b : ℕ))^4 *
        (1+2*(F*A)*(b : ℝ)^4*((b : ℝ)^d*Real.exp (-min c κ))^2) + (idealFaceMean p axis normal k)^4)
      let idealFourth := 32 * (4 : ℝ)^4 * ((k : ℝ)^4+1) * 5^5
      let center := x.val
      ∀ (hcell : cellSites (scaledCellCorner anchor B center) B ⊆ sites)
        (cells : Finset (Site d)),
      let root := originalFaceRoot anchor center normal hcell
      let μ := (faceExperimentLaw sites p rate).prod (uniformOn (Set.univ : Set (R × R)))
      let δ := μ.real (faceReplayFailure corners inside cells root normal cutoff K hcut)
      (∀ z ∈ faceInspectionRegion (fun j => (root j).val) ((K+1)*cutoff+1),
        ∃ j ∈ cells, z ∈ cellSites j B) →
      ∀ (embed : ∀ cuts : CutSample sites, (sampleVolume sites cuts).Dart ↪ ℕ),
      (∫ z, W z.1 * (physicalCenteredFace corners inside root embed axis normal p k z)^2
        ∂facePhysicalCoinsLaw sites p rate) ≤
      √(√T * √J) * √(√δ * √(2*(J+idealFourth))) := by
  obtain ⟨T,hT⟩ := fullBox_face_route_weight_fourth_of_witness d b hb hs routeDecay hrouteDecay hrouteSmall post
  refine ⟨T,?_⟩
  intro B _ hB anchor p rate hp top L slice M N hbudget transverse offAxis h c κ hc hDecay hcost hseries witness
    x y normal axis K k cutoff len hcut hlen hk hK _ _ sites R old W base corners inside C A F J idealFourth center
    hcell cells root μ δ hcover embed
  have hR : Nonempty R := Fintype.card_pos_iff.mp (by
    change 0 < Fintype.card (FacePort normal B)
    rw [card_facePort]
    exact Nat.pow_pos (NeZero.pos B))
  let rank (rt : R × R) : StagePort (initial (root rt.1).val (root rt.2).val normal K) ↪ ℕ :=
    (Fintype.equivFin _).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩
  have hW : ∀ z, 0 ≤ W z := by intro z; dsimp [W]; positivity
  have ht := physicalCenteredFace_weighted_le corners inside hd p rate hp cells root normal axis cutoff len K k
    hcut hlen hk hK hcover rank embed W hW
  have hκ : 0 < κ := hrouteDecay.trans_le hDecay
  have hμ : ENNReal.ofReal (Real.exp (-κ)) ≤ ENNReal.ofReal (Real.exp (-routeDecay)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hDecay))
  have witnessRoute : FullBoxWitnessBound anchor B b top p L slice M h
      (ENNReal.ofReal (Real.exp (-routeDecay))) :=
    fun n x hn hx i hi => (witness n x hn hx i hi).trans (pow_le_pow_left' hμ _)
  have hroute := hT anchor p rate top L slice M h witnessRoute x y
  have hn : (0 : ℝ) < Fintype.card R := by positivity
  let X := physicalCenteredBond corners inside root embed axis normal p k
  have hm (a : R) : (∫ z, (X a z)^4 ∂facePhysicalCoinsLaw sites p rate) ≤ J :=
    physicalCenteredBond_fourth_le corners inside root embed axis normal p rate k a _
      (fullBox_signedFaceScore_fourth p rate hp hB hb' hd transverse offAxis L slice M N hbudget
        h c κ hc hκ (hμ.trans hrouteSmall) hcost axis normal k hseries anchor top witness embed (root a))
  have hmean : (∑ a : R, ∫ z, (X a z)^4 ∂facePhysicalCoinsLaw sites p rate) / (Fintype.card R : ℝ) ≤ J := by
    apply (div_le_iff₀ hn).mpr
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm J] using
      (Finset.sum_le_sum (fun a _ => hm a) : (∑ a : R, _) ≤ ∑ _ : R, J)
  refine ht.trans (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · exact mul_le_mul (Real.sqrt_le_sqrt hroute) (Real.sqrt_le_sqrt hmean)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add hmean le_rfl) (by norm_num)))
      (Real.sqrt_nonneg _)

end
end LorentzMirror.Affine.Raw
