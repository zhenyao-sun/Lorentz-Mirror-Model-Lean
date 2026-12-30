import LorentzMirror.Affine.PhysicalFaceFourth
import LorentzMirror.Affine.FullBoxScoreMoments

open MeasureTheory
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine
open Moments Retention DirectedNetwork
open _root_.LorentzMirror.Moments.CutVolume

noncomputable section

/-- Combine the two-root square estimate with the true pre-cut route
weight and the physical single-bond moments. Each root label denotes a
fixed geometric bond, even though its score depends on the sample. -/
theorem fullBox_weightedFace_of_witness
    (d b : ℕ) (hb : 0 < b) (hs : 3 ≤ b^d) (κ : ℝ) (hκ : 0 < κ)
    (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2) :
    ∃ T : ℝ, ∀ {B : ℕ} [NeZero B] (anchor : Site d) (p : ℝ) (rate : I)
      (top L K M : ℕ) (h : ℝ)
      (witness : FullBoxWitnessBound anchor B b top p L K M h (ENNReal.ofReal (Real.exp (-κ))))
      (x : FullBottom b top ({0} : Finset (Site d))) (y : Option (FullBottom b top {0})),
      let sites := cellSites anchor (B*b^top)
      let old := sampledCellBase sites anchor B L K M h false
      let W z := (b : ℝ)^((2*d+1)*max (sampledProjectionDepth hb hs (old z) x)
        ((y.map (sampledProjectionDepth hb hs (old z))).getD 0))
      let base := sampledCellBase sites anchor B L K M h true
      let vol z := sampleVolume sites z.2
      let env (z : MarkedSample sites × CutSample sites) := extendSample sites (fun i => (z.1 i).2)
      let core z := (vol z).retainedCore (env z) (sampleMark z.1) (frontierCorners anchor B b top (base z))
        (frontierCorners_inside anchor hb (base z))
      ∀ (O : ∀ z, (vol z).Orientation (env z) (core z)) (axis : Fin d) (depth : ℕ)
        (face : Affine.CutVolume.GridFace d) {A : Type} [Fintype A] [Nonempty A]
        (index : ∀ z, A ≃ ↥(Affine.CutVolume.faceBonds (vol z) anchor B face))
        (root : A → sites × Port d) (_ : ∀ z a, (index z a).val = root a)
        (center J δ Q : ℝ),
        let ν := markedFiniteLaw sites p rate
        let flux z :=
          let G := (vol z).directed (env z) (core z) (O z)
          let inc e := p * (vol z).displacement (env z) (core z) (O z) axis e
          G.fluxWeight inc (trial G inc depth)
        let U := centeredPhysicalFlux (A := A) vol env core O flux anchor B face center
        (∀ a, (∫ z, |Affine.CutVolume.bondScore (vol z) (env z) (core z) (O z) (flux z) (root a)|^4
          ∂ν) ≤ J) →
        (∫ z, (U z)^2 ∂ν) ≤ √δ * √Q →
        (∫ z, W z * (U z)^2 ∂ν) ≤ √(√T * √(8*(J+center^4))) * √(√δ * √Q) := by
  obtain ⟨T,hT⟩ := fullBox_face_route_weight_fourth_of_witness d b hb hs κ hκ hsmall
  refine ⟨T,?_⟩
  intro B _ anchor p rate top L K M h witness x y sites old W base vol env core
    O axis depth face A _ _ index root hroot center J δ Q ν flux U hfour hpair
  let : IsProbabilityMeasure ν := by unfold ν markedFiniteLaw; infer_instance
  apply weighted_physicalFlux_of_pair_bound vol env core O flux anchor B face index center ν
    W (fun z => by unfold W; positivity) T (8*(J+center^4)) δ Q
    (hT anchor p rate top L K M h witness x y) ?_ hpair
  intro a
  apply centeredBondScore_fourth_le
  simpa only [hroot] using hfour a

end
end LorentzMirror.Affine
