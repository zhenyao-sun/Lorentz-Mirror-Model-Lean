import LorentzMirror.Affine.FullBoxAnnealedDual
import LorentzMirror.Affine.ActualSignedEnergy
import LorentzMirror.Affine.OrderedSourceTrial

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention DirectedNetwork Homogenization
open _root_.LorentzMirror.Moments.CutVolume
open _root_.LorentzMirror.Affine.CutVolume

noncomputable section

variable {d B b top : ℕ} [NeZero B]

theorem fullBoxMomentCoreRule_markedBulk (anchor : Site d) (hb : 0 < b) (L slice M : ℕ) (slope : ℝ)
    (cut : CutSample (cellSites anchor (B*b^top)))
    (a : VolumeFairProfile (sampleVolume (cellSites anchor (B*b^top)) cut)) :
    let sites := cellSites anchor (B*b^top)
    let V := sampleVolume sites cut
    let base := sampledCellBase sites anchor B L slice M slope true
    let corners z := frontierCorners anchor B b top (base z)
    let inside z := frontierCorners_inside (B := B) (top := top) anchor hb (base z)
    selectedTraceCore V (fullBoxMomentCoreRule (B := B) (top := top) anchor hb L slice M slope cut) a =
      markedBulkCore corners inside (a.1,cut) := by
  intro sites V base corners inside
  exact fullBoxMomentCoreRule_observed anchor hb L slice M slope cut a

/-- The physical full-box finite sandwich uses exactly the signed trial
that is bounded in (39), and the dual payoff to be bounded in (40). -/
theorem actualFullBox_energy_comparison (anchor : Site d) (hb : 0 < b) (L slice M : ℕ) (slope : ℝ)
    (p : ℝ) (hp : 0 < p) (rate : I) (axis : Fin d) (depth : ℕ) :
    let sites := cellSites anchor (B*b^top)
    let select := fullBoxMomentCoreRule (B := B) (top := top) anchor hb L slice M slope
    let base := sampledCellBase sites anchor B L slice M slope true
    let corners z := frontierCorners anchor B b top (base z)
    let inside z := frontierCorners_inside (B := B) (top := top) anchor hb (base z)
    |√(terminalAffineEnergy axis sites p rate) -
      √(actualMarkedFullTrial corners inside p rate axis depth)| ≤
        2*√(actualSignedDualCost sites select p rate axis depth) := by
  intro sites select base corners inside
  have he : actualSignedTrialCost sites select p rate axis depth =
      actualMarkedFullTrial corners inside p rate axis depth := by
    unfold actualSignedTrialCost actualMarkedFullTrial
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun cut => integral_congr_ae (ae_of_all _ fun a => by
      dsimp only
      rw [fullBoxMomentCoreRule_markedBulk anchor hb L slice M slope cut a]
      rfl)
  rw [← he]
  exact actualSigned_energy_comparison sites select p hp rate axis depth
    (fun cut f a x h => fullBoxMomentCoreRule_isMarked anchor hb L slice M slope cut f a x h)

variable {sites : Finset (Site d)}
variable (corners : MarkedSample sites × CutSample sites → Finset (Site d))
variable (inside : ∀ z c, c ∈ corners z → cellSites c B ⊆ (sampleVolume sites z.2).sites)

theorem actualMarkedBulkResidual_eq_fairProfile (p : ℝ) (rate : I) (axis : Fin d) (K : ℕ)
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ) :
    actualMarkedBulkResidual corners inside p rate axis K embed =
      (∫ c : CutSample sites, ∫ a,
        signedResidualSquare (sampleVolume sites c) (markedBulkCore corners inside (a.1,c)) a p axis K
        ∂fairProfileLaw (sampleVolume sites c).sites (sampleVolume sites c).cuts p
        ∂cutLaw sites rate) / (p*sites.card) := by
  unfold actualMarkedBulkResidual
  congr 1
  let g (c : CutSample sites) (a : VolumeFairProfile (sampleVolume sites c)) :=
    signedResidualSquare (sampleVolume sites c) (markedBulkCore corners inside (a.1,c)) a p axis K
  refine (integral_congr_ae (ae_of_all _ (fun w => ?_))).trans
    (integral_markedAmbient_eq_fairProfile p rate embed g)
  have hi (x : sites) := (actualMarkedResidual_section_payoff corners inside embed axis p K 2 (w,x)).2
  rw [← integral_finsetSum _ (fun x _ => hi x)]
  apply integral_congr_ae
  exact ae_of_all _ (fun u => by
    simp only [g,signedResidualSquare,actualMarkedResidual,
      Moments.CutVolume.pathCoinsEquivHalfSigns,Moments.CutVolume.pathCoinsEquivSigns,
      Equiv.trans_apply,Equiv.coe_fn_mk]
    let V := sampleVolume sites w.2
    let ω := profileEnvironment sites w.1
    let C := markedBulkCore corners inside w
    let S := V.signsOfCoins ω (fun j => u (embed w.2 j.val.val.val))
    let O := V.orientationFromSigns ω C (V.pathSignsOfHalfSigns ω (V.physicalHalfSigns ω S))
    change (∑ i, (residualAt V ω C S axis p K i)^2) =
      ∑ x, (remaining (V.directed ω C O)
        (increment V ω C (V.pathSignsOfHalfSigns ω (V.physicalHalfSigns ω S)) axis p) K x)^2
    let norm (s : V.PathSigns ω) :=
      ∑ x, (remaining (V.directed ω C (V.orientationFromSigns ω C s))
        (increment V ω C s axis p) K x)^2
    exact (residualAt_power_sum V ω C S axis p K 2 (by decide)).trans
      (congrArg norm (Moments.CutVolume.pathSignsOfHalfSigns_physicalHalfSigns V ω S).symm))

theorem actualMarkedBoundaryFlux_eq_fairProfile (p : ℝ) (rate : I) (axis : Fin d) (K : ℕ) :
    actualMarkedTerminalCorrection corners inside p rate axis K true =
      ∫ c : CutSample sites, ∫ a,
        signedBoundaryFluxSquare (sampleVolume sites c) (markedBulkCore corners inside (a.1,c)) a p axis K
        ∂fairProfileLaw (sampleVolume sites c).sites (sampleVolume sites c).cuts p
        ∂cutLaw sites rate := rfl

/-- Finite path representatives make the original ambient signed
observable integrable on the joint marked-table and coin law. -/
private theorem integrable_signedAmbient (p rate : I)
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (g : ∀ c : CutSample sites, VolumeFairProfile (sampleVolume sites c) → ℝ) :
    let f (z : FacePhysicalCoins sites) :=
      let V := sampleVolume sites z.1.2
      let ω := profileEnvironment sites z.1.1
      g z.1.2 ⟨z.1.1,V.pathCoinsEquivHalfSigns ω (fun j => z.2 (embed z.1.2 j.val.val.val))⟩
    Integrable f (facePhysicalCoinsLaw sites p rate) := by
  intro f
  let μ := markedFiniteLaw sites p rate
  let τ := Measure.infinitePi fun _ : ℕ => fairCoin
  have : IsProbabilityMeasure μ := by unfold μ markedFiniteLaw; infer_instance
  let pick (w : MarkedSample sites × CutSample sites) (u : ℕ → Bool)
      (j : (sampleVolume sites w.2).PathRepresentative (profileEnvironment sites w.1)) :=
    u (embed w.2 j.val.val.val)
  let G (w : MarkedSample sites × CutSample sites)
      (s : (sampleVolume sites w.2).PathRepresentative (profileEnvironment sites w.1) → Bool) :=
    g w.2 ⟨w.1,(sampleVolume sites w.2).pathCoinsEquivHalfSigns (profileEnvironment sites w.1) s⟩
  have hm (w) : Measurable (pick w) := measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
  have hMeas : Measurable f := by
    apply measurable_from_prod_countable_right
    exact fun w => (measurable_of_countable (G w)).comp (hm w)
  change Integrable f (μ.prod τ)
  rw [integrable_prod_iff hMeas.aestronglyMeasurable]
  refine ⟨ae_of_all _ (fun w => ?_),Integrable.of_finite⟩
  have hPres : MeasurePreserving (pick w) τ
      ((sampleVolume sites w.2).pathCoinLaw (profileEnvironment sites w.1)) :=
    ⟨hm w,ambient_physical_coins_law _ _ (embed w.2)⟩
  exact (hPres.integrable_comp (measurable_of_countable (G w)).aestronglyMeasurable).2 Integrable.of_finite

theorem integral_signedFaceFlux_eq_fairProfile (anchor : Site d) (hb : 0 < b) (hbPow : 3 ≤ b^d)
    (base : MarkedSample sites × CutSample sites → Site d → Prop)
    (axis : Fin d) (p rate : I) (K : ℕ) (j : BoxFaceIndex d (b^top))
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ) :
    let μ := facePhysicalCoinsLaw sites p rate
    (∫ c : CutSample sites, ∫ a,
      fullBoxFaceWeight hb hbPow (base (a.1,c)) j *
        (let V := sampleVolume sites c
         let ω := profileEnvironment V.sites a.1
         let core := markedBulkCore corners inside (a.1,c)
         let S := V.pathSignsOfHalfSigns ω a.2
         let O := V.orientationFromSigns ω core S
         let G := V.directed ω core O
         let k := increment V ω core S axis (p : ℝ)
         actualGridFlux V ω core O anchor B (G.fluxWeight k (trial G k K))
           (boxFaceIndex d (b^top) j) - (B : ℝ)^(d-1)*idealFaceMean p axis j.1.1 K)^2
      ∂fairProfileLaw (sampleVolume sites c).sites (sampleVolume sites c).cuts p ∂cutLaw sites rate) =
      ((B : ℝ)^(d-1))^2 *
        (∫ z, fullBoxFaceWeight hb hbPow (base z.1) j *
          (signedBoxFaceCentered corners inside anchor j axis p K embed z)^2 ∂μ) := by
  intro μ
  let W (z : FacePhysicalCoins sites) := fullBoxFaceWeight hb hbPow (base z.1) j
  let f (z : FacePhysicalCoins sites) := signedBoxFaceCentered corners inside anchor j axis p K embed z
  let g (c : CutSample sites) (a : VolumeFairProfile (sampleVolume sites c)) :=
    let V := sampleVolume sites c
    let ω := profileEnvironment V.sites a.1
    let core := markedBulkCore corners inside (a.1,c)
    let S := V.pathSignsOfHalfSigns ω a.2
    let O := V.orientationFromSigns ω core S
    let G := V.directed ω core O
    let k := increment V ω core S axis (p : ℝ)
    fullBoxFaceWeight hb hbPow (base (a.1,c)) j *
      (actualGridFlux V ω core O anchor B (G.fluxWeight k (trial G k K))
        (boxFaceIndex d (b^top) j) - (B : ℝ)^(d-1)*idealFaceMean p axis j.1.1 K)^2
  let F (z : FacePhysicalCoins sites) :=
    let V := sampleVolume sites z.1.2
    let ω := profileEnvironment V.sites z.1.1
    g z.1.2 ⟨z.1.1,V.pathCoinsEquivHalfSigns ω (fun j => z.2 (embed z.1.2 j.val.val.val))⟩
  have hi : Integrable F μ := integrable_signedAmbient p rate embed g
  have hm : (∫ z, F z ∂μ) = ∫ c, ∫ a, g c a
      ∂fairProfileLaw (sampleVolume sites c).sites (sampleVolume sites c).cuts p ∂cutLaw sites rate := by
    exact (integral_prod F hi).trans (integral_markedAmbient_eq_fairProfile p rate embed g)
  have hB : (0 : ℝ) < B := by exact_mod_cast NeZero.pos B
  change (∫ c, ∫ a, g c a ∂_ ∂_) = ((B : ℝ)^(d-1))^2 * (∫ z, W z*(f z)^2 ∂μ)
  rw [← hm,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun z => by
    simp only [F,g,W,f,signedBoxFaceCentered,Moments.CutVolume.pathCoinsEquivHalfSigns,
      Moments.CutVolume.pathCoinsEquivSigns,Equiv.trans_apply,Equiv.coe_fn_mk]
    rw [Moments.CutVolume.pathSignsOfHalfSigns_physicalHalfSigns]
    let V := sampleVolume sites z.1.2
    let ω := profileEnvironment sites z.1.1
    let C := markedBulkCore corners inside z.1
    let S := V.signsOfCoins ω (fun j => z.2 (embed z.1.2 j.val.val.val))
    let O := V.orientationFromSigns ω C S
    let G := V.directed ω C O
    let k := increment V ω C S axis (p : ℝ)
    let F₀ := actualGridFlux V ω C O anchor B (G.fluxWeight k (trial G k K))
      (boxFaceIndex d (b^top) j)
    let m := idealFaceMean p axis j.1.1 K
    let c := (B : ℝ)^(d-1)
    change W z * (F₀-c*m)^2 = c^2 * (W z * (F₀/c-m)^2)
    have hc : c ≠ 0 := (pow_pos hB (d-1)).ne'
    field_simp)

/-- Move the complete weighted face sum from finite fair profiles to
the physical coins law, with the exact transverse-area scaling. -/
theorem signedExpectationPerMark_face_eq (anchor : Site d) (hb : 0 < b) (hbPow : 3 ≤ b^d)
    (base : MarkedSample sites × CutSample sites → Site d → Prop)
    (axis : Fin d) (p rate : I) (K : ℕ)
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ) :
    signedExpectationPerMark sites p rate (fun c a =>
      signedFaceFluxSquare (B := B) (top := top) (sampleVolume sites c) (markedBulkCore corners inside (a.1,c))
        a anchor (base (a.1,c)) hb hbPow p axis K (fun j => idealFaceMean p axis j K)) =
      (((B : ℝ)^(d-1))^2 *
        ∑ j : BoxFaceIndex d (b^top),
          ∫ z, fullBoxFaceWeight hb hbPow (base z.1) j *
            (signedBoxFaceCentered corners inside anchor j axis p K embed z)^2
            ∂facePhysicalCoinsLaw sites p rate) / ((p : ℝ)*sites.card) := by
  unfold signedExpectationPerMark
  congr 1
  let g (j : BoxFaceIndex d (b^top)) (c : CutSample sites)
      (a : VolumeFairProfile (sampleVolume sites c)) :=
    let V := sampleVolume sites c
    let ω := profileEnvironment V.sites a.1
    let core := markedBulkCore corners inside (a.1,c)
    let S := V.pathSignsOfHalfSigns ω a.2
    let O := V.orientationFromSigns ω core S
    let G := V.directed ω core O
    let k := increment V ω core S axis (p : ℝ)
    fullBoxFaceWeight hb hbPow (base (a.1,c)) j *
      (actualGridFlux V ω core O anchor B (G.fluxWeight k (trial G k K))
        (boxFaceIndex d (b^top) j) - (B : ℝ)^(d-1)*idealFaceMean p axis j.1.1 K)^2
  let μ (c : CutSample sites) := fairProfileLaw (sampleVolume sites c).sites (sampleVolume sites c).cuts (p : ℝ)
  let J (j : BoxFaceIndex d (b^top)) := ∫ z,
    fullBoxFaceWeight hb hbPow (base z.1) j * (signedBoxFaceCentered corners inside anchor j axis p K embed z)^2
    ∂facePhysicalCoinsLaw sites p rate
  change (∫ c, ∫ a, ∑ j, g j c a ∂μ c ∂cutLaw sites rate) = ((B : ℝ)^(d-1))^2 * ∑ j, J j
  have hsum (c : CutSample sites) : (∫ a, ∑ j, g j c a ∂μ c) = ∑ j, ∫ a, g j c a ∂μ c :=
    integral_finsetSum _ (fun _ _ => Integrable.of_finite)
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite),Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ =>
    integral_signedFaceFlux_eq_fairProfile corners inside anchor hb hbPow base axis p rate K j embed)


end
end LorentzMirror.Affine.Raw
