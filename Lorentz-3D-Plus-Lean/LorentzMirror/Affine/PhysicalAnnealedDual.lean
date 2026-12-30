import LorentzMirror.Affine.FullBoxObservableBridge

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention Homogenization
open _root_.LorentzMirror.Moments.CutVolume
open _root_.LorentzMirror.Affine.CutVolume

noncomputable section

set_option maxHeartbeats 1200000 in
/-- The full normalized dual estimate with the literal bulk, terminal,
trace and route observables used by the source bounds. -/
theorem fullBox_physical_dual (n B b top : ℕ) [NeZero B] (hb : 3 ≤ b)
    (anchor : Site (n+3)) (p rate : I) (hp : 0 < (p : ℝ)) (L slice M : ℕ) (slope : ℝ)
    (hSlice : slice < B) (hs : 2*((n+3 : ℕ) : ℝ) < slope)
    (axis : Fin (n+3)) (depth : ℕ) :
    let sites := cellSites anchor (B*b^top)
    let hb₀ : 0 < b := by omega
    let hbPow : 3 ≤ b^(n+3) := hb.trans (by simpa using Nat.pow_le_pow_right hb₀ (by omega : 1 ≤ n+3))
    let select := fullBoxMomentCoreRule (B := B) (top := top) anchor hb₀ L slice M slope
    let base := sampledCellBase sites anchor B L slice M slope true
    let corners z := frontierCorners anchor B b top (base z)
    let inside z := frontierCorners_inside (B := B) (top := top) anchor hb₀ (base z)
    let face := B^(n+2) - 2*(slice*B^(n+1))
    let η₀ := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let A := (projectedCellCosts (n+3) L slope).1
    let Q := (projectedCellCosts (n+3) L slope).2
    let D := (2*(n+3) : ℕ)
    let R := 16*(n+3 : ℝ)*((10*Q+20)/face)
    η₀ < 1 → 0 < face → 16*projectedCellFactor n b*(10*Q+20) ≤ face →
    ∀ embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ,
    actualSignedDualCost sites select p rate axis depth ≤
      4*(A*actualMarkedBulkResidual corners inside p rate axis depth embed +
        sourceTraceMultiplier n B b L slice slope *
          (annealedTraceReferenceSquare sites p axis rate select / ((p : ℝ)*sites.card)) +
        (2+2*D*A)*(actualMarkedTerminalCorrection corners inside p rate axis depth true / ((p : ℝ)*sites.card)) +
        (R*((B : ℝ)^(n+2))^2 / ((p : ℝ)*(B : ℝ)^(n+3))) *
          ((∑ j : BoxFaceIndex (n+3) (b^top),
            ∫ z, fullBoxFaceWeight hb₀ hbPow (base z.1) j *
              (signedBoxFaceCentered corners inside anchor j axis p depth embed z)^2
              ∂facePhysicalCoinsLaw sites p rate) / (((b^top : ℕ) : ℝ)^(n+3)))) := by
  intro sites hb₀ hbPow select base corners inside face η₀ A Q D R hη hface hbudget embed
  let core (c : CutSample sites) (a : VolumeFairProfile (sampleVolume sites c)) :=
    markedBulkCore corners inside (a.1,c)
  let residual (c : CutSample sites) (a : VolumeFairProfile (sampleVolume sites c)) :=
    signedResidualSquare (sampleVolume sites c) (core c a) a p axis depth
  let terminal (c : CutSample sites) (a : VolumeFairProfile (sampleVolume sites c)) :=
    signedBoundaryFluxSquare (sampleVolume sites c) (core c a) a p axis depth
  let flux (c : CutSample sites) (a : VolumeFairProfile (sampleVolume sites c)) :=
    signedFaceFluxSquare (B := B) (top := top) (sampleVolume sites c) (core c a) a anchor
      (base (a.1,c)) hb₀ hbPow p axis depth (fun j => idealFaceMean p axis j depth)
  let ref (c : CutSample sites) (a : VolumeFairProfile (sampleVolume sites c)) :=
    traceReferenceSquare (sampleVolume sites c) (select c) p axis a
  have hc (c : CutSample sites) (a : VolumeFairProfile (sampleVolume sites c)) :
      selectedTraceCore (sampleVolume sites c) (select c) a = core c a :=
    fullBoxMomentCoreRule_markedBulk anchor hb₀ L slice M slope c a
  have hfinite := fullBox_annealed_dual n B b top hb anchor p hp rate L slice M slope
    hSlice hs axis depth (fun j => idealFaceMean p axis j depth) hη hface hbudget
  change actualSignedDualCost sites select p rate axis depth ≤
    4*(A*signedExpectationPerMark sites p rate (fun c a =>
      signedResidualSquare (sampleVolume sites c) (selectedTraceCore (sampleVolume sites c) (select c) a) a p axis depth)+
      sourceTraceMultiplier n B b L slice slope*signedExpectationPerMark sites p rate ref+
      (2+2*D*A)*signedExpectationPerMark sites p rate (fun c a =>
        signedBoundaryFluxSquare (sampleVolume sites c) (selectedTraceCore (sampleVolume sites c) (select c) a) a p axis depth)+
      R*signedExpectationPerMark sites p rate (fun c a =>
        signedFaceFluxSquare (B := B) (top := top) (sampleVolume sites c)
          (selectedTraceCore (sampleVolume sites c) (select c) a) a anchor (base (a.1,c))
          hb₀ hbPow p axis depth (fun j => idealFaceMean p axis j depth))) at hfinite
  simp_rw [hc] at hfinite
  change actualSignedDualCost sites select p rate axis depth ≤
    4*(A*signedExpectationPerMark sites p rate residual+
      sourceTraceMultiplier n B b L slice slope*signedExpectationPerMark sites p rate ref+
      (2+2*D*A)*signedExpectationPerMark sites p rate terminal+
      R*signedExpectationPerMark sites p rate flux) at hfinite
  have hr : signedExpectationPerMark sites p rate residual =
      actualMarkedBulkResidual corners inside p rate axis depth embed :=
    (actualMarkedBulkResidual_eq_fairProfile corners inside p rate axis depth embed).symm
  have ht : signedExpectationPerMark sites p rate terminal =
      actualMarkedTerminalCorrection corners inside p rate axis depth true / ((p : ℝ)*sites.card) := rfl
  have href : signedExpectationPerMark sites p rate ref =
      annealedTraceReferenceSquare sites p axis rate select / ((p : ℝ)*sites.card) := rfl
  have hf := signedExpectationPerMark_face_eq (top := top) corners inside anchor hb₀ hbPow base axis p rate depth embed
  change signedExpectationPerMark sites p rate flux = _ at hf
  rw [hr,ht,href,hf] at hfinite
  refine hfinite.trans_eq ?_
  congr 2
  have hcard : (sites.card : ℝ) = (B : ℝ)^(n+3) * (((b^top : ℕ) : ℝ)^(n+3)) := by
    dsimp only [sites]
    rw [fullBox_card,Nat.cast_pow,Nat.cast_mul,mul_pow]
  rw [hcard]
  simp only [show n+3-1 = n+2 by omega]
  ring

end
end LorentzMirror.Affine.Raw
