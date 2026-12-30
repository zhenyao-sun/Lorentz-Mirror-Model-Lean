import LorentzMirror.Affine.ActualSignedEnergy

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention Homogenization
open _root_.LorentzMirror.Moments.CutVolume

noncomputable section

variable {d : ℕ}

/-- Original cut and signed-profile expectation per marked-root intensity. -/
def signedExpectationPerMark (sites : Finset (Site d)) (p : ℝ) (rate : I)
    (f : ∀ c : CutSample sites, VolumeFairProfile (sampleVolume sites c) → ℝ) : ℝ :=
  (∫ c, ∫ a, f c a ∂fairProfileLaw (sampleVolume sites c).sites (sampleVolume sites c).cuts p
    ∂cutLaw sites rate) / (p*sites.card)

set_option maxHeartbeats 1000000 in
/-- The normalized annealed four-term estimate uses a single cut law and
the original fair-profile marginal in each of its terms. -/
theorem fullBox_annealed_dual (n B b top : ℕ) [NeZero B] (hb : 3 ≤ b)
    (anchor : Site (n+3)) (p : ℝ) (hp : 0 < p) (rate : I) (L slice M : ℕ) (slope : ℝ)
    (hSlice : slice < B) (hs : 2*((n+3 : ℕ) : ℝ) < slope)
    (axis : Fin (n+3)) (depth : ℕ) (mean : Fin (n+3) → ℝ) :
    let sites := cellSites anchor (B*b^top)
    let select := fullBoxMomentCoreRule (B := B) (b := b) (top := top) anchor
      (by omega : 0 < b) L slice M slope
    let V (c : CutSample sites) := sampleVolume sites c
    let core (c : CutSample sites) (a : VolumeFairProfile (V c)) := selectedTraceCore (V c) (select c) a
    let base (c : CutSample sites) (a : VolumeFairProfile (V c)) :=
      sampledCellBase sites anchor B L slice M slope true (a.1,c)
    let face := B^(n+2) - 2*(slice*B^(n+1))
    let η₀ := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let A := (projectedCellCosts (n+3) L slope).1
    let Q := (projectedCellCosts (n+3) L slope).2
    let D := (2*(n+3) : ℕ)
    let R := 16*(n+3 : ℝ)*((10*Q+20)/face)
    η₀ < 1 → 0 < face → 16*projectedCellFactor n b*(10*Q+20) ≤ face →
    actualSignedDualCost sites select p rate axis depth ≤
      4 * (A*signedExpectationPerMark sites p rate (fun c a => signedResidualSquare (V c) (core c a) a p axis depth) +
        sourceTraceMultiplier n B b L slice slope *
          signedExpectationPerMark sites p rate (fun c a => traceReferenceSquare (V c) (select c) p axis a) +
        (2+2*D*A)*signedExpectationPerMark sites p rate
          (fun c a => signedBoundaryFluxSquare (V c) (core c a) a p axis depth) +
        R*signedExpectationPerMark sites p rate (fun c a =>
          signedFaceFluxSquare (B := B) (top := top) (V c) (core c a) a anchor (base c a)
            (by omega : 0 < b) (hb.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 1 ≤ n+3))) p axis depth mean)) := by
  intro sites select V core base face η₀ A Q D R hη hface hbudget
  have hb₀ : 0 < b := by omega
  have hbPow : 3 ≤ b^(n+3) := hb.trans (by simpa using Nat.pow_le_pow_right hb₀ (by omega : 1 ≤ n+3))
  let μ (c : CutSample sites) := fairProfileLaw (V c).sites (V c).cuts p
  let res (c : CutSample sites) := ∫ a, signedResidualSquare (V c) (core c a) a p axis depth ∂μ c
  let ref (c : CutSample sites) := ∫ a, traceReferenceSquare (V c) (select c) p axis a ∂μ c
  let term (c : CutSample sites) := ∫ a, signedBoundaryFluxSquare (V c) (core c a) a p axis depth ∂μ c
  let flux (c : CutSample sites) := ∫ a,
    signedFaceFluxSquare (B := B) (top := top) (V c) (core c a) a anchor (base c a) hb₀ hbPow p axis depth mean ∂μ c
  let dual (c : CutSample sites) := ∫ a, signedDualPayoff (V c) (core c a) a p axis depth ∂μ c
  let C := sourceTraceMultiplier n B b L slice slope
  let μc := cutLaw sites rate
  have hpoint (c : CutSample sites) : dual c ≤ 4*(A*res c+C*ref c+(2+2*D*A)*term c+R*flux c) :=
    fullBox_signed_dual_average n B b top hb anchor p L slice M slope hSlice hs axis depth mean c hη hface hbudget
  have hAvg := integral_mono (μ := μc) Integrable.of_finite Integrable.of_finite hpoint
  have h1 : Integrable (fun c => A*res c) μc := Integrable.of_finite
  have h2 : Integrable (fun c => C*ref c) μc := Integrable.of_finite
  have h3 : Integrable (fun c => (2+2*D*A)*term c) μc := Integrable.of_finite
  have h4 : Integrable (fun c => R*flux c) μc := Integrable.of_finite
  have h12 : Integrable (fun c => A*res c+C*ref c) μc := h1.add h2
  have h123 : Integrable (fun c => A*res c+C*ref c+(2+2*D*A)*term c) μc := h12.add h3
  rw [integral_const_mul,integral_add h123 h4,integral_add h12 h3,integral_add h1 h2] at hAvg
  simp only [integral_const_mul] at hAvg
  have hnorm := div_le_div_of_nonneg_right hAvg (mul_nonneg hp.le (Nat.cast_nonneg sites.card))
  change (∫ c, dual c ∂μc)/(p*sites.card) ≤
    4*(A*((∫ c, res c ∂μc)/(p*sites.card))+C*((∫ c, ref c ∂μc)/(p*sites.card))+
      (2+2*D*A)*((∫ c, term c ∂μc)/(p*sites.card))+R*((∫ c, flux c ∂μc)/(p*sites.card)))
  simpa only [add_div,mul_div_assoc] using hnorm

end
end LorentzMirror.Affine.Raw
