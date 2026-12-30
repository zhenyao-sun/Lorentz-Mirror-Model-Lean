import LorentzMirror.Affine.ActualUnsignedAverage
import LorentzMirror.Affine.ActualGroundedCovariance

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators

namespace LorentzMirror.Affine

open Moments Retention Raw
open _root_.LorentzMirror.Moments.CutVolume

/-- Covariance (12) on the true unsigned physical fibre, with the
grounded single-cell test at the explicit retained face-port threshold. -/
theorem covariance_on_actual_unsigned_fibre
    (b n h : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (root ghost : Site (n+3)) (axis : Fin (n+3))
    (hroot : physicalTileGood b base h root) (hface : axisStep root ghost axis)
    {B : ℕ} [NeZero B] {V : Moments.CutVolume (n+3)} (a : VolumeFairProfile V)
    {mark : Site (n+3) → Bool}
    (X : Moments.CutVolume.PhysicalCellMeans V (profileEnvironment V.sites a.1) mark B
      (physicalTileFrontier b h base {root} h))
    (volume : ∀ z ∈ V.sites, ∃ x : Site (n+3), (tileParent b)^[h] x ∈ ({root} : Finset _) ∧
      z ∈ cellSites (scaledCellCorner X.origin B x) B)
    (K : ℝ) (hK : 0 < K)
    (shared : ∀ (i j : ↥(physicalTileFrontier b h base {root} h)) a,
      j.val = GridLink.head (i.val,(a,true)) → K ≤ (X.sharedPorts i j a).card)
    (outer : ∀ (i : ↥(physicalTileFrontier b h base {root} h)) (v : Port (n+3)),
      (tileParent b)^[h] (GridLink.head (i.val,v)) ∉ ({root} : Finset _) →
      K ≤ (V.completeFacePorts (profileEnvironment V.sites a.1) (X.inside i) v.1).card)
    (O : V.Orientation (profileEnvironment V.sites a.1) X.core)
    {slope : ℝ} (hslope : 0 < slope) (expand : X.Expands slope)
    (p : ℝ) (hcore : ∀ x : V.sites, x.val ∈ X.core → fairProfileFlags V a x = true)
    (hpos : fairProfileLaw V.sites V.cuts p (unsignedFibre V X.core a) ≠ 0) :
    let μ := cond (fairProfileLaw V.sites V.cuts p) (unsignedFibre V X.core a : Set (VolumeFairProfile V))
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let A : ℝ := 8 * (X.maxMarks : ℝ) * (X.maxMarks+1) +
      128 * ((n+3 : ℕ) : ℝ)^2 * X.maxMarks * (X.maxMarks+1)^3 / slope^2
    let Q : ℝ := 8 * (X.maxMarks : ℝ) +
      128 * ((n+3 : ℕ) : ℝ)^2 * X.maxMarks * (X.maxMarks+1 : ℝ)^2 / slope^2
    let C : ℝ := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2
    η < 1 → 16 * C * (10 * Q + 20) ≤ K →
    ∀ w : V.Arrow (profileEnvironment V.sites a.1) X.core O → ℝ,
      (∫ x, (∑ e, w e * unsignedReferenceSign V X.core a O x e)^2 ∂μ) ≤
        2 * (1 + 4 * ((2*(n+3) : ℕ) : ℝ) * A) * ∑ e, (w e)^2 := by
  intro μ η A Q C hη hbudget
  letI : IsProbabilityMeasure μ := cond_isProbabilityMeasure hpos
  have hsmall : 8 * (C * ((10 * Q + 20) / K)) ≤ 1/2 := by
    rw [← mul_assoc, ← mul_div_assoc, div_le_iff₀ hK]
    linarith
  exact covariance_of_actual_grounded_cell_tests b n h hb base root ghost axis hroot hface
    X volume K hK shared outer O hslope expand μ (unsignedReferenceSign V X.core a O)
    (unsignedReferenceSign_sq V X.core a O) hη hsmall
    (fun w => actual_unsigned_first_split V X.core a p O w hcore hpos)

end LorentzMirror.Affine
