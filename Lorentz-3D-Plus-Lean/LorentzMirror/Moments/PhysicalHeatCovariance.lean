import LorentzMirror.Moments.HeatGradient
import LorentzMirror.Affine.ActualUnsignedGrounded
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators Matrix

namespace LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] [DecidableEq I]
variable (G : DirectedNetwork I T E)

/-- The covariance majorant on one physical interior vertex, including
both endpoints of every loop and omitting terminal incidences. -/
noncomputable def incidenceVariance (C : ℝ) (a : E → ℝ) (i : I) : ℝ :=
  2 * C * G.incidence (fun e => (a e)^2) i

/-- From the checked signed covariance to a diagonal majorant for
the forcing on the actual grounded vertices. -/
theorem incidence_covariance_diagonal {Ω : Type*} [Fintype Ω]
    (mass : Ω → ℝ) (sign : Ω → E → ℝ) (a : E → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hcov : ∀ w : E → ℝ,
      (∑ z, mass z * (∑ e, w e * sign z e)^2) ≤ C * ∑ e, (w e)^2)
    (v : I → ℝ) :
    (∑ z, mass z * (∑ i, v i * G.incidence (fun e => a e * sign z e) i)^2) ≤
      ∑ i, G.incidenceVariance C a i * (v i)^2 := by
  let k (e : E) := zeroExtend v (G.tail e) + zeroExtend v (G.head e)
  have hrew (z : Ω) : (∑ i, v i * G.incidence (fun e => a e * sign z e) i) =
      ∑ e, (a e * k e) * sign z e := by
    simp only [incidence, mul_add, Finset.sum_add_distrib, G.sum_mul_outFlux, G.sum_mul_inFlux]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by dsimp [k]; ring
  let v₂ := fun i => (v i)^2
  have he (w : I ⊕ T) : zeroExtend v₂ w = (zeroExtend v w)^2 := by cases w <;> simp [v₂]
  simp_rw [hrew]
  refine (hcov (fun e => a e * k e)).trans ?_
  calc
    _ ≤ C * ∑ e, 2 * ((zeroExtend v (G.tail e))^2 + (zeroExtend v (G.head e))^2) * (a e)^2 := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply Finset.sum_le_sum
      intro e _
      rw [mul_pow, mul_comm ((a e)^2)]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      dsimp [k]
      nlinarith only [sq_nonneg (zeroExtend v (G.tail e) - zeroExtend v (G.head e))]
    _ = 2 * C * ∑ e, (zeroExtend v₂ (G.tail e) + zeroExtend v₂ (G.head e)) * (a e)^2 := by
      simp only [he, ← Finset.mul_sum, mul_assoc]
      ring
    _ = _ := by
      simp only [add_mul, Finset.sum_add_distrib, ← G.sum_mul_outFlux, ← G.sum_mul_inFlux,
        incidenceVariance, incidence]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by dsimp [v₂] <;> ring

/-- Exact fibre heat estimate, stated as an integral so that it
applies directly to the conditional fair-profile law. -/
theorem integral_groundedHeat_energy_le_of_signed_covariance
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (sign : Ω → E → ℝ) (a : E → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hcov : ∀ w : E → ℝ, (∫ z, (∑ e, w e * sign z e)^2 ∂μ) ≤ C * ∑ e, (w e)^2)
    {t : ℝ} (ht : 0 < t) :
    let forcing := fun z => G.incidence (fun e => a e * sign z e)
    (∫ z, G.energy (G.groundedHeat t *ᵥ forcing z) ∂μ) ≤
      t⁻¹ * ∑ i, G.incidenceVariance C a i * G.groundedHeat t i i := by
  intro forcing
  rw [integral_fintype Integrable.of_finite]
  apply G.groundedHeat_energy_average_le (fun z => μ.real {z}) (fun _ => measureReal_nonneg)
    forcing (G.incidenceVariance C a) ?_ ht
  apply G.incidence_covariance_diagonal _ sign a C hC
  intro w
  simpa only [integral_fintype (f := fun z => (∑ e, w e * sign z e)^2) Integrable.of_finite,
    smul_eq_mul] using hcov w

end LorentzMirror.Moments.DirectedNetwork

namespace LorentzMirror.Moments

open Retention _root_.LorentzMirror.Affine _root_.LorentzMirror.Affine.Raw DirectedNetwork CutVolume

/-- The actual positive-mass unsigned fibre uses the exact
compressed uniform posterior to bound its heat-current energy.
The coefficients are physical displacements in fixed reference
directions, and the random signs are the observed physical orientations. -/
theorem physical_unsignedFibre_heatCurrent
    (b n h : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (root ghost : Site (n+3)) (axis : Fin (n+3))
    (hroot : physicalTileGood b base h root) (hface : axisStep root ghost axis)
    {B : ℕ} [NeZero B] {V : CutVolume (n+3)} (a : VolumeFairProfile V)
    {mark : Site (n+3) → Bool}
    (X : CutVolume.PhysicalCellMeans V (profileEnvironment V.sites a.1) mark B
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
    (hpos : fairProfileLaw V.sites V.cuts p (unsignedFibre V X.core a) ≠ 0)
    (coordinate : Fin (n+3)) {t : ℝ} (ht : 0 < t) :
    let ω := profileEnvironment V.sites a.1
    let μ := cond (fairProfileLaw V.sites V.cuts p) (unsignedFibre V X.core a : Set (VolumeFairProfile V))
    let G := V.directed ω X.core O
    let jump := V.displacement ω X.core O coordinate
    let load := fun z => G.incidence (fun e => jump e * unsignedReferenceSign V X.core a O z e)
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let A : ℝ := 8 * (X.maxMarks : ℝ) * (X.maxMarks+1) +
      128 * ((n+3 : ℕ) : ℝ)^2 * X.maxMarks * (X.maxMarks+1)^3 / slope^2
    let Q : ℝ := 8 * (X.maxMarks : ℝ) +
      128 * ((n+3 : ℕ) : ℝ)^2 * X.maxMarks * (X.maxMarks+1 : ℝ)^2 / slope^2
    let C : ℝ := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2
    let M := 2 * (1 + 4 * ((2*(n+3) : ℕ) : ℝ) * A)
    η < 1 → 16 * C * (10 * Q + 20) ≤ K →
    (∫ z, G.energy (G.groundedHeat t *ᵥ load z) ∂μ) ≤
      t⁻¹ * ∑ i, G.incidenceVariance M jump i * G.groundedHeat t i i := by
  intro ω μ G jump load η A Q C M hη hbudget
  have : IsProbabilityMeasure μ := cond_isProbabilityMeasure hpos
  exact G.integral_groundedHeat_energy_le_of_signed_covariance μ
    (unsignedReferenceSign V X.core a O) jump M (by dsimp [M,A]; positivity)
    (covariance_on_actual_unsigned_fibre b n h hb base root ghost axis hroot hface a X volume
      K hK shared outer O hslope expand p hcore hpos hη hbudget) ht

end LorentzMirror.Moments
