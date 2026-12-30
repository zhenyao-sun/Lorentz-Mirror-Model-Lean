import LorentzMirror.Affine.AnnealedBoundary
import LorentzMirror.Affine.TrialFourthMoment
import LorentzMirror.Affine.OrderedLimit

open Filter MeasureTheory
open scoped Classical BigOperators Topology unitInterval

namespace LorentzMirror.Affine

open Moments DirectedNetwork

/-- For the actual affine trial, the terminal contribution is controlled
by the normalized fourth moment of the increments. The exterior and
cut terms both remain explicit before taking the ordered limits. -/
theorem normalized_trial_boundary_le {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (d s K : ℕ) (p : ℝ) (hp : 0 < p) (rate : I)
    (cut : Ω → CutSample (cube d s)) (hcut : μ.map cut = cutLaw (cube d s) rate)
    (ω : Ω → Environment d) (core : Ω → Finset (Site d))
    (signs : ∀ o, (sampleVolume (cube d s) (cut o)).PathSigns (ω o)) (axis : Fin d) :
    let sites := cube d s
    let V (o : Ω) := sampleVolume sites (cut o)
    let O (o : Ω) := (V o).orientationFromSigns (ω o) (core o) (signs o)
    let G (o : Ω) := (V o).directed (ω o) (core o) (O o)
    let a (o : Ω) := CutVolume.increment (V o) (ω o) (core o) (signs o) axis p
    let w (o : Ω) := (G o).fluxWeight (a o) (trial (G o) (a o) K)
    (∫ o, ∑ e ∈ (G o).boundaryEdges, (w o e)^2 ∂μ) / (p * sites.card) ≤
      (√((exteriorPortCount sites : ℝ) / sites.card + (2*d : ℕ) * (rate : ℝ)) *
        √((1/2 + 8 * (K : ℝ)^4) * ((∫ o, ∑ e, (a o e)^4 ∂μ) / (sites.card : ℝ)))) / p := by
  let sites := cube d s
  let V (o : Ω) := sampleVolume sites (cut o)
  let O (o : Ω) := (V o).orientationFromSigns (ω o) (core o) (signs o)
  let G (o : Ω) := (V o).directed (ω o) (core o) (O o)
  let a (o : Ω) := CutVolume.increment (V o) (ω o) (core o) (signs o) axis p
  let w (o : Ω) := (G o).fluxWeight (a o) (trial (G o) (a o) K)
  let C := 1/2 + 8 * (K : ℝ)^4
  have h := normalized_boundaryWeights_le μ d s p hp rate cut hcut ω core O w
  refine h.trans ?_
  apply div_le_div_of_nonneg_right _ hp.le
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← integral_const_mul]
  have hi (f : Ω → ℝ) : Integrable f μ := (SimpleFunc.ofFinite f).integrable_of_isFiniteMeasure
  apply integral_mono (hi _) (hi _)
  intro o
  have hb : (G o).Balanced := (V o).orientationFromSigns_balanced (ω o) (core o) (signs o)
  have hg := (V o).reachesGround (ω o) (core o) (O o)
  exact trial_fluxWeight_fourth_le (G o) ((G o).reachesSink_of_balanced hb hg) hb (a o) K

/-- Discarding the terminal contribution from the actual bulk trial
uses the same physical boundary density, with the fourth moment of
the corrected increments. -/
theorem normalized_bulkTrial_boundary_le {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (d s K : ℕ) (p : ℝ) (hp : 0 < p) (rate : I)
    (cut : Ω → CutSample (cube d s)) (hcut : μ.map cut = cutLaw (cube d s) rate)
    (ω : Ω → Environment d) (core : Ω → Finset (Site d))
    (signs : ∀ o, (sampleVolume (cube d s) (cut o)).PathSigns (ω o)) (axis : Fin d) :
    let sites := cube d s
    let V (o : Ω) := sampleVolume sites (cut o)
    let O (o : Ω) := (V o).orientationFromSigns (ω o) (core o) (signs o)
    let G (o : Ω) := (V o).directed (ω o) (core o) (O o)
    let a (o : Ω) := CutVolume.increment (V o) (ω o) (core o) (signs o) axis p
    let w (o : Ω) := corrected (G o) (a o) (trial (G o) (a o) K)
    (∫ o, ∑ e ∈ (G o).boundaryEdges, (w o e)^2 ∂μ) / (p * sites.card) ≤
      (√((exteriorPortCount sites : ℝ) / sites.card + (2*d : ℕ) * (rate : ℝ)) *
        √((8 + 128 * (K : ℝ)^4) * ((∫ o, ∑ e, (a o e)^4 ∂μ) / (sites.card : ℝ)))) / p := by
  let sites := cube d s
  let V (o : Ω) := sampleVolume sites (cut o)
  let O (o : Ω) := (V o).orientationFromSigns (ω o) (core o) (signs o)
  let G (o : Ω) := (V o).directed (ω o) (core o) (O o)
  let a (o : Ω) := CutVolume.increment (V o) (ω o) (core o) (signs o) axis p
  let w (o : Ω) := corrected (G o) (a o) (trial (G o) (a o) K)
  let C := 8 + 128 * (K : ℝ)^4
  have h := normalized_boundaryWeights_le μ d s p hp rate cut hcut ω core O w
  refine h.trans ?_
  apply div_le_div_of_nonneg_right _ hp.le
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← integral_const_mul]
  have hi (f : Ω → ℝ) : Integrable f μ := (SimpleFunc.ofFinite f).integrable_of_isFiniteMeasure
  apply integral_mono (hi _) (hi _)
  intro o
  have hb : (G o).Balanced := (V o).orientationFromSigns_balanced (ω o) (core o) (signs o)
  have hg := (V o).reachesGround (ω o) (core o) (O o)
  exact trial_corrected_fourth_le (G o) ((G o).reachesSink_of_balanced hb hg) hb (a o) K

/-- At fixed density and fixed fourth-moment cost, a uniform normalized increment fourth
moment suffices to discard the terminal-edge loss in the volume-then-cut
order. The volume exhaustion is arbitrary among cube side lengths going
to infinity. -/
theorem ordered_trial_boundary_zero {Λ : Type*} (cuts : Filter Λ)
    (rate : Λ → I) (hrate : Tendsto (fun rateIndex => (rate rateIndex : ℝ)) cuts (𝓝 0))
    (d : ℕ) (fourthCost : ℝ) {p H : ℝ} (hp : 0 < p)
    (side : ℕ → ℕ) (hside : Tendsto side atTop atTop)
    (loss : ℕ → Λ → ℝ)
    (hbound : ∀ n rateIndex, loss n rateIndex ≤
      (√((exteriorPortCount (cube d (side n)) : ℝ) / (cube d (side n)).card +
        (2*d : ℕ) * (rate rateIndex : ℝ)) * √(fourthCost * H)) / p) :
    OrderedUpper cuts loss 0 := by
  let C := √(fourthCost * H) / p
  have hC : 0 ≤ C := div_nonneg (Real.sqrt_nonneg _) hp.le
  have hvol := (cube_exteriorPort_fraction_tendsto_zero d).comp hside
  have hcut : Tendsto (fun rateIndex => (2*d : ℕ) * (rate rateIndex : ℝ)) cuts (𝓝 0) := by
    simpa only [mul_zero] using hrate.const_mul ((2*d : ℕ) : ℝ)
  have hη (eps : ℝ) (heps : 0 < eps) :
      0 < (eps / (C+1))^2 / 2 := by positivity
  intro eps heps
  let η := (eps / (C+1))^2 / 2
  have hv := (tendsto_order.mp hvol).2 η (hη eps heps)
  have hl := (tendsto_order.mp hcut).2 η (hη eps heps)
  filter_upwards [hl] with rateIndex hrateIndex
  filter_upwards [hv] with n hn
  have hs : √((exteriorPortCount (cube d (side n)) : ℝ) / (cube d (side n)).card +
      (2*d : ℕ) * (rate rateIndex : ℝ)) ≤ eps / (C+1) := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity,?_⟩
    change (exteriorPortCount (cube d (side n)) : ℝ) / (cube d (side n)).card < η at hn
    unfold η at hrateIndex hn
    linarith
  calc
    _ ≤ _ := hbound n rateIndex
    _ = _ * C := mul_div_assoc _ _ _
    _ ≤ (eps / (C+1)) * C := mul_le_mul_of_nonneg_right hs hC
    _ ≤ 0 + eps := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity : 0 < C+1)).2
      nlinarith

end LorentzMirror.Affine
