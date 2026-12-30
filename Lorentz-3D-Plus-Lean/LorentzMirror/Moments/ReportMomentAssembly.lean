import LorentzMirror.Moments.FullBoxCoreReport
import LorentzMirror.Moments.ReportFinalBudget

namespace LorentzMirror.Moments.PositiveMomentReport
open CutVolume DirectedNetwork LorentzMirror.Retention LorentzMirror.Homogenization
open scoped Classical BigOperators unitInterval

variable {d : ℕ} {p : ℝ} {sites : Finset (Site d)}
  {select : ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
    BoxBits (sampleVolume sites c) → Finset (Site d)}

private theorem rpow_seventeen_eighths_le_twentieth (x : ℝ) :
    |x|^(17/8 : ℝ) ≤ 1 + |x|^20 := by
  rw [← Real.rpow_natCast]
  by_cases h : |x| ≤ 1
  · exact (Real.rpow_le_rpow (abs_nonneg _) h (by norm_num)).trans
      (by rw [Real.one_rpow]; exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge h)) (by norm_num)).trans
      (le_add_of_nonneg_left zero_le_one)

/-- Combine the checked jump powers, trace and covariance envelopes with
the all-ones estimate on the original report graphs. This produces the
full finite endpoint sum at exponent 41/20. -/
theorem expectedTerminalMoment_le_of_report_heat_and_jumps
    (hd : 0 < d) (hv : 0 < sites.card) (rate : I) (hr : 0 < (rate : ℝ))
    (hmark : ∀ (c : CutSample sites) (u : FairProfile (sampleVolume sites c).sites
      (sampleVolume sites c).cuts) (x : (sampleVolume sites c).sites),
      x.val ∈ select c (fun i => (u.1 i).1) (observedActiveBits (sampleVolume sites c) u) →
        (u.1 x).1 = true)
    (A₂₀ A₄₀ T M U : ℝ) (h20 : 0 ≤ A₂₀) (h40 : 0 ≤ A₄₀) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (jump20 : ∀ j : Fin d, (∑ z : PositiveMomentReport sites p select,
      z.normalizedMass rate * ∑ e, |z.displacement j e|^20) ≤ A₂₀)
    (jump40 : ∀ j : Fin d, (∑ z : PositiveMomentReport sites p select,
      z.normalizedMass rate * ∑ e, |z.displacement j e|^40) ≤ A₄₀)
    (trace : ∀ t > (0 : ℝ), (∑ z : PositiveMomentReport sites p select,
      z.normalizedMass rate * (z.graph.groundedHeat t).trace) ≤ T * t^(-(4/3) : ℝ))
    (cov : ∀ (j : Fin d) t, 0 < t → (∑ z : PositiveMomentReport sites p select,
        z.normalizedMass rate * ∑ e, |z.heatGradient j t e|^2) ≤
      t⁻¹ * ∑ z : PositiveMomentReport sites p select, z.normalizedMass rate *
        ∑ i, z.graph.incidenceVariance M (z.displacement j) i * z.graph.groundedHeat t i i)
    (ground : (∑ z : PositiveMomentReport sites p select,
      z.normalizedMass rate * ∑ x, z.onesPotential x) ≤ U / (rate : ℝ)) :
    let B₁ := ((2 * M)^20 * (2 * (2 * (d : ℝ))^19)) * A₄₀
    let J := ((2 : ℝ)^19 * (2 * d) * (2 * (2 * (d : ℝ))^19)) * A₂₀
    let L := B₁^(1/20 : ℝ) * T^(19/20 : ℝ)
    let Y := ((4 * (d : ℝ) + J)^(8/17 : ℝ) +
      L^(143/306 : ℝ) * J^(1/306 : ℝ) / (143/135 - 1))^(17/8 : ℝ)
    let K := ((2 : ℝ)^((82/39 : ℝ)-1))^2 * 2 * ((4 * d + (4 * d + A₂₀)) + (4 * d + Y))
    let D := 4 * (d : ℝ) + 4 * (d : ℝ)^2 * U
    let C := (d : ℝ) * (2 : ℝ)^((41/20 : ℝ)-1) *
      ((4 * d + K) + traversalConstant * D^(1/40 : ℝ) * K^(39/40 : ℝ))
    expectedTerminalMoment sites (41/20) p rate ≤
      (d : ℝ)^(1/40 : ℝ) * (C * sites.card * (rate : ℝ)^(-(1/40) : ℝ)) := by
  intro B₁ J L Y K D C
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hlow (j : Fin d) (t : ℝ) (ht : 1 < t) :
      (∑ z : PositiveMomentReport sites p select, z.normalizedMass rate *
        ∑ e, |z.heatGradient j t e|^2) ≤ L * t^(-(34/15) : ℝ) := by
    have ht' : 0 < t := zero_lt_one.trans ht
    exact normalized_heatGradient_sq_of_covariance_trace rate j hM hB₁ hT
      (normalized_incidenceVariance_twentieth_le rate hd j hM (jump40 j)) ht' (trace t ht') (cov j t ht')
  have hcurrent (j : Fin d) : (∑ z : PositiveMomentReport sites p select, z.normalizedMass rate *
      ∑ e, |z.graph.gradient (zeroExtend (z.correction j)) e|^(17/8 : ℝ)) ≤ Y :=
    normalized_correction_power_le rate hd j h20 hL (jump20 j) (hlow j)
  have hdisp (j : Fin d) : (∑ z : PositiveMomentReport sites p select, z.normalizedMass rate *
      ∑ e, |z.displacement j e|^(17/8 : ℝ)) ≤ 4 * d + A₂₀ := by
    refine le_trans ?_ (add_le_add (normalized_arrow_count_le (p := p) (selectCore := select) rate) (jump20 j))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (z.normalizedMass_nonneg rate)
    simpa [Finset.sum_add_distrib] using (Finset.sum_le_sum (s := Finset.univ) fun e _ =>
      rpow_seventeen_eighths_le_twentieth (z.displacement j e))
  apply expectedTerminalMoment_le_of_retainedReportWalkAverage sites p rate select hmark
  intro n
  exact walkAverage_le_of_normalized_graph_moments sites p rate select hv hr ground hdisp hcurrent n

end LorentzMirror.Moments.PositiveMomentReport
