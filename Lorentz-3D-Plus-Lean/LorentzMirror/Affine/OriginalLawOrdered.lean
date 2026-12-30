import LorentzMirror.Affine.OriginalReportBudget

open MeasureTheory Filter Set
open scoped Classical BigOperators Topology unitInterval

namespace LorentzMirror.Affine

open Moments Retention Homogenization PositiveMomentReport

noncomputable section

/-- A uniform fourth increment bound on the original report law
removes the terminal trial loss in the claimed order. -/
theorem ordered_original_trial_boundary_zero {d : ℕ} (axis : Fin d) (K : ℕ)
    (side : ℕ → ℕ) (hside : Tendsto side atTop atTop) {p H : ℝ} (hp : 0 < p)
    (keep : ∀ n, let sites := cube d (side n)
      ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
        BoxBits (sampleVolume sites c) → Finset (Site d))
    (hfour : ∀ n (rate : I),
      (∑ z : Moments.PositiveMomentReport (cube d (side n)) p (keep n),
        z.mass rate * ∑ e, (affineIncrement z axis e)^4) / (cube d (side n)).card ≤ H) :
    let r (q : ℝ) := Set.projIcc 0 1 zero_le_one q
    OrderedUpper (𝓝[>] (0 : ℝ))
      (fun n q => annealedTrial (p := p) (selectCore := keep n) axis (r q) K -
        ∑ z : Moments.PositiveMomentReport (cube d (side n)) p (keep n),
          z.mass (r q) * reportBulkTrial z axis K) 0 := by
  intro r
  have hr : Tendsto (fun q : ℝ => (r q : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : ContinuousAt (fun q : ℝ => (r q : ℝ)) 0 := by
      change ContinuousAt (fun q : ℝ => max 0 (min 1 q)) 0
      fun_prop
    have hz : (r 0 : ℝ) = 0 := by simp [r]
    simpa only [hz] using h.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  apply ordered_trial_boundary_zero (𝓝[>] (0 : ℝ)) r hr d (8+128*(K : ℝ)^4) hp side hside
  intro n q
  have h := (original_report_bulkTrial_comparison axis (r q) K (keep n) hp).2
  have hs := Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (hfour n (r q)) (show 0 ≤ 8+128*(K : ℝ)^4 by positivity))
  exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)) hp.le)

/-- The same uniform fourth increment bound removes the terminal flux
cost in the dual estimate, with volume exhausted first. -/
theorem ordered_original_boundaryFlux_zero {d : ℕ} (axis : Fin d) (K : ℕ)
    (side : ℕ → ℕ) (hside : Tendsto side atTop atTop) {p H : ℝ} (hp : 0 < p)
    (keep : ∀ n, let sites := cube d (side n)
      ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
        BoxBits (sampleVolume sites c) → Finset (Site d))
    (hfour : ∀ n (rate : I),
      (∑ z : Moments.PositiveMomentReport (cube d (side n)) p (keep n),
        z.mass rate * ∑ e, (affineIncrement z axis e)^4) / (cube d (side n)).card ≤ H) :
    let r (q : ℝ) := Set.projIcc 0 1 zero_le_one q
    OrderedUpper (𝓝[>] (0 : ℝ))
      (fun n q => (∑ z : Moments.PositiveMomentReport (cube d (side n)) p (keep n),
        z.mass (r q) * reportBoundaryFlux z axis K) / (p * (cube d (side n)).card)) 0 := by
  intro r
  have hr : Tendsto (fun q : ℝ => (r q : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : ContinuousAt (fun q : ℝ => (r q : ℝ)) 0 := by
      change ContinuousAt (fun q : ℝ => max 0 (min 1 q)) 0
      fun_prop
    have hz : (r 0 : ℝ) = 0 := by simp [r]
    simpa only [hz] using h.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  apply ordered_trial_boundary_zero (𝓝[>] (0 : ℝ)) r hr d (1/2+8*(K : ℝ)^4) hp side hside
  intro n q
  have h := original_report_boundaryFlux_le axis (r q) K (keep n) hp
  have hs := Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (hfour n (r q)) (show 0 ≤ 1/2+8*(K : ℝ)^4 by positivity))
  exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)) hp.le)

/-- The ordered estimates need only the original-report bulk trial and
dual errors. The finite comparison entering the limit is the checked
one for the actual terminal observable, with the same variance as in
the supplied homogenization limit. -/
theorem eventually_dilute_of_original_report_estimates {d : ℕ} (hd : 3 ≤ d)
    (axis : Fin d) (B b : ℝ → ℕ) (depth : ℝ → ℕ → ℝ → ℕ)
    (keep : ∀ (p : ℝ) (n : ℕ), let sites := cube d (B p * b p ^ n)
      ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
        BoxBits (sampleVolume sites c) → Finset (Site d))
    (hmarked : ∀ p n c f a (x : (sampleVolume (cube d (B p * b p ^ n)) c).sites),
      x.val ∈ keep p n c f a → f x = true)
    {theta v : ℝ → ℝ} {C₁ C₂ D gamma : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hD : 0 ≤ D) (hg : 0 < gamma) (hg1 : gamma ≤ 1)
    (hv : ∀ᶠ p : ℝ in 𝓝[>] 0, 0 ≤ v p)
    (hescape : ∀ᶠ p : ℝ in 𝓝[>] 0, |1 - theta p| ≤ D * p)
    (hlimit : ∀ᶠ p : ℝ in 𝓝[>] 0,
      HasOrderedEnergyLimit p (B p) (b p) axis ((d : ℝ) * theta p * v p)) :
    let T (p : ℝ) (n : ℕ) (rate : ℝ) :=
      annealedTrial (p := p) (selectCore := keep p n) axis
        (Set.projIcc 0 1 zero_le_one rate) (depth p n rate)
    let Q (p : ℝ) (n : ℕ) (rate : ℝ) :=
      annealedDual (p := p) (selectCore := keep p n) axis
        (Set.projIcc 0 1 zero_le_one rate) (depth p n rate)
    (∀ᶠ p : ℝ in 𝓝[>] 0,
      OrderedUpper (𝓝[>] (0 : ℝ))
        (fun n rate => |T p n rate - (d : ℝ) * diluteVariance d|) (C₁ * p ^ (2 * gamma))) →
    (∀ᶠ p : ℝ in 𝓝[>] 0,
      OrderedUpper (𝓝[>] (0 : ℝ)) (Q p) (C₂ * p ^ (2 * gamma))) →
    ∃ K ≥ 0, ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < v p ∧ |v p - diluteVariance d| ≤ K * p ^ gamma := by
  intro T Q hT hQ
  apply eventually_dilute_of_ordered_estimates hd axis B b T Q hC₁ hC₂ hD hg hg1
    hv hescape hlimit ?_ ?_ hT hQ
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with p hp
    intro n rate
    exact annealed_trial_comparison axis (Set.projIcc 0 1 zero_le_one rate)
      (depth p n rate) hp (hmarked p n)
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with p hp
    intro n rate
    have hp' : 0 < p := hp
    unfold T annealedTrial affineEnergy
    exact div_nonneg (Finset.sum_nonneg fun z _ =>
      mul_nonneg (z.mass_nonneg _) (Finset.sum_nonneg fun e _ => sq_nonneg _)) (by positivity)

end
end LorentzMirror.Affine
