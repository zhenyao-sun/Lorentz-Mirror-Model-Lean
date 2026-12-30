import LorentzMirror.Homogenization.TerminalMassPalmTransfer

open MeasureTheory Filter
open scoped Classical BigOperators Topology unitInterval NNReal

namespace LorentzMirror.Homogenization
open Moments Retention
noncomputable section
variable {d b : ℕ} [NeZero b]

/-- The empirical and continuum pairings of the same realized field. -/
def terminalMassFieldPairing (ε : ℝ) (l u : Space d) (rank : State d → ℕ)
    (φ : Space d → ℂ) (f : Space d → ℂ)
    (M : RootedSignedSample b d → Space d → ℂ) (s : RootedSignedSample b d) : ℂ :=
  terminalMassPairing ε l u rank (rootedDoubleSourceProjection s) (fun x => φ x * (f x - M s x))

def terminalMassContinuumFieldPairing (p : ℝ) (v : Port d) (l u : Space d)
    (φ : Space d → ℂ) (f : Space d → ℂ)
    (M : RootedSignedSample b d → Space d → ℂ) (s : RootedSignedSample b d) : ℂ :=
  ((d : ℝ) * terminalEscapeDensity p v) • ∫ x in terminalMassBox l u, φ x * (f x - M s x)

private theorem terminalMass_weighted_difference_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (A B L Z : Ω → ℂ) (hZ : ∀ s, ‖Z s‖ ≤ 1)
    (hAB : Integrable (fun s => ‖A s-B s‖) μ) (hBL : Integrable (fun s => ‖B s-L s‖) μ) :
    ‖∫ s, Z s * (A s-L s) ∂μ‖ ≤ (∫ s, ‖A s-B s‖ ∂μ) + ∫ s, ‖B s-L s‖ ∂μ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_add hAB hBL]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hAB.add hBL)
  exact ae_of_all _ fun s => by
    change ‖Z s * (A s-L s)‖ ≤ ‖A s-B s‖ + ‖B s-L s‖
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hZ s)).trans (by
      rw [show A s-L s = (A s-B s)+(B s-L s) by abel]
      exact norm_add_le _ _)

/-- At a fixed physical averaging radius, the actual double-source
harmonic term differs from the Lebesgue pairing by the normalized
original Palm error plus a same-law empirical term tending to zero.
The multiplier may depend on the entire rooted signed sample. -/
theorem rootedDoubleSourceBoxMass_continuum_pairing
    (hd : 2 < d) (p : ℝ) (v : Port d)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hle : ∀ k, ε k ≤ 1)
    (hlim : Tendsto ε atTop (𝓝 0)) (mesh : ℕ → ℝ) (hmesh : ∀ k, 0 < mesh k)
    (hmeshlim : Tendsto mesh atTop (𝓝 0)) (δ : ℝ) (hδ : 0 < δ)
    (l u : Space d) (hlu : ∀ j, l j < u j) (rank : State d → ℕ)
    (U : ℕ → RootedSignedSample b d → Site d → ℂ) (hU : ∀ k s q, ‖U k s q‖ ≤ 1)
    (φ : Space d → ℝ) (f : Space d → ℂ) {Cφ Cf : ℝ≥0}
    (hφ : LipschitzWith Cφ fun x => (φ x : ℂ)) (hf : LipschitzWith Cf f)
    (hφ₁ : ∀ x, |φ x| ≤ 1) (hf₁ : ∀ x, ‖f x‖ ≤ 1)
    (harmonic : ℕ → State d → RootedSignedSample b d → ℂ)
    (Z : ℕ → RootedSignedSample b d → ℂ) (hZ : ∀ k s, ‖Z k s‖ ≤ 1) :
    let rate k := quadraticTerminalCutRate (ε k) (hε k) (hle k)
    let μ k := rootedSignedLaw b d p (rate k)
    let P k := terminalMassMeshPoint (d := d) (ε k)
    let M k (s : RootedSignedSample b d) := terminalAnchorAverageField (U k s) (mesh k) δ
    let A k := rootedDoubleSourceBoxMass (ε k) l u rank (φ ∘ P k) (f ∘ P k) (harmonic k)
    let B k := terminalMassFieldPairing (ε k) l u rank (fun x => (φ x : ℂ)) f (M k)
    let L k := terminalMassContinuumFieldPairing p v l u (fun x => (φ x : ℂ)) f (M k)
    ∀ (hPalm : ∀ k x, x ∈ terminalMassSites (ε k) l u → ∀ i : Fin d,
      IntegrableOn (fun s => ‖harmonic k (x,(i,true)) s-M k s (P k x)‖ +
        ‖harmonic k (reverseState (x,(i,true))) s-M k s (P k x)‖)
        (terminalMassPalmGate rank (x,(i,true))) (μ k))
      (hAB : ∀ k, Integrable (fun s => ‖A k s-B k s‖) (μ k))
      (hBL : ∀ k, Integrable (fun s => ‖B k s-L k s‖) (μ k)),
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ k,
      ‖∫ s, Z k s * (A k s-L k s) ∂μ k‖ ≤
        2 * terminalBoxPalmError p (ε k) (rate k) l u rank (harmonic k) (fun x s => M k s (P k x))
          + e k := by
  intro rate μ P M A B L hPalm hAB hBL
  refine ⟨fun k => ∫ s, ‖B k s-L k s‖ ∂μ k, ?_, ?_⟩
  · exact rootedTerminalMass_anchorAverage_test hd p v ε hε hle hlim mesh hmesh hmeshlim δ hδ
      l u hlu rank U hU (fun x => (φ x : ℂ)) f hφ hf
      (fun x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hφ₁ x) hf₁
  · intro k
    refine (terminalMass_weighted_difference_le (A k) (B k) (L k) (Z k)
      (hZ k) (hAB k) (hBL k)).trans (add_le_add ?_ le_rfl)
    have h := rootedDoubleSourceBoxMass_palm_error_le hd p (ε k) (hε k) (hle k) l u rank φ hφ₁ f
        (harmonic k) (fun x s => M k s x) (hPalm k)
    dsimp only [P] at *
    rw [show (fun x s => M k s (terminalMassMeshPoint (ε k) x)) =
      (fun x s => M k s x) ∘ terminalMassMeshPoint (ε k) from rfl]
    exact h

/-- The actual continuum density multiplies the uniform cost of
switching from the smoothed anchor test to the raw spatial test. -/
theorem terminalMassContinuumFieldPairing_sub_raw_le
    (p : ℝ) (v : Port d) (l u : Space d) (φ f : Space d → ℂ)
    (hφBox : ∀ x ∉ terminalMassBox l u, φ x = 0)
    {C : ℝ≥0} (hφ : LipschitzWith C φ) (hφI : Integrable φ)
    (hf : Integrable fun x => φ x * f x)
    (R : ℝ) (hsupp : ∀ x, R < ‖x‖ → φ x = 0)
    (U : RootedSignedSample b d → Site d → ℂ) (hU : ∀ s q, ‖U s q‖ ≤ 1)
    {mesh δ : ℝ} (hm : 0 < mesh) (hδ : 0 ≤ δ) (hsmall : Real.sqrt (d : ℝ)*δ ≤ 1)
    (s : RootedSignedSample b d) :
    ‖terminalMassContinuumFieldPairing p v l u φ f
        (fun z => terminalAnchorAverageField (U z) mesh δ) s -
      terminalMassContinuumFieldPairing p v l u φ f
        (fun z => terminalAnchorField (U z) mesh) s‖ ≤
      ‖(d : ℝ) * terminalEscapeDensity p v‖ *
        (((C : ℝ) * (Real.sqrt (d : ℝ)*δ)) * volume.real (Metric.closedBall (0 : Space d) (R+1))) := by
  let A := terminalAnchorAverageField (U s) mesh δ
  let B := terminalAnchorField (U s) mesh
  have hA : Integrable (fun x => φ x * A x) := by
    simpa only [mul_comm] using hφI.bdd_mul (c := 1)
      (measurable_terminalAnchorAverageField _ _ _).aestronglyMeasurable
      (ae_of_all _ fun x => norm_terminalAnchorAverage_le _ (hU s) _ _)
  have hB : Integrable (fun x => φ x * B x) := by
    simpa only [mul_comm] using hφI.bdd_mul (c := 1)
      (measurable_terminalAnchorField _ _).aestronglyMeasurable
      (ae_of_all _ fun x => hU s (terminalAnchorIndex mesh x))
  have hc (g : Space d → ℂ) :
      (∫ x in terminalMassBox l u, φ x * (f x-g x)) = ∫ x, φ x * (f x-g x) := by
    rw [← integral_indicator (terminalMassBox_measurableSet _ _)]
    congr 1
    funext x
    by_cases hx : x ∈ terminalMassBox l u
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx,hφBox x hx,zero_mul]
  unfold terminalMassContinuumFieldPairing
  rw [hc A,hc B,← smul_sub,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp_rw [mul_sub]
  rw [integral_sub hf hA,integral_sub hf hB]
  rw [show ((∫ x, φ x*f x)-(∫ x, φ x*A x))-((∫ x, φ x*f x)-(∫ x, φ x*B x)) =
    -((∫ x, φ x*A x)-(∫ x, φ x*B x)) by abel,norm_neg]
  exact norm_integral_terminalAnchorAverageField_test_sub_le_lipschitz (U s) (hU s)
    hm hδ hsmall φ hφ hφI R hsupp

end
end LorentzMirror.Homogenization
