import LorentzMirror.Homogenization.SpatialSlotEnergyTransport
import LorentzMirror.Homogenization.TerminalMassPhysicalIntegrability
import LorentzMirror.Homogenization.TerminalMassPlaneWave
import LorentzMirror.Homogenization.TerminalMassWeakReadout

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal NNReal Topology unitInterval InnerProductSpace

namespace LorentzMirror.Homogenization
open Moments Retention
noncomputable section
set_option maxHeartbeats 1000000
variable {b B d : ℕ} [NeZero b] [NeZero B]

theorem terminalMassPlaneWave_midpoint (k : Space d) (ε : ℝ) (a : State d) :
    terminalMassPlaneWave k (ε • terminalMassBondMidpoint (physicalBond a)) =
      midpointFourierPayoff k ε a := by
  simp only [terminalMassPlaneWave,terminalMassBondMidpoint_eq,real_inner_smul_right,
    midpointFourierPayoff,mul_comm Complex.I]

private theorem terminalMass_weighted_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Z A D : Ω → ℂ) (hZ : Measurable Z) (hZ₁ : ∀ s, ‖Z s‖ ≤ 1)
    (hA : Integrable A μ) (hD : Integrable D μ) :
    ‖(∫ z, Z z*A z ∂μ)-(∫ z, Z z*D z ∂μ)‖ ≤ ∫ z, ‖A z-D z‖ ∂μ := by
  rw [← integral_sub (hA.bdd_mul hZ.aestronglyMeasurable (ae_of_all _ hZ₁))
    (hD.bdd_mul hZ.aestronglyMeasurable (ae_of_all _ hZ₁))]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) (hA.sub hD).norm ?_)
  exact ae_of_all _ fun z => by
    change ‖Z z*A z-Z z*D z‖ ≤ ‖A z-D z‖
    rw [← mul_sub,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hZ₁ z)

/-- All physical sign, midpoint, mass and averaging replacements,
tested against the same bounded multiplier. The Palm term in this
calculation is the ordered physical box error proved from (24). -/
theorem rootedPhysicalTerminalBoxMass_pairing_convergence
    (hd : 2 < d) (hb : 1 < b) (p : ℝ) (v : Port d) (L M K h : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ j in atTop, x ∈ boxes j)
    (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hle : ∀ j, ε j ≤ 1) (hlim : Tendsto ε atTop (𝓝 0))
    (l u : Space d) (hlu : ∀ i, l i < u i) (k : Space d) (ref : Port d)
    (φ : Space d → ℝ) {Cφ : ℝ≥0} (hφ : LipschitzWith Cφ φ)
    (hφ₁ : ∀ x, |φ x| ≤ 1) (hφBox : ∀ x ∉ terminalMassBox l u, φ x = 0)
    (R : ℝ) (hsupp : ∀ x, R < ‖x‖ → φ x = 0)
    (hφI : Integrable (fun x => (φ x : ℂ)))
    (Z : ℕ → RootedSignedSample b d → ℂ) (hZ : ∀ j, Measurable (Z j))
    (hZ₁ : ∀ j z, ‖Z j z‖ ≤ 1) :
    let rate j := quadraticTerminalCutRate (ε j) (hε j) (hle j)
    let μ j := rootedSignedLaw b d p (rate j)
    let F := terminalMassPlaneWave k
    let f j := midpointFourierPayoff k (ε j)
    let U j (a : State d) (z : RootedSignedSample b d) :=
      reportedWalkMean a (f j) (rootedGraphReport (B := B) L M K h rank z)
    let W j (z : RootedSignedSample b d) (q : Site d) :=
      spatialAnchorValue (B := B) L M K h rank (f j) ref q z
    let E j := spatialAnchorExpectation (B := B) L M K h rank (μ j) (f j) ref (ε j*(B:ℝ)) (Z j)
    let T j := rootedPhysicalTerminalBoxMass (ε j) l u rank
      (fun r => φ (ε j • terminalMassBondMidpoint r)) (fun r => F (ε j • terminalMassBondMidpoint r)) (U j)
    (∀ η > 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ j in atTop,
      terminalBoxPalmError p (ε j) (rate j) l u rank (U j)
        (fun x z => terminalAnchorAverageField (W j z) (ε j*(B:ℝ)) δ (terminalMassMeshPoint (ε j) x)) < η) →
    Tendsto (fun j =>
      (∫ z, Z j z * T j z ∂μ j) -
      ((d:ℝ)*terminalEscapeDensity p v) • ((∫ z, Z j z ∂μ j) *
        (∫ x in terminalMassBox l u, (φ x:ℂ)*F x) -
          ∫ x in terminalMassBox l u, (φ x:ℂ)*E j x)) atTop (𝓝 0) := by
  intro rate μ F f U W E T hPalm
  let P j := terminalMassMeshPoint (d := d) (ε j)
  let ψ (x : Space d) : ℂ := φ x
  let φm j (r : PhysicalBond d) := φ (ε j • terminalMassBondMidpoint r)
  let fm j (r : PhysicalBond d) := F (ε j • terminalMassBondMidpoint r)
  let D j (z : RootedSignedSample b d) :=
    ((ε j)^(d-2) : ℝ) • ∑ x ∈ terminalMassSites (ε j) l u, ∑ i : Fin d,
      rootedDoubleSourceMassSlot rank (x,(i,true)) (φm j) (fm j) (U j) z
  let B₀ j := rootedDoubleSourceBoxMass (ε j) l u rank (φ ∘ P j) (F ∘ P j) (U j)
  let C j δ := terminalMassContinuumFieldPairing p v l u ψ F
    (fun z => terminalAnchorAverageField (W j z) (ε j*(B:ℝ)) δ)
  let C₀ j := terminalMassContinuumFieldPairing p v l u ψ F
    (fun z => terminalAnchorField (W j z) (ε j*(B:ℝ)))
  have hm (j) : IsProbabilityMeasure (μ j) := by
    unfold μ rootedSignedLaw gridDigitLaw markedCutSampleLaw markedEnvironmentLaw latticeCutLaw commonSignLaw
    infer_instance
  have hfm (j : ℕ) : fm j ∘ physicalBond = f j :=
    funext fun a => terminalMassPlaneWave_midpoint k (ε j) a
  have hf₁ (x) : ‖F x‖ ≤ 1 := (norm_terminalMassPlaneWave k x).le
  have hψ₁ (x) : ‖ψ x‖ ≤ 1 := by simpa [ψ,Complex.norm_real,Real.norm_eq_abs] using hφ₁ x
  have hψ : LipschitzWith Cφ ψ := by
    change LipschitzWith Cφ ((Complex.ofReal : ℝ → ℂ) ∘ φ)
    simpa only [one_mul] using Complex.isometry_ofReal.lipschitzWith.comp hφ
  have hf := lipschitz_terminalMassPlaneWave k
  have hmε (j) : 0 < ε j*(B:ℝ) := mul_pos (hε j) (Nat.cast_pos.mpr (NeZero.pos B))
  have hmεlim : Tendsto (fun j => ε j*(B:ℝ)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hlim.mul_const (B:ℝ)
  have hU (j a) : Measurable (U j a) := (measurable_reportedWalkMean _ _).comp
    (measurable_rootedGraphReport (B := B) (b := b) L M K h rank)
  have hU₁ (j a z) : ‖U j a z‖ ≤ 1 :=
    reportedWalkMean_norm_le _ zero_le_one (fun a => (norm_midpointFourierPayoff k (ε j) a).le) a _
  have hW (j q) : Measurable fun z => W j z q :=
    measurable_spatialAnchorValue L M K h rank (f j) ref q
  have hW₁ (j z q) : ‖W j z q‖ ≤ 1 :=
    norm_spatialAnchorValue_le L M K h rank (f j) ref q
      (fun a => (norm_midpointFourierPayoff k (ε j) a).le) z
  have hTi (j) : Integrable (T j) (μ j) := by
    change Integrable (rootedPhysicalTerminalBoxMass _ l u rank (φm j) (fm j) (U j)) _
    simpa only [hfm] using rootedPhysicalTerminalBoxMass_integrable (B := B)
      L M K h p (rate j) (ε j) l u rank (φm j) (fm j) (fun r => hφ₁ _) (fun r => hf₁ _)
  have hDi (j) : Integrable (D j) (μ j) := by
    let _ := hm j
    exact rootedDoubleSourceMidpointBoxMass_integrable (μ j) p (rate j) (ε j) l u rank
      (φm j) (fm j) (fun r => hφ₁ _) (fun r => hf₁ _) (U j) (hU j) (hU₁ j)
  have hBi (j) : Integrable (B₀ j) (μ j) := by
    let _ := hm j
    exact rootedDoubleSourceBoxMass_integrable (μ j) p (rate j) (ε j) l u rank
      (φ ∘ P j) (F ∘ P j) (fun x => hφ₁ _) (fun x => hf₁ _) (U j) (hU j) (hU₁ j)
  have hCi (j δ) : Integrable (C j δ) (μ j) := by
    let _ := hm j
    exact terminalMassContinuumFieldPairing_integrable (μ j) p v l u (fun i => (hlu i).le) ψ F
      hψ.continuous.measurable hf.continuous.measurable hψ₁ hf₁ (W j) (hW j) (hW₁ j) _ _
  have hC₀i (j) : Integrable (C₀ j) (μ j) := by
    simpa only [C,C₀,terminalAnchorAverageField_zero] using hCi j 0
  let testIntegral j (A : RootedSignedSample b d → ℂ) := ∫ z, Z j z*A z ∂μ j
  let g₁ j := ∫ z, ‖T j z-D j z‖ ∂μ j
  let g₂ j := ∫ z, ‖D j z-B₀ j z‖ ∂μ j
  have hg₁ : Tendsto g₁ atTop (𝓝 0) := by
    have H := rootedPhysicalTerminalBoxMass_sub_doubleSource_L1_tendsto (B := B)
      hb hd p ε hε hle hlim l u (fun i => (hlu i).le) L M K h rank hr boxes hex
      fm (fun j r => hf₁ _) φm (fun j r => hφ₁ _)
    simpa only [hfm] using H
  have hg₂ : Tendsto g₂ atTop (𝓝 0) :=
    rootedDoubleSourceBoxMass_midpoint_sub_base_L1_tendsto hd p ε hε hle hlim l u
      (fun i => (hlu i).le) rank φ F hφ hf hφ₁ hf₁ U hU₁
  have hraw (j) : testIntegral j (C₀ j) =
      ((d:ℝ)*terminalEscapeDensity p v) • ((∫ z, Z j z ∂μ j) *
        (∫ x in terminalMassBox l u, ψ x*F x) - ∫ x in terminalMassBox l u, ψ x*E j x) := by
    let _ := hm j
    exact terminalMassContinuum_raw_eq_spatialAnchorExpectation L M K h rank (μ j) p v ref l u
      (fun i => (hlu i).le) _ (f j) (fun a => (norm_midpointFourierPayoff k (ε j) a).le)
      ψ F hψ.continuous.measurable hf.continuous.measurable hψ₁ hf₁ (Z j) (hZ j) (hZ₁ j)
  suffices hdiff : Tendsto (fun j => testIntegral j (T j)-testIntegral j (C₀ j)) atTop (𝓝 0) by
    refine hdiff.congr fun j => ?_
    rw [hraw j]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply Metric.tendsto_atTop.mpr
  intro a ha
  let D₀ := ‖(d:ℝ)*terminalEscapeDensity p v‖ *
    ((Cφ:ℝ)*Real.sqrt (d:ℝ)) * volume.real (Metric.closedBall (0 : Space d) (R+1))
  have hδs : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ Real.sqrt (d:ℝ)*δ ≤ 1 ∧ D₀*δ < a/4 := by
    have h₀ : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    have h₁ : Tendsto (fun δ : ℝ => Real.sqrt (d:ℝ)*δ) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero,id_eq] using
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0)).const_mul (Real.sqrt (d:ℝ))
    have h₂ : Tendsto (fun δ : ℝ => D₀*δ) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero,id_eq] using
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0)).const_mul D₀
    filter_upwards [h₀,h₁.eventually_lt_const zero_lt_one,h₂.eventually_lt_const (by linarith : 0 < a/4)]
      with δ h₀ h₁ h₂
    exact ⟨h₀,h₁.le,h₂⟩
  obtain ⟨δ,⟨hδ,hδ₁,hδ₂⟩,hδPalm⟩ :=
    (hδs.and (hPalm (a/16) (by linarith))).exists
  obtain ⟨e,he,hstep⟩ := rootedDoubleSourceBoxMass_continuum_pairing_of_measurable
    hd p v ε hε hle hlim (fun j => ε j*(B:ℝ)) hmε hmεlim δ hδ l u hlu rank W hW hW₁
    φ F hψ hf hφ₁ hf₁ U hU hU₁ Z hZ₁
  have hφF : Integrable fun x => ψ x*F x := by
    exact hφI.mul_bdd hf.continuous.measurable.aestronglyMeasurable (ae_of_all _ hf₁)
  have H : ∀ᶠ j in atTop, ‖testIntegral j (T j)-testIntegral j (C₀ j)‖ < a := by
    filter_upwards [hg₁.eventually_lt_const (by linarith : 0 < a/4),
      hg₂.eventually_lt_const (by linarith : 0 < a/4),
      he.eventually_lt_const (by linarith : 0 < a/8),hδPalm] with j h₁ h₂ h₃ h₄
    have hTD := terminalMass_weighted_le (Z j) (T j) (D j) (hZ j) (hZ₁ j) (hTi j) (hDi j)
    have hDB := terminalMass_weighted_le (Z j) (D j) (B₀ j) (hZ j) (hZ₁ j) (hDi j) (hBi j)
    have hBC : ‖testIntegral j (B₀ j)-testIntegral j (C j δ)‖ < a/4 := by
      have HH := hstep j
      unfold testIntegral
      rw [← integral_sub ((hBi j).bdd_mul (hZ j).aestronglyMeasurable (ae_of_all _ (hZ₁ j)))
        ((hCi j δ).bdd_mul (hZ j).aestronglyMeasurable (ae_of_all _ (hZ₁ j)))]
      simp_rw [← mul_sub]
      exact HH.trans_lt (by linarith)
    have hCC : ‖testIntegral j (C j δ)-testIntegral j (C₀ j)‖ ≤ D₀*δ := by
      let _ := hm j
      refine (terminalMass_weighted_le (Z j) (C j δ) (C₀ j) (hZ j) (hZ₁ j)
        (hCi j δ) (hC₀i j)).trans ?_
      have hbnd (z) : ‖C j δ z-C₀ j z‖ ≤ D₀*δ := by
        have H := terminalMassContinuumFieldPairing_sub_raw_le p v l u ψ F
          (fun x hx => by simp [ψ,hφBox x hx]) hψ hφI hφF R
          (fun x hx => by simp [ψ,hsupp x hx]) (W j) (hW₁ j) (hmε j) hδ.le hδ₁ z
        refine H.trans_eq ?_
        unfold D₀
        ring
      simpa using integral_mono_of_nonneg (μ := μ j) (ae_of_all _ fun _ => norm_nonneg _)
        (integrable_const (D₀*δ)) (ae_of_all _ hbnd)
    have htel := (norm_sub_le_norm_sub_add_norm_sub (testIntegral j (T j)) (testIntegral j (D j)) (testIntegral j (C₀ j))).trans
      (add_le_add hTD ((norm_sub_le_norm_sub_add_norm_sub (testIntegral j (D j)) (testIntegral j (B₀ j))
        (testIntegral j (C₀ j))).trans (add_le_add hDB
          (norm_sub_le_norm_sub_add_norm_sub (testIntegral j (B₀ j)) (testIntegral j (C j δ)) (testIntegral j (C₀ j))))))
    change ‖testIntegral j (T j)-testIntegral j (D j)‖ ≤ g₁ j at hTD
    change ‖testIntegral j (D j)-testIntegral j (B₀ j)‖ ≤ g₂ j at hDB
    linarith
  exact eventually_atTop.mp (H.mono fun j hj => by simpa [dist_eq_norm,sub_zero,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hj)

end
end LorentzMirror.Homogenization
