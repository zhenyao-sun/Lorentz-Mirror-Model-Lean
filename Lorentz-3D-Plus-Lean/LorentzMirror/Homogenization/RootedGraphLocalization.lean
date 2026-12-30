import LorentzMirror.Homogenization.RootedLocalizedScore

open MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

/-- A closed condition on localized integrals passes from nested finite
observations to their generated field. -/
theorem setIntegral_mem_closed_of_prefix {Ω 𝕜 : Type*} [RCLike 𝕜] {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ : @Measure Ω m₀) [IsFiniteMeasure μ]
    (stages : ℕ → MeasurableSpace Ω) (hmon : Monotone stages) (hgen : (⨆ n, stages n) = m)
    (F : Ω → 𝕜) (hF : MemLp F 2 μ)
    {K : Set 𝕜} (hK : IsClosed K)
    (h : ∀ n C, MeasurableSet[stages n] C → (∫ s in C, F s ∂μ) ∈ K)
    (C : Set Ω) (hC : MeasurableSet[m] C) :
    (∫ s in C, F s ∂μ) ∈ K := by
  let ν := μ.trim hm
  let e := (lpMeasToLpTrimLie 𝕜 ℝ 2 μ hm).symm
  let V := hF.toLp F
  let J (v : Lp 𝕜 2 ν) : 𝕜 := ⟪(e v : Lp 𝕜 2 μ), V⟫_𝕜
  have hJ : Continuous J := (continuous_subtype_val.comp e.continuous).inner continuous_const
  have hJI (E : Set Ω) (hE : MeasurableSet[m] E) :
      J (indicatorConstLp 2 hE (measure_ne_top ν E) 1) = ∫ x in E, F x ∂μ := by
    simp only [J,e,lpMeasToLpTrimLie_symm_indicator]
    rw [L2.inner_indicatorConstLp_one]
    exact integral_congr_ae (ae_restrict_of_ae (MemLp.coeFn_toLp hF))
  letI : MeasurableSpace Ω := m
  have hD := @prefixEvents_measureDense Ω m ν _ stages hmon hgen
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have hcl := hD.indicatorConstLp_subset_closure 2 (1 : 𝕜)
  rw [← hJI C hC]
  let T : Set (Lp 𝕜 2 ν) := {indicatorConstLp 2 (hD.measurable E hE) hν (1 : 𝕜) |
    (E : Set Ω) (hE : E ∈ prefixEvents stages) (hν : ν E ≠ ∞)}
  have hsub : T ⊆ J ⁻¹' K := by
    rintro _ ⟨E,hE,hν,rfl⟩
    obtain ⟨n, hn⟩ := hE
    change J (indicatorConstLp 2 _ hν 1) ∈ K
    rw [hJI]
    exact h n E hn
  exact closure_minimal hsub (hK.preimage hJ) (hcl ⟨C,hC,measure_ne_top ν C,rfl⟩)

private theorem setIntegral_nonpos_of_prefix {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ : @Measure Ω m₀) [IsFiniteMeasure μ]
    (stages : ℕ → MeasurableSpace Ω) (hmon : Monotone stages) (hgen : (⨆ n, stages n) = m)
    (F : Ω → ℝ) (hF : MemLp F 2 μ)
    (h : ∀ n C, MeasurableSet[stages n] C → (∫ s in C, F s ∂μ) ≤ 0)
    (C : Set Ω) (hC : MeasurableSet[m] C) :
    (∫ s in C, F s ∂μ) ≤ 0 :=
  setIntegral_mem_closed_of_prefix hm μ stages hmon hgen F hF isClosed_Iic h C hC

variable {d b B : ℕ} [NeZero b] [NeZero B]
variable (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)

local instance localizedReadoutMeasurableSpace : MeasurableSpace (Option (ℕ × State d)) := ⊤
local instance localizedDartOptionMeasurableSpace : MeasurableSpace (Option (PhysicalDart d)) := ⊤
local instance localizedReportMeasurableSpace : MeasurableSpace (RootedGraphReadout d) := ⊤
local instance localizedListMeasurableSpace {X : Type*} : MeasurableSpace (List X) := ⊤
local instance localizedListMeasurableSingleton {X : Type*} : MeasurableSingletonClass (List X) := ⟨fun _ => trivial⟩

theorem measurable_rootedAssignedPayoff (f : State d → ℂ) (a : State d) :
    Measurable (rootedAssignedPayoff (b := b) f a) := by
  apply (measurable_of_countable (fun o : Option (ℕ × State d) =>
    (o.map (f ∘ Prod.snd)).getD 0)).comp
  exact (measurable_infiniteTerminalReadout (reverseState a)).comp
    ((measurable_sampleMatching.comp measurable_fst).prodMk (measurable_sampleCut.comp measurable_fst))

theorem rootedAssignedPayoff_norm_le (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ q, ‖f q‖ ≤ R) (a : State d) (s : RootedSignedSample b d) :
    ‖rootedAssignedPayoff f a s‖ ≤ R := by
  unfold rootedAssignedPayoff
  cases terminalReadout _ _ _ <;> simp [hf,hR]

theorem reportedWalkMean_norm_le (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ q, ‖f q‖ ≤ R) (a : State d) (r : RootedGraphReport d) :
    ‖reportedWalkMean a f r‖ ≤ R := by
  unfold reportedWalkMean
  simpa using norm_integral_le_of_norm_le_const (μ := walkCoinLaw d)
    (ae_of_all _ fun tape => chartExitPayoff_norm_le (reportedWalkChart r) (reportedSourceHead r a) f hR hf tape)

theorem measurable_rootedPrefixTest (a : State d) (n : ℕ)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ) :
    Measurable (fun s : RootedSignedSample b d =>
      let z := rootedPrefixObservation (B := B) lineCap trailCap incompleteCap expansion rank a n s
      g z.1 z.2) := by
  have hG := measurable_rootedGraphCylinder (B := B) (b := b)
    lineCap trailCap incompleteCap expansion rank (rootedPrefixPorts rank n)
  have hP (js : List ℕ) : Measurable (fun s : RootedSignedSample b d =>
      js.map (rootedAssignedTrace (B := B) lineCap trailCap incompleteCap expansion s a)) := by
    induction js with
    | nil => exact measurable_const
    | cons j js ih =>
      exact (measurable_of_countable (fun u : Option (PhysicalDart d) × List (Option (PhysicalDart d)) =>
        u.1 :: u.2)).comp
        ((measurable_rootedAssignedTrace (B := B) lineCap trailCap incompleteCap expansion a j).prodMk ih)
  exact (measurable_of_countable (fun z : List (RootedGraphReadout d) × List (Option (PhysicalDart d)) =>
    g z.1 z.2)).comp (hG.prodMk (hP _))

set_option maxHeartbeats 420000 in
/-- The finite-prefix test bound holds on every event of the generated
physical graph report, with the source-gate localization. -/
theorem rootedProjectedScore_integral_on_graph (hr : Function.Injective rank)
    (a other : State d) (hne : a ≠ other)
    (f : State d → ℂ) (n : ℕ) (C : Set (RootedSignedSample b d))
    (hC : MeasurableSet[rootedGraphSigma (B := B) lineCap trailCap incompleteCap expansion rank] C)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ q, ‖f q‖ ≤ R) (hg : ∀ c path, ‖g c path‖ ≤ R)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    let G := {s : RootedSignedSample b d |
      rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank other s}
    let F (s : RootedSignedSample b d) :=
      let r := rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s
      let z := rootedPrefixObservation (B := B) lineCap trailCap incompleteCap expansion rank a n s
      exitScore (rootedAssignedPayoff f a s) (rootedAssignedPayoff f other s) (g z.1 z.2)
        (reportedWalkMean a f r) (reportedWalkMean other f r)
    (∫ s in C ∩ G, F s ∂rootedSignedLaw b d p rate) ≤ 0 := by
  intro G F
  let μ := rootedSignedLaw b d p rate
  have hLe := rootedGraphSigma_le (B := B) (b := b) lineCap trailCap incompleteCap expansion rank
  letI : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  letI : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw; infer_instance
  have hG : MeasurableSet G := hLe _ (measurableSet_rootedTwoSourceGate
    (B := B) lineCap trailCap incompleteCap expansion rank a other)
  have hF : Measurable F := by
    have hA := measurable_rootedAssignedPayoff (b := b) f a
    have hB := measurable_rootedAssignedPayoff (b := b) f other
    have hR := measurable_rootedGraphReport (B := B) (b := b) lineCap trailCap incompleteCap expansion rank
    have hw₁ := (measurable_reportedWalkMean a f).comp hR
    have hw₂ := (measurable_reportedWalkMean other f).comp hR
    have hg₀ := measurable_rootedPrefixTest (B := B) (b := b)
      lineCap trailCap incompleteCap expansion rank a n g
    have hex : Measurable (fun z : ℂ × ℂ × ℂ × ℂ × ℂ =>
        exitScore z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
      apply Continuous.measurable
      unfold exitScore payoffPair
      fun_prop
    let W : RootedSignedSample b d → ℂ × ℂ × ℂ × ℂ × ℂ := fun s =>
      (rootedAssignedPayoff f a s, rootedAssignedPayoff f other s,
        (let z := rootedPrefixObservation (B := B) lineCap trailCap incompleteCap expansion rank a n s
         g z.1 z.2),
        reportedWalkMean a f (rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s),
        reportedWalkMean other f (rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s))
    have hW : Measurable W := hA.prodMk (hB.prodMk (hg₀.prodMk (hw₁.prodMk hw₂)))
    change Measurable ((fun z : ℂ × ℂ × ℂ × ℂ × ℂ =>
        exitScore z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) ∘ W)
    exact hex.comp hW
  have hBound (s : RootedSignedSample b d) : ‖F s‖ ≤ 7 * R^2 := by
    rw [Real.norm_eq_abs]
    exact exitScore_abs_le (rootedAssignedPayoff_norm_le f hR hf a s)
      (rootedAssignedPayoff_norm_le f hR hf other s) (hg _ _)
      (reportedWalkMean_norm_le f hR hf a _) (reportedWalkMean_norm_le f hR hf other _)
  have hIF : MemLp F 2 μ := MemLp.of_bound hF.aestronglyMeasurable (7 * R^2) (ae_of_all _ hBound)
  rw [← setIntegral_indicator hG]
  apply setIntegral_nonpos_of_prefix hLe μ
    (rootedGraphCoordinates (B := B) lineCap trailCap incompleteCap expansion rank)
    (monotone_rootedGraphCoordinates lineCap trailCap incompleteCap expansion rank)
    (iSup_rootedGraphCoordinates lineCap trailCap incompleteCap expansion rank)
    (G.indicator F) (hIF.indicator hG.nullMeasurableSet) _ C hC
  intro k E hE
  rw [setIntegral_indicator hG]
  exact rootedProjectedScore_integral_on_prefix (B := B) lineCap trailCap incompleteCap expansion rank
    hr a other hne f k n E hE g hR hf hg hb p rate hpos

end LorentzMirror.Homogenization
