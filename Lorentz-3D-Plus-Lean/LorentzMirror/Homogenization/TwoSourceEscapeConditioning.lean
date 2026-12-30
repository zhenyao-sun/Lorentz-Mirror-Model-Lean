import LorentzMirror.Homogenization.RareRoot.TerminalPredictionCovariance
import LorentzMirror.Homogenization.RareRoot.GraphSources
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace unitInterval ENNReal

namespace LorentzMirror.Homogenization

variable {Ω E : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem integral_prediction_inner_eq (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    (μ : Measure[m₀] Ω) [IsFiniteMeasure μ]
    (X ψ : Ω → E) (hX : Integrable X μ) (hψ : StronglyMeasurable[m] ψ)
    (hpair : Integrable (fun z => ⟪ψ z,X z⟫_ℝ) μ) :
    (∫ z, ⟪ψ z,μ[X | m] z⟫_ℝ ∂μ) = ∫ z, ⟪ψ z,X z⟫_ℝ ∂μ := by
  letI : MeasurableSpace Ω := m₀
  have he := condExp_bilin_of_aestronglyMeasurable_left (m := m) (innerSL ℝ)
    hψ.aestronglyMeasurable hpair hX
  have hi := integral_congr_ae he
  exact hi.symm.trans (integral_condExp (m₀ := m₀) (μ := μ) (f := fun z => ⟪ψ z,X z⟫_ℝ) hm)

private theorem integrable_bounded_inner (ρ : Measure[m₀] Ω) [IsFiniteMeasure ρ]
    (ψ Y : Ω → E) (hψ : AEStronglyMeasurable ψ ρ) (hY : AEStronglyMeasurable Y ρ)
    (hψb : ∀ z, ‖ψ z‖ ≤ 1) (hy : ∀ᵐ z ∂ρ, ‖Y z‖ ≤ 1) :
    Integrable (fun z => ⟪ψ z,Y z⟫_ℝ) ρ := by
  apply Integrable.of_bound (hψ.inner hY) 1
  filter_upwards [hy] with z hz
  exact (norm_inner_le_norm _ _).trans (mul_le_one₀ (hψb z) (norm_nonneg _) hz)

/-- Restricting the double-source law to escaping roots changes the
bounded conditional predictor in L¹ by at most twice the removed
mass, before normalization. The escape event need not belong to the
conditioning field. -/
theorem integral_condExp_restrict_sub_norm_le (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] (A : Set Ω) (hA : MeasurableSet[m₀] A)
    (X : Ω → E) (hX : @AEStronglyMeasurable Ω E _ m₀ m₀ X μ)
    (hb : ∀ᵐ z ∂μ, ‖X z‖ ≤ 1) :
    (∫ z, ‖(μ.restrict A)[X | m] z - μ[X | m] z‖ ∂μ.restrict A) ≤
      2 * μ.real Aᶜ := by
  letI : MeasurableSpace Ω := m₀
  let ν := μ.restrict A
  let u := μ[X | m]
  let v := ν[X | m]
  let ψ z := ‖v z - u z‖⁻¹ • (v z - u z)
  have hμ : Integrable X μ := Integrable.of_bound hX 1 hb
  have hν : Integrable X ν := hμ.restrict
  have hu : ∀ᵐ z ∂μ, ‖u z‖ ≤ 1 := ae_bdd_norm_condExp_of_ae_bdd_norm (m := m) hb
  have hψ : StronglyMeasurable[m] ψ := by
    have h : StronglyMeasurable[m] (fun z => v z-u z) :=
      (stronglyMeasurable_condExp (μ := ν) (f := X) (m := m)).sub
        (stronglyMeasurable_condExp (μ := μ) (f := X) (m := m))
    exact h.norm.inv₀.smul h
  have hψb z : ‖ψ z‖ ≤ 1 := by
    by_cases k : ‖v z-u z‖ = 0
    · simp [ψ,k]
    · dsimp only [ψ]
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ k]
  let B (Y : Ω → E) (z : Ω) := ⟪ψ z,Y z⟫_ℝ
  have hψ' : StronglyMeasurable[m₀] ψ := hψ.mono hm
  have hBX : Integrable (B X) μ := integrable_bounded_inner μ ψ X hψ'.aestronglyMeasurable hX hψb hb
  have hBu : Integrable (B u) μ := integrable_bounded_inner μ ψ u hψ'.aestronglyMeasurable
    ((stronglyMeasurable_condExp (μ := μ) (f := X) (m := m)).mono hm).aestronglyMeasurable hψb hu
  have hBv : Integrable (B v) ν := integrable_bounded_inner ν ψ v hψ'.aestronglyMeasurable
    ((stronglyMeasurable_condExp (μ := ν) (f := X) (m := m)).mono hm).aestronglyMeasurable hψb
    (ae_bdd_norm_condExp_of_ae_bdd_norm (m := m) (ae_restrict_of_ae hb))
  have huX := integral_prediction_inner_eq m hm μ X ψ hμ hψ hBX
  have hvX := integral_prediction_inner_eq m hm ν X ψ hν hψ hBX.restrict
  have hp z : ‖v z-u z‖ = B v z - B u z := by
    rw [show B v z-B u z = ⟪ψ z,v z-u z⟫_ℝ by simp [B,inner_sub_right]]
    dsimp only [ψ]
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    by_cases k : ‖v z-u z‖ = 0
    · simp [k]
    · rw [pow_two,← mul_assoc,inv_mul_cancel₀ k,one_mul]
  have hμA := integral_add_compl hA (hBu.sub hBX)
  simp only [Pi.sub_apply] at hμA
  have hs : ∫ z, (B u z-B X z) ∂μ = 0 := by
    rw [integral_sub hBu hBX]
    exact sub_eq_zero.mpr huX
  have hl : (∫ z, ‖v z-u z‖ ∂ν) = ∫ z in Aᶜ, B u z-B X z ∂μ := by
    simp_rw [hp]
    rw [integral_sub hBv hBu.restrict]
    change (∫ z, B v z ∂ν) = (∫ z, B X z ∂ν) at hvX
    rw [hvX,← integral_sub hBX.restrict hBu.restrict]
    have hne : (fun z => B X z-B u z) = -(fun z => B u z-B X z) := by
      funext z
      simp
    rw [hne,integral_neg']
    change - (∫ z in A, B u z-B X z ∂μ) = _
    linarith
  rw [hl]
  calc
    _ ≤ ∫ _ in Aᶜ, (2 : ℝ) ∂μ := by
      apply integral_mono_ae (hBu.sub hBX).restrict (integrable_const _)
      filter_upwards [ae_restrict_of_ae hu,ae_restrict_of_ae hb] with z huz hXz
      have h1 := (norm_inner_le_norm (𝕜 := ℝ) (ψ z) (u z)).trans
        (mul_le_one₀ (hψb z) (norm_nonneg _) huz)
      have h2 := (norm_inner_le_norm (𝕜 := ℝ) (ψ z) (X z)).trans
        (mul_le_one₀ (hψb z) (norm_nonneg _) hXz)
      simp only [Real.norm_eq_abs,abs_le] at h1 h2
      change ⟪ψ z,u z⟫_ℝ - ⟪ψ z,X z⟫_ℝ ≤ 2
      linarith
    _ = _ := by simp [setIntegral_const,smul_eq_mul,mul_comm]

set_option maxHeartbeats 650000 in
/-- The exact two-source variance observation specialized to the
original physical payoff and integrated before escape conditioning. -/
theorem physicalTwoSourcePrediction_integral_le {b d B : ℕ} [NeZero b] [NeZero B]
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (a other : State d) (hne : a ≠ other) (f : State d → ℂ) (hf : ∀ q, ‖f q‖ ≤ 1)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    let μ := (rootedSignedLaw b d p rate).restrict
      {s | rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank other s}
    let H := rootedHierarchicalGraphSigma (B := B) (b := b) L M K slope rank
    let P := H ⊔ rootedPathSigma (B := B) L M K slope a
    let u (q : State d) (s : RootedSignedSample b d) := reportedWalkMean q f
      (rootedGraphReport (B := B) L M K slope rank s)
    let Y (q : State d) := rootedAssignedPayoff (b := b) f q
    (∫ s, ‖μ[Y other | P] s - u other s‖^2 ∂μ) ≤
      ∫ s, payoffPair (u other s) (u a s) - payoffPair (Y other s) (Y a s) ∂μ := by
  intro μ H P u Y
  let Ω := RootedSignedSample b d
  letI : MeasurableSpace Ω := Prod.instMeasurableSpace
  let ν := rootedSignedLaw b d p rate
  letI : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  letI : IsProbabilityMeasure ν := by unfold ν rootedSignedLaw; infer_instance
  letI : IsFiniteMeasure μ := by dsimp only [μ]; infer_instance
  have hH : H ≤ (inferInstance : MeasurableSpace Ω) :=
    rootedHierarchicalGraphSigma_le (B := B) (b := b) L M K slope rank
  have hP : P ≤ (inferInstance : MeasurableSpace Ω) :=
    sup_le hH (rootedPathSigma_le (B := B) (b := b) L M K slope a)
  have hm (q : State d) : Measurable[H] (u q) :=
    (measurable_rootedGraphWalkMean (B := B) (b := b) L M K slope rank q f).mono le_sup_right le_rfl
  have hu (q : State d) : MemLp (u q) 2 μ :=
    MemLp.of_bound ((hm q).mono hH le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun s => reportedWalkMean_norm_le f zero_le_one hf q _)
  have hY (q : State d) : MemLp (Y q) 2 μ :=
    MemLp.of_bound (measurable_rootedAssignedPayoff f q).aestronglyMeasurable 1
      (ae_of_all _ fun s => rootedAssignedPayoff_norm_le f zero_le_one hf q s)
  have hU := (hY other).sub (hu other)
  have hZ := hU.condExp (m := P) one_le_two
  let err (s : Ω) := ‖μ[Y other - u other | P] s‖^2
  let rhs (s : Ω) := payoffPair (u other s) (u a s) - payoffPair (Y other s) (Y a s)
  have herr : Integrable err μ :=
    (memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).mp hZ
  have hrhs : Integrable rhs μ := (integrable_payoffPair (hu other) (hu a)).sub
    (integrable_payoffPair (hY other) (hY a))
  have hp := condExp_sub ((hY other).integrable one_le_two) ((hu other).integrable one_le_two) P
  have hUmean := condExp_of_stronglyMeasurable hP
    ((hm other).mono (show H ≤ P from le_sup_left) le_rfl).stronglyMeasurable ((hu other).integrable one_le_two)
  have heq : (fun s => ‖μ[Y other | P] s - u other s‖^2) =ᵐ[μ] err := by
    filter_upwards [hp] with s hs
    dsimp only [err]
    rw [hs]
    simp only [Pi.sub_apply,hUmean]
  have hv := rootedHierarchicalConditionalVariance_le (B := B) L M K slope rank hr
    a other hne f zero_le_one hf hb p rate hpos
  rw [integral_congr_ae heq,← integral_condExp (f := err) hH,← integral_condExp (f := rhs) hH]
  exact integral_mono_ae integrable_condExp integrable_condExp hv

/-- The mass discarded by conditioning the actual rooted signed
two-source experiment on escape. It is the exact returning-circuit
term in physical coordinates, with both fair signs included. -/
theorem rootedGraphDoubleSource_returning_mass_real {b d : ℕ} [NeZero b]
    (rank : State d → ℕ) (hr : Function.Injective rank) (a : State d)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) :
    ((rootedSignedLaw b d p rate).restrict
      {s | rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank (reverseState a) s}).real
      {s | ¬ Nonreturning (sampleMatching s.1) a} =
      (rate : ℝ)/4 * ∫ ω, 1 - (1 - (rate : ℝ))^(circuitLength a ω - 1)
        ∂((environmentLaw d p).restrict {ω | ¬Nonreturning ω a}) := by
  let T : Set (CutSampleSpace d) := {z | ¬ Nonreturning z.1 a}
  let A : Set (RootedSignedSample b d) := {s | ¬ Nonreturning (sampleMatching s.1) a}
  let G : Set (RootedSignedSample b d) :=
    {s | rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank (reverseState a) s}
  let ν := rootedSignedLaw b d p rate
  have hT : MeasurableSet T := measurable_fst (measurableSet_nonreturning a).compl
  have hA : MeasurableSet A := (measurable_sampleMatching.comp measurable_fst)
    (measurableSet_nonreturning a).compl
  have hG := rootedDoubleSource_iff_graphSources_ae (b := b) p rate hpos rank hr a boxes hex
  have he : A ∩ G =ᵐ[ν]
      rootedDoubleSourceProjection ⁻¹' (doubleSourceEvent a rank ∩ Prod.fst ⁻¹' T) := by
    filter_upwards [hG] with s hs
    apply propext
    change ((s ∈ A ∧ s ∈ G) ↔ (rootedDoubleSourceProjection s ∈ doubleSourceEvent a rank ∧ s ∈ A))
    exact and_comm.trans (and_congr_left' hs.symm)
  change (ν.restrict G).real A = _
  rw [Measure.real,Measure.restrict_apply hA,measure_congr he,
    (rootedDoubleSourceProjection_preserves (b := b) p rate).measure_preimage
      ((measurableSet_doubleSourceEvent a rank).inter (measurable_fst hT)).nullMeasurableSet]
  rw [doubleSourceEvent_geometry_mass p rate hpos a rank T hT,ENNReal.toReal_mul]
  change ((((2 : ℝ≥0∞)⁻¹)^2).toReal) *
    (cutSampleLaw d p rate).real (separatedRootEvent a ∩ T) = _
  rw [returning_separatedRoot_real]
  norm_num [ENNReal.toReal_pow,ENNReal.toReal_inv]
  ring

/-- The returning-circuit contribution to the predictor perturbation
under the actual graph two-source law. This applies to both the graph
field and its enlargement by the whole past source path. -/
theorem rootedTwoSource_escape_prediction_gap_le {b d : ℕ} [NeZero b]
    (rank : State d → ℕ) (hr : Function.Injective rank) (a : State d)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (m : MeasurableSpace (RootedSignedSample b d))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (RootedSignedSample b d)))
    (X : RootedSignedSample b d → ℂ) (hx : @Measurable (RootedSignedSample b d) ℂ Prod.instMeasurableSpace _ X) (hb : ∀ z, ‖X z‖ ≤ 1) :
    let μ := (rootedSignedLaw b d p rate).restrict
      {s | rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank (reverseState a) s}
    let A : Set (RootedSignedSample b d) := {s | Nonreturning (sampleMatching s.1) a}
    let ν := μ.restrict A
    (∫ z, ‖ν[X | m] z - μ[X | m] z‖ ∂ν) ≤
      (rate : ℝ)/2 * ∫ ω, 1 - (1 - (rate : ℝ))^(circuitLength a ω - 1)
        ∂((environmentLaw d p).restrict {ω | ¬Nonreturning ω a}) := by
  intro μ A ν
  letI : MeasurableSpace (RootedSignedSample b d) := Prod.instMeasurableSpace
  have hA : MeasurableSet A := (measurable_sampleMatching.comp measurable_fst)
    (measurableSet_nonreturning a)
  letI : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  letI : IsProbabilityMeasure (rootedSignedLaw b d p rate) := by unfold rootedSignedLaw; infer_instance
  letI : IsFiniteMeasure μ := by dsimp only [μ]; infer_instance
  have he := @integral_condExp_restrict_sub_norm_le _ ℂ Prod.instMeasurableSpace _ _ _ m hm μ _ A hA X hx.aestronglyMeasurable
    (Eventually.of_forall hb)
  refine he.trans ?_
  have hreturn := rootedGraphDoubleSource_returning_mass_real (b := b) rank hr a p rate hpos boxes hex
  change μ.real Aᶜ = _ at hreturn
  rw [hreturn]
  ring_nf
  exact le_rfl

end LorentzMirror.Homogenization
