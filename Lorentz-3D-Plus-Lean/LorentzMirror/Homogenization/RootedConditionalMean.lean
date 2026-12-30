import LorentzMirror.Homogenization.RootedSingleMean
import LorentzMirror.Homogenization.RootedHierarchySigma
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]
variable (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)

local instance conditionalMeanListSpace {X : Type*} : MeasurableSpace (List X) := ⊤

theorem rootedHierarchicalGraphSigma_le :
    rootedHierarchicalGraphSigma (B := B) (b := b) lineCap trailCap incompleteCap expansion rank ≤
      (inferInstance : MeasurableSpace (RootedSignedSample b d)) :=
  sup_le rootedDigitSigma_le
    (rootedGraphSigma_le (B := B) lineCap trailCap incompleteCap expansion rank)

set_option maxHeartbeats 700000 in
/-- At fixed positive cut rate the expected assigned terminal payoff on
the exact hierarchy and graph field equals the stopped uniform walk.
The measure is restricted to the genuine named cut source. -/
theorem rootedConditionalMean_eq_reportedWalkMean (hr : Function.Injective rank)
    (a : State d) (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ q, ‖f q‖ ≤ R)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    let μ := (rootedSignedLaw b d p rate).restrict {s | rootedOutgoingCutSource rank a s}
    let H := rootedHierarchicalGraphSigma (B := B) (b := b) lineCap trailCap incompleteCap expansion rank
    μ[rootedAssignedPayoff (b := b) f a | H] =ᵐ[μ] fun s =>
      reportedWalkMean a f (rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s) := by
  intro μ H
  letI : MeasurableSpace (RootedSignedSample b d) := Prod.instMeasurableSpace
  let ν := rootedSignedLaw b d p rate
  let G : Set (RootedSignedSample b d) := {s | rootedOutgoingCutSource rank a s}
  let Y := rootedAssignedPayoff (b := b) f a
  let W (s : RootedSignedSample b d) := reportedWalkMean a f
    (rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s)
  let U := rootedSourceResidual (B := B) (b := b) lineCap trailCap incompleteCap expansion rank a f
  letI : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  letI : IsProbabilityMeasure ν := by unfold ν rootedSignedLaw; infer_instance
  letI : IsFiniteMeasure μ := by
    change IsFiniteMeasure (ν.restrict G)
    exact isFiniteMeasure_restrict.mpr (measure_ne_top ν G)
  have hH := rootedHierarchicalGraphSigma_le (B := B) (b := b) lineCap trailCap incompleteCap expansion rank
  have hG : MeasurableSet G := (rootedGraphSigma_le (B := B) lineCap trailCap incompleteCap expansion rank) _
    (measurableSet_rootedOutgoingCutSource _ _ _ _ rank a)
  have hYm : Measurable Y := measurable_rootedAssignedPayoff f a
  have hWm : Measurable[H] W :=
    (measurable_rootedGraphWalkMean (B := B) lineCap trailCap incompleteCap expansion rank a f).mono
      le_sup_right le_rfl
  have hY : Integrable Y μ := Integrable.of_bound hYm.aestronglyMeasurable R
    (ae_of_all _ fun s => rootedAssignedPayoff_norm_le f hR hf a s)
  have hW : Integrable W μ := Integrable.of_bound (hWm.mono hH le_rfl).aestronglyMeasurable R
    (ae_of_all _ fun _ => reportedWalkMean_norm_le f hR hf a _)
  have hUm : MemLp U 2 μ :=
    MemLp.of_bound (measurable_rootedSourceResidual (B := B) lineCap trailCap incompleteCap expansion
      rank a f).aestronglyMeasurable (2*R) (ae_of_all _ fun s =>
        (norm_sub_le (Y s) (W s)).trans ((add_le_add (rootedAssignedPayoff_norm_le f hR hf a s)
          (reportedWalkMean_norm_le f hR hf a _)).trans_eq (by ring)))
  have hU : Integrable U μ := hY.sub hW
  have hfinite (n : ℕ) (A : Set (RootedSignedSample b d))
      (hA : MeasurableSet[rootedHierarchicalGraphCoordinates (B := B)
        lineCap trailCap incompleteCap expansion rank n] A) : (∫ s in A, U s ∂μ) = 0 := by
    obtain ⟨O,hO⟩ := rootedHierarchicalGraphCoordinates_event (B := B)
      lineCap trailCap incompleteCap expansion rank hr n hA
    let portList := rootedPrefixPorts rank n
    let graph := rootedGraphCylinder (B := B) (b := b) lineCap trailCap incompleteCap expansion rank portList
    let pref := readDigitPrefix (b := b) (d := d) (n+1)
    let E (e : GridDigitPrefix b d (n+1)) := pref ⁻¹' {e}
    let C (e : GridDigitPrefix b d (n+1)) : Set (List (RootedGraphReadout d)) := {l | (e,l) ∈ O}
    let S (e : GridDigitPrefix b d (n+1)) : Set (RootedSignedSample b d) :=
      {s | s.1.1 ∈ E e} ∩ graph ⁻¹' C e
    have hE (e : GridDigitPrefix b d (n+1)) : MeasurableSet (E e) :=
      measurable_readDigitPrefix_finite (n+1) (by trivial : MeasurableSet[⊤] {e})
    have hC (e : GridDigitPrefix b d (n+1)) : MeasurableSet (graph ⁻¹' C e) :=
      measurable_rootedGraphCylinder (B := B) lineCap trailCap incompleteCap expansion rank portList
        (by trivial : MeasurableSet (C e))
    have hS (e : GridDigitPrefix b d (n+1)) : MeasurableSet (S e) :=
      ((measurable_fst.comp measurable_fst) (hE e)).inter (hC e)
    have hUnion : A = ⋃ e, S e := by
      rw [hO]
      ext s
      simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,S,E,C,Set.mem_ofPred_eq,Set.mem_singleton_iff]
      constructor
      · intro h
        exact ⟨pref s.1.1,rfl,h⟩
      · rintro ⟨e, he, ho⟩
        change (pref s.1.1, graph s) ∈ O
        rwa [he]
    have hDisj : Pairwise (fun e q => Disjoint (S e) (S q)) := by
      intro e k hne
      rw [Set.disjoint_left]
      exact fun s hs ht => hne (hs.1.symm.trans ht.1)
    rw [hUnion, integral_iUnion_fintype hS hDisj (fun _ => hU.restrict)]
    apply Finset.sum_eq_zero
    intro e _
    let Greene := graph ⁻¹' C e ∩ G
    let νe := ν.restrict {s : RootedSignedSample b d | s.1.1 ∈ E e}
    have hMeasure : μ.restrict (S e) = νe.restrict Greene := by
      change (ν.restrict G).restrict (S e) = (ν.restrict _).restrict Greene
      rw [Measure.restrict_restrict (hS e), Measure.restrict_restrict ((hC e).inter hG)]
      congr 1
      ext s
      simp only [S,Greene,Set.mem_inter_iff]
      tauto
    change (∫ s, U s ∂μ.restrict (S e)) = 0
    rw [hMeasure]
    have hrI := rootedSourceResidual_integral_on_cylinder (B := B) lineCap trailCap incompleteCap
      expansion rank portList (C e) a f (1 : ℂ) hr (E e) (hE e) hb p rate hpos
      (le_trans hR (le_max_left R 1)) (fun q => (hf q).trans (le_max_left R 1))
      (by simpa using (le_max_right R (1 : ℝ)))
    have hiI := rootedSourceResidual_integral_on_cylinder (B := B) lineCap trailCap incompleteCap
      expansion rank portList (C e) a f Complex.I hr (E e) (hE e) hb p rate hpos
      (le_trans hR (le_max_left R 1)) (fun q => (hf q).trans (le_max_left R 1))
      (by simpa using (le_max_right R (1 : ℝ)))
    change (∫ s, ⟪(1 : ℂ), U s⟫_ℝ ∂νe.restrict Greene) = 0 at hrI
    change (∫ s, ⟪Complex.I, U s⟫_ℝ ∂νe.restrict Greene) = 0 at hiI
    have huI : Integrable U (νe.restrict Greene) := hMeasure ▸ hU.restrict
    apply Complex.ext
    · change RCLike.re (∫ s, U s ∂νe.restrict Greene) = 0
      rw [← integral_re huI]
      simpa [real_inner_complex_eq_payoffPair, payoffPair, RCLike.re] using hrI
    · change RCLike.im (∫ s, U s ∂νe.restrict Greene) = 0
      rw [← integral_im huI]
      simpa [real_inner_complex_eq_payoffPair, payoffPair, RCLike.im] using hiI
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hH hY (fun _ _ _ => hW.restrict) _ hWm.aestronglyMeasurable
  intro A hA _
  have hz : (∫ s in A, U s ∂μ) ∈ ({0} : Set ℂ) :=
    setIntegral_mem_closed_of_prefix hH μ
      (rootedHierarchicalGraphCoordinates (B := B) lineCap trailCap incompleteCap expansion rank)
      (monotone_rootedHierarchicalGraphCoordinates lineCap trailCap incompleteCap expansion rank)
      (iSup_rootedHierarchicalGraphCoordinates lineCap trailCap incompleteCap expansion rank)
      U hUm isClosed_singleton (fun n C hC => hfinite n C hC) A hA
  change (∫ s in A, Y s - W s ∂μ) = 0 at hz
  rw [integral_sub hY.restrict hW.restrict] at hz
  exact (sub_eq_zero.mp hz).symm

/-- The one-source mean keeps its value on the two-source event used by
the conditional variance bound. The second gate is graph-measurable. -/
theorem rootedConditionalMean_eq_reportedWalkMean_on_twoSources (hr : Function.Injective rank)
    (a other : State d) (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ q, ‖f q‖ ≤ R)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    let μ := (rootedSignedLaw b d p rate).restrict
      {s | rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank other s}
    let H := rootedHierarchicalGraphSigma (B := B) (b := b) lineCap trailCap incompleteCap expansion rank
    μ[rootedAssignedPayoff (b := b) f other | H] =ᵐ[μ] fun s =>
      reportedWalkMean other f (rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s) := by
  intro μ H
  letI : MeasurableSpace (RootedSignedSample b d) := Prod.instMeasurableSpace
  let ν := rootedSignedLaw b d p rate
  let A : Set (RootedSignedSample b d) := {s | rootedOutgoingCutSource rank a s}
  let D : Set (RootedSignedSample b d) := {s | rootedOutgoingCutSource rank other s}
  let Y := rootedAssignedPayoff (b := b) f other
  have hH := rootedHierarchicalGraphSigma_le (B := B) (b := b)
    lineCap trailCap incompleteCap expansion rank
  have hGH : rootedGraphSigma (B := B) (b := b) lineCap trailCap incompleteCap expansion rank ≤ H :=
    le_sup_right
  have hA : MeasurableSet[H] A := hGH _
    (measurableSet_rootedOutgoingCutSource (B := B) lineCap trailCap incompleteCap expansion rank a)
  letI : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  letI : IsProbabilityMeasure ν := by unfold ν rootedSignedLaw; infer_instance
  have hY : Integrable Y (ν.restrict D) :=
    Integrable.of_bound (measurable_rootedAssignedPayoff f other).aestronglyMeasurable R
      (ae_of_all _ fun s => rootedAssignedPayoff_norm_le f hR hf other s)
  have h₁ := condExp_restrict_ae_eq_restrict hH hA hY
  have h₂ := ae_restrict_of_ae (s := A) (rootedConditionalMean_eq_reportedWalkMean
    (B := B) lineCap trailCap incompleteCap expansion rank hr other f hR hf hb p rate hpos)
  have h₃ := h₁.trans h₂
  rw [Measure.restrict_restrict (hH _ hA)] at h₃
  exact h₃

end LorentzMirror.Homogenization
