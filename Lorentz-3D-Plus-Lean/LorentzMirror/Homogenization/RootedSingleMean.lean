import LorentzMirror.Homogenization.RootedGraphLocalization

open Filter MeasureTheory Set
open scoped Classical Topology ENNReal InnerProductSpace unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

local instance singleMeanListSpace {X : Type*} : MeasurableSpace (List X) := ⊤

variable {d b B : ℕ} [NeZero b] [NeZero B]
variable (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)
  (ports : List (State d)) (C : Set (List (RootedGraphReadout d)))
  (a : State d) (f : State d → ℂ) (t : ℂ)

private theorem chartExitPayoff_zero (A : PortWalkChart d) (q : PhysicalDart d)
    (tape : ℕ → PortCoin d) : chartExitPayoff A q (fun _ => 0) tape = 0 :=
  norm_le_zero_iff.mp (chartExitPayoff_norm_le A q _ le_rfl (fun _ => norm_zero.le) tape)

/-- The three coincident-source canonical scores isolate a linear
one-source test, using the second independent tape. -/
noncomputable def jointFiniteMeanContrast (hr : Function.Injective rank)
    (readout : PortWalkChart d → PhysicalDart d → (State d → ℂ) → (ℕ → PortCoin d) → ℂ)
    (n : ℕ) (Q : Finset (PhysicalBond d)) (z : JointScoreSample b d) : ℝ :=
  jointFiniteCanonicalScore (B := B) lineCap trailCap incompleteCap expansion rank hr
    ports C a a f 0 (fun _ _ => t) readout n Q z -
  jointFiniteCanonicalScore (B := B) lineCap trailCap incompleteCap expansion rank hr
    ports C a a f 0 (fun _ _ => 0) readout n Q z -
  jointFiniteCanonicalScore (B := B) lineCap trailCap incompleteCap expansion rank hr
    ports C a a (fun _ => 0) 0 (fun _ _ => t) readout n Q z

private theorem jointFiniteMeanContrast_on_rootCut (hr : Function.Injective rank)
    (n : ℕ) (Q : Finset (PhysicalBond d)) (rc : ScoreRootCut b d)
    (z : ScoreMarksSignsTape d) :
    let atom := restrictScoreAtoms n Q rc
    let digits := extendDigitPrefix n atom.1
    let cut := extendCutFootprint Q atom.2
    let V := CutVolume.mk (digitRootBox B digits n) cut
    let K := retainedGridReportCore (B := B) digits n lineCap trailCap incompleteCap expansion cut
    let localize (o : FiniteObservedGrid V) := finiteGraphCylinder V ports o ∈ C ∧
      cut (physicalBond a) = true ∧ cut (physicalBond a) = true
    jointFiniteMeanContrast (B := B) lineCap trailCap incompleteCap expansion rank ports C a f t
      hr chartExitPayoff n Q (joinScoreSample (rc,z)) =
      2 * ⟪t, finiteCanonicalSingleMeanWith (selectCore := K)
        chartExitPayoff localize a f (sharedFairProfile V rank hr z.1) z.2.2⟫_ℝ := by
  dsimp [jointFiniteMeanContrast, jointFiniteCanonicalScore, jointFiniteScoreInput,
    finiteCanonicalScoreOnAtom, finiteCanonicalScoreAtProfile, joinScoreSample]
  exact finiteCanonicalScore_singleMean_contrast chartExitPayoff chartExitPayoff_zero _ _ _ _ _ _

set_option maxHeartbeats 700000 in
/-- The actual finite one-source exit law gives zero integral on any
digit event, before passing to infinite volume. -/
theorem jointFiniteMeanContrast_integral_on_digits (hr : Function.Injective rank)
    (E : Set (Fin d × ℕ → Fin b)) (hE : MeasurableSet E)
    (n : ℕ) (Q : Finset (PhysicalBond d)) (p : ℝ) (rate : I)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ q, ‖f q‖ ≤ R) (ht : ‖t‖ ≤ R) :
    (∫ z in {z : JointScoreSample b d | z.1.1 ∈ E},
      jointFiniteMeanContrast (B := B) lineCap trailCap incompleteCap expansion rank ports C a f t
        hr chartExitPayoff n Q z
      ∂((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d)) = 0 := by
  letI : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  letI : IsProbabilityMeasure (scoreCoinLaw d) := by unfold scoreCoinLaw; infer_instance
  letI : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let A : Set (JointScoreSample b d) := {z | z.1.1 ∈ E}
  let μ := ((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d)
  let score (u : State d → ℂ) (v : ℂ) :=
    jointFiniteCanonicalScore (B := B) (b := b) lineCap trailCap incompleteCap expansion rank hr
      ports C a a u 0 (fun _ _ => v) chartExitPayoff n Q
  have hI (u : State d → ℂ) (v : ℂ) (hu : ∀ q, ‖u q‖ ≤ R) (hv : ‖v‖ ≤ R) :
      Integrable (score u v) μ :=
    Integrable.of_bound (measurable_jointFiniteCanonicalScore (B := B) lineCap trailCap
      incompleteCap expansion rank hr ports C a a u 0 _ _ measurable_chartExitPayoff n Q).aestronglyMeasurable
      (7 * R^2) (ae_of_all _ fun z => abs_jointFiniteCanonicalScore_le (B := B)
        lineCap trailCap incompleteCap expansion rank hr ports C a a u 0 _ _ hR hu
        (fun _ _ => hv) (fun A q tape => chartExitPayoff_norm_le A q u hR hu tape) n Q z)
  let F := jointFiniteMeanContrast (B := B) (b := b) lineCap trailCap incompleteCap expansion rank
    ports C a f t hr chartExitPayoff n Q
  have hF : Integrable F μ := ((hI f t hf ht).sub (hI f 0 hf (by simpa using hR))).sub
    (hI (fun _ => 0) t (fun _ => by simpa using hR) ht)
  have hA : MeasurableSet A := (measurable_fst.comp measurable_fst) hE
  change (∫ z in A, F z ∂μ) = 0
  rw [← integral_indicator hA, integral_jointScoreSample p rate (A.indicator F) (hF.indicator hA)]
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun rc => ?_
  by_cases hd : rc.1 ∈ E
  · let atom := restrictScoreAtoms n Q rc
    let digits := extendDigitPrefix n atom.1
    let cut := extendCutFootprint Q atom.2
    let V := CutVolume.mk (digitRootBox B digits n) cut
    let K := retainedGridReportCore (B := B) digits n lineCap trailCap incompleteCap expansion cut
    let localize (o : FiniteObservedGrid V) := finiteGraphCylinder V ports o ∈ C ∧
      cut (physicalBond a) = true ∧ cut (physicalBond a) = true
    let L : ℂ →L[ℝ] ℝ := innerSL ℝ t
    let residual (ms : (Site d → Bool × Matching d) × (State d → Bool)) :=
      finiteCanonicalSingleMeanWith (selectCore := K) chartExitPayoff
        localize a f (sharedFairProfile V rank hr ms)
    have he (z : ScoreMarksSignsTape d) :
        A.indicator F (joinScoreSample (rc,z)) = 2 * L (residual z.1 z.2.2) := by
      rw [Set.indicator_of_mem (show joinScoreSample (rc,z) ∈ A from hd)]
      exact jointFiniteMeanContrast_on_rootCut (B := B) lineCap trailCap incompleteCap expansion rank
        ports C a f t hr n Q rc z
    have htape (ms : (Site d → Bool × Matching d) × (State d → Bool)) :
        (∫ coins : (ℕ → PortCoin d) × (ℕ → PortCoin d), L (residual ms coins.2)
          ∂(walkCoinLaw d).prod (walkCoinLaw d)) =
        ∫ tape, L (residual ms tape) ∂walkCoinLaw d := by
      simpa using (integral_fun_snd (μ := walkCoinLaw d) (ν := walkCoinLaw d)
        (fun tape => L (residual ms tape)))
    simp_rw [he, integral_const_mul, htape]
    have hi (ms : (Site d → Bool × Matching d) × (State d → Bool)) :
        Integrable (residual ms) (walkCoinLaw d) :=
      Integrable.of_bound (measurable_finiteCanonicalSingleMeanWith_tape _ measurable_chartExitPayoff
        _ _ _ _).aestronglyMeasurable (2 * R) (ae_of_all _ fun tape =>
        norm_finiteCanonicalSingleMeanWith_le _ _ _ _ hR hf
          (fun A q tape => chartExitPayoff_norm_le A q f hR hf tape) _ tape)
    have hL (ms : (Site d → Bool × Matching d) × (State d → Bool)) :
        (∫ tape, L (residual ms tape) ∂walkCoinLaw d) = L (∫ tape, residual ms tape ∂walkCoinLaw d) :=
      L.integral_comp_comm (hi ms)
    simp_rw [hL]
    have hmean : (∫ ms, L (∫ tape, residual ms tape ∂walkCoinLaw d)
        ∂(markedEnvironmentLaw d p).prod (commonSignLaw d)) = 0 :=
      finiteCanonicalSingleMean_common_sample (selectCore := K) p rank hr localize a f L
        (fun w x hx => retainedGridReportCore_marked _ _ _ _ _ _ _ _ _ x hx) hR hf
    change 2 * _ = 0
    rw [hmean,mul_zero]
  · have he (z : ScoreMarksSignsTape d) : A.indicator F (joinScoreSample (rc,z)) = 0 :=
      Set.indicator_of_notMem (show joinScoreSample (rc,z) ∉ A from hd) _
    simp_rw [he,integral_zero]
    rfl

set_option maxHeartbeats 850000 in
/-- The one-source finite count passes to the same signed physical
infinite experiment. This uses the checked uniform cutoff and the
joint local limit on each of the three terms of the linear contrast. -/
theorem rootedProjectedScore_singleMean_contrast (hr : Function.Injective rank)
    (E : Set (Fin d × ℕ → Fin b)) (hE : MeasurableSet E)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ q, ‖f q‖ ≤ R) (ht : ‖t‖ ≤ R) :
    let ν := (rootedSignedLaw b d p rate).restrict {s : RootedSignedSample b d | s.1.1 ∈ E}
    let J (u : State d → ℂ) (v : ℂ) :=
      ∫ s, rootedProjectedScore (B := B) lineCap trailCap incompleteCap expansion rank
        ports C a a u 0 (fun _ _ => v) s ∂ν
    J f t - J f 0 - J (fun _ => 0) t = 0 := by
  intro ν J
  let μ := ((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d)
  let S : Set (JointScoreSample b d) := {z | z.1.1 ∈ E}
  let Q n := jointCylinderScoreFootprint (B := B) (b := b) n ports a a
  let H (u : State d → ℂ) (v : ℂ) := rootedInfiniteFullScore (B := B) (b := b)
    lineCap trailCap incompleteCap expansion rank ports C a a u 0 (fun _ _ => v)
  let K (M : ℕ) (u : State d → ℂ) (v : ℂ) := rootedInfiniteScore (B := B) (b := b)
    lineCap trailCap incompleteCap expansion rank ports C a a u 0 (fun _ _ => v) M
  let F
      (readout : PortWalkChart d → PhysicalDart d → (State d → ℂ) → (ℕ → PortCoin d) → ℂ)
      (n : ℕ) (u : State d → ℂ) (v : ℂ) :=
    jointFiniteCanonicalScore (B := B) (b := b) lineCap trailCap incompleteCap expansion rank hr
      ports C a a u 0 (fun _ _ => v) readout n (Q n)
  let cut (M : ℕ) (A : PortWalkChart d) (q : PhysicalDart d) (u : State d → ℂ) :=
    chartExitPrefix A q u M
  let ζ (M : ℕ) := (14 * R^2) * (2 * ((4 * (d : ℝ) * (B : ℝ)^d) / (M+1)))
  letI : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  letI : IsProbabilityMeasure (scoreCoinLaw d) := by unfold scoreCoinLaw; infer_instance
  have hz : ‖(0 : ℂ)‖ ≤ R := by simpa using hR
  have hI (n : ℕ) (u : State d → ℂ) (v : ℂ) (hu : ∀ q, ‖u q‖ ≤ R) (hv : ‖v‖ ≤ R) :
      Integrable (F chartExitPayoff n u v) (μ.restrict S) := by
    have hm : Measurable (F chartExitPayoff n u v) :=
      measurable_jointFiniteCanonicalScore (B := B) (b := b) lineCap trailCap incompleteCap expansion
        rank hr ports C a a u 0 (fun _ _ => v) chartExitPayoff measurable_chartExitPayoff n (Q n)
    exact Integrable.of_bound hm.aestronglyMeasurable (7 * R^2) (ae_of_all _ fun z =>
      abs_jointFiniteCanonicalScore_le (B := B) (b := b) lineCap trailCap incompleteCap expansion
        rank hr ports C a a u 0 _ _ hR hu (fun _ _ => hv)
        (fun A q tape => chartExitPayoff_norm_le A q u hR hu tape) n (Q n) z)
  have hZero (n : ℕ) :
      (∫ z in S, F chartExitPayoff n f t z ∂μ) -
      (∫ z in S, F chartExitPayoff n f 0 z ∂μ) -
      (∫ z in S, F chartExitPayoff n (fun _ => 0) t z ∂μ) = 0 := by
    have h := integral_sub ((hI n f t hf ht).sub (hI n f 0 hf hz)) (hI n _ t (fun _ => hz) ht)
    have he := congrArg (fun x => x - ∫ z in S, F chartExitPayoff n (fun _ => 0) t z ∂μ)
      (integral_sub (hI n f t hf ht) (hI n f 0 hf hz)).symm
    exact he.trans (h.symm.trans (jointFiniteMeanContrast_integral_on_digits (B := B)
      lineCap trailCap incompleteCap expansion rank ports C a f t hr E hE n (Q n) p rate hR hf ht))
  have hCut (n M : ℕ) (u : State d → ℂ) (v : ℂ) (hu : ∀ q, ‖u q‖ ≤ R) (hv : ‖v‖ ≤ R) :
      |(∫ z in S, F (cut M) n u v z ∂μ) - (∫ z in S, F chartExitPayoff n u v z ∂μ)| ≤ ζ M :=
    jointFiniteCanonicalScore_cutoff_error_on (B := B) S lineCap trailCap incompleteCap expansion rank hr
      ports C a a u 0 (fun _ _ => v) hR hu (fun _ _ => hv) n M p rate
  have hLim (M : ℕ) (u : State d → ℂ) (v : ℂ) (hu : ∀ q, ‖u q‖ ≤ R) (hv : ‖v‖ ≤ R) :
      Tendsto (fun n => ∫ z in S, F (cut M) n u v z ∂μ) atTop (𝓝 (∫ z in S, K M u v z ∂μ)) :=
    jointFiniteCanonicalScore_integral_tendsto_on (B := B) S lineCap trailCap incompleteCap expansion rank hr
      ports C a a u 0 (fun _ _ => v) M hb p rate hpos hR hu (fun _ _ => hv)
  have hK (M : ℕ) : |(∫ z in S, K M f t z ∂μ) -
      (∫ z in S, K M f 0 z ∂μ) - (∫ z in S, K M (fun _ => 0) t z ∂μ)| ≤ 3 * ζ M := by
    apply le_of_tendsto (((hLim M f t hf ht).sub (hLim M f 0 hf hz)).sub
      (hLim M _ t (fun _ => hz) ht)).abs
    exact Eventually.of_forall fun n => by
      have h₁ := abs_le.mp (hCut n M f t hf ht)
      have h₂ := abs_le.mp (hCut n M f 0 hf hz)
      have h₃ := abs_le.mp (hCut n M _ t (fun _ => hz) ht)
      apply abs_le.mpr
      exact ⟨by linarith [hZero n], by linarith [hZero n]⟩
  have hFull (u : State d → ℂ) (v : ℂ) (hu : ∀ q, ‖u q‖ ≤ R) (hv : ‖v‖ ≤ R) :
      Tendsto (fun M => ∫ z in S, K M u v z ∂μ) atTop (𝓝 (∫ z in S, H u v z ∂μ)) :=
    rootedInfiniteScore_integral_tendsto_full_on (B := B) lineCap trailCap incompleteCap expansion
      rank S ports C a a u 0 (fun _ _ => v) hR hu (fun _ _ => hv) p rate
  have hζ : Tendsto (fun M => 3 * ζ M) atTop (𝓝 0) := by
    have hM : Tendsto (fun M : ℕ => (M : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hRate : Tendsto (fun M : ℕ => (4 * (d : ℝ) * (B : ℝ)^d) / ((M : ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hM
    simpa only [ζ,mul_zero] using (tendsto_const_nhds (x := (3 : ℝ))).mul
      ((tendsto_const_nhds (x := (14 * R^2))).mul ((tendsto_const_nhds (x := (2 : ℝ))).mul hRate))
  have h := le_of_tendsto_of_tendsto'
    (((hFull f t hf ht).sub (hFull f 0 hf hz)).sub (hFull _ t (fun _ => hz) ht)).abs hζ hK
  have hJ (u : State d → ℂ) (v : ℂ) (hu : ∀ q, ‖u q‖ ≤ R) (hv : ‖v‖ ≤ R) :
      (∫ z in S, H u v z ∂μ) = J u v :=
    rootedInfiniteFullScore_integral_on_digits_eq_projected (B := B) lineCap trailCap incompleteCap
      expansion rank E ports C a a u 0 (fun _ _ => v) hR hu (fun _ _ => hv) p rate
  rw [hJ f t hf ht,hJ f 0 hf hz,hJ _ t (fun _ => hz) ht] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

/-- The assigned sink payoff minus its graph-walk mean at this source. -/
noncomputable def rootedSourceResidual (s : RootedSignedSample b d) : ℂ :=
  rootedAssignedPayoff f a s - reportedWalkMean a f
    (rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s)

theorem measurable_rootedSourceResidual :
    Measurable (rootedSourceResidual (B := B) (b := b)
      lineCap trailCap incompleteCap expansion rank a f) :=
  (measurable_rootedAssignedPayoff f a).sub ((measurable_reportedWalkMean a f).comp
    (measurable_rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank))

private theorem reportedWalkMean_zero (a : State d) (r : RootedGraphReport d) :
    reportedWalkMean a (fun _ => 0) r = 0 := by
  unfold reportedWalkMean
  simp_rw [chartExitPayoff_zero,integral_zero]

private theorem rootedProjectedScore_singleMean_pointwise (s : RootedSignedSample b d) :
    rootedProjectedScore (B := B) lineCap trailCap incompleteCap expansion rank
      ports C a a f 0 (fun _ _ => t) s -
    rootedProjectedScore (B := B) lineCap trailCap incompleteCap expansion rank
      ports C a a f 0 (fun _ _ => 0) s -
    rootedProjectedScore (B := B) lineCap trailCap incompleteCap expansion rank
      ports C a a (fun _ => 0) 0 (fun _ _ => t) s =
      {s | rootedGraphCylinder (B := B) lineCap trailCap incompleteCap expansion rank ports s ∈ C ∧
        rootedOutgoingCutSource rank a s}.indicator
        (fun s => 2 * ⟪t, rootedSourceResidual (B := B)
          lineCap trailCap incompleteCap expansion rank a f s⟫_ℝ) s := by
  let g := rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s
  have h0 : rootedAssignedPayoff (fun _ => 0) a s = 0 := by
    unfold rootedAssignedPayoff
    cases terminalReadout _ _ _ <;> rfl
  simp only [rootedProjectedScore, and_self, rootedSourceResidual, rootedGraphCylinder,
    rootedGraphReport, Set.indicator_apply, Set.mem_ofPred_eq]
  split
  · rename_i h
    simp only [ite_eq_left h, real_inner_complex_eq_payoffPair, h0, reportedWalkMean_zero]
    unfold exitScore payoffPair
    simp
    ring
  · rename_i h
    simp only [ite_eq_right h, sub_zero]

set_option maxHeartbeats 700000 in
/-- The one-source residual has exactly zero integral on each
hierarchy cylinder and physical graph cylinder, on the source event. -/
theorem rootedSourceResidual_integral_on_cylinder (hr : Function.Injective rank)
    (E : Set (Fin d × ℕ → Fin b)) (hE : MeasurableSet E)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ q, ‖f q‖ ≤ R) (ht : ‖t‖ ≤ R) :
    (∫ s in {s : RootedSignedSample b d |
        rootedGraphCylinder (B := B) lineCap trailCap incompleteCap expansion rank ports s ∈ C ∧
        rootedOutgoingCutSource rank a s},
      ⟪t, rootedSourceResidual (B := B) lineCap trailCap incompleteCap expansion rank a f s⟫_ℝ
      ∂(rootedSignedLaw b d p rate).restrict {s | s.1.1 ∈ E}) = 0 := by
  let G : Set (RootedSignedSample b d) :=
    {s | rootedGraphCylinder (B := B) lineCap trailCap incompleteCap expansion rank ports s ∈ C ∧
      rootedOutgoingCutSource rank a s}
  let ν := rootedSignedLaw b d p rate
  let μ := ν.restrict {s : RootedSignedSample b d | s.1.1 ∈ E}
  letI : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  letI : IsProbabilityMeasure ν := by unfold ν rootedSignedLaw; infer_instance
  letI : IsFiniteMeasure μ := by unfold μ; infer_instance
  let P (u : State d → ℂ) (v : ℂ) :=
    rootedProjectedScore (B := B) (b := b) lineCap trailCap incompleteCap expansion rank
      ports C a a u 0 (fun _ _ => v)
  have hG : MeasurableSet G := (measurable_rootedGraphCylinder (B := B) (b := b)
    lineCap trailCap incompleteCap expansion rank ports (by trivial : MeasurableSet C)).inter
      (rootedGraphSigma_le (B := B) lineCap trailCap incompleteCap expansion rank _
        (measurableSet_rootedOutgoingCutSource _ _ _ _ rank a))
  have hp (u : State d → ℂ) (v : ℂ) (s : RootedSignedSample b d) :
      P u v s = G.indicator (fun z => exitScore (rootedAssignedPayoff u a z)
        (rootedAssignedPayoff u a z) v (reportedWalkMean a u
          (rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank z))
        (reportedWalkMean a u
          (rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank z))) s := by
    simp only [P,rootedProjectedScore,Set.indicator_apply,and_self,G,Set.mem_ofPred_eq,
      rootedGraphCylinder,rootedGraphReport]
  have hI (u : State d → ℂ) (v : ℂ) (hu : ∀ q, ‖u q‖ ≤ R) (hv : ‖v‖ ≤ R) :
      Integrable (P u v) μ := by
    have he := funext (hp u v)
    rw [he]
    apply Integrable.indicator _ hG
    have hm : Measurable (rootedAssignedPayoff (b := b) u a) := measurable_rootedAssignedPayoff u a
    let U (s : RootedSignedSample b d) := reportedWalkMean a u
      (rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s)
    have hU : Measurable U := (measurable_reportedWalkMean a u).comp (measurable_rootedGraphReport (B := B)
      lineCap trailCap incompleteCap expansion rank)
    have hE : Measurable (fun x : ℂ × ℂ => exitScore x.1 x.1 v x.2 x.2) := by
      apply Continuous.measurable
      unfold exitScore payoffPair
      fun_prop
    apply Integrable.of_bound (hE.comp (hm.prodMk hU)).aestronglyMeasurable (7 * R^2)
    exact ae_of_all _ fun s => exitScore_abs_le
      (rootedAssignedPayoff_norm_le u hR hu a s) (rootedAssignedPayoff_norm_le u hR hu a s)
      hv (reportedWalkMean_norm_le u hR hu a _) (reportedWalkMean_norm_le u hR hu a _)
  have hZ : ‖(0 : ℂ)‖ ≤ R := by simpa using hR
  have h := rootedProjectedScore_singleMean_contrast (B := B) lineCap trailCap incompleteCap expansion rank
    ports C a f t hr E hE hb p rate hpos hR hf ht
  change (∫ s, P f t s ∂μ) - (∫ s, P f 0 s ∂μ) - (∫ s, P (fun _ => 0) t s ∂μ) = 0 at h
  have he := integral_sub ((hI f t hf ht).sub (hI f 0 hf hZ)) (hI _ t (fun _ => hZ) ht)
  have hd := congrArg (fun x => x - ∫ s, P (fun _ => 0) t s ∂μ)
    (integral_sub (hI f t hf ht) (hI f 0 hf hZ))
  have h := he.trans (hd.trans h)
  simp only [Pi.sub_apply] at h
  simp_rw [P,rootedProjectedScore_singleMean_pointwise] at h
  rw [integral_indicator hG, integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

end LorentzMirror.Homogenization
