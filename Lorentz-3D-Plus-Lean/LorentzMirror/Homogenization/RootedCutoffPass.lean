import LorentzMirror.Homogenization.RootedCutoffLaw
import LorentzMirror.Homogenization.CanonicalScoreLimit

open Filter MeasureTheory
open scoped Classical Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

set_option maxHeartbeats 1200000 in
/-- Uniform finite-volume cutoff estimate on the exact jointly rooted
canonical scalar. Both source tails have the physical uniform-root
normalization and the estimate is independent of box depth. -/
theorem jointFiniteCanonicalScore_cutoff_error_on (S : Set (JointScoreSample b d)) (lineCap trailCap incompleteCap expansion : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (ports : List (State d)) (C : Set (List (RootedGraphReadout d))) (a other : State d)
    (f : State d → ℂ) (depth : ℕ)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ q, ‖f q‖ ≤ R) (hg : ∀ c path, ‖g c path‖ ≤ R)
    (n M : ℕ) (p : ℝ) (rate : I) :
    let μ := ((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d)
    let Q := jointCylinderScoreFootprint (B := B) (b := b) n ports a other
    |(∫ z in S, jointFiniteCanonicalScore (B := B) lineCap trailCap incompleteCap expansion
      rank hr ports C a other f depth g (fun A q f => chartExitPrefix A q f M) n Q z ∂μ) -
      (∫ z in S, jointFiniteCanonicalScore (B := B) lineCap trailCap incompleteCap expansion
        rank hr ports C a other f depth g chartExitPayoff n Q z ∂μ)| ≤
      (14 * R^2) * (2 * ((4 * (d : ℝ) * (B : ℝ)^d) / (M+1))) := by
  intro μ Q
  let D := gridDigitLaw b d
  let E := markedEnvironmentLaw d p
  let U := latticeCutLaw d rate
  let T := scoreCoinLaw d
  let _ : IsProbabilityMeasure D := by unfold D gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure T := by unfold T scoreCoinLaw; infer_instance
  let F := jointFiniteCanonicalScore (B := B) (b := b) lineCap trailCap incompleteCap expansion
    rank hr ports C a other f depth g (fun A q f => chartExitPrefix A q f M) n Q
  let G := jointFiniteCanonicalScore (B := B) (b := b) lineCap trailCap incompleteCap expansion
    rank hr ports C a other f depth g chartExitPayoff n Q
  let H q side := rootedSurvival (B := B) (b := b) lineCap trailCap incompleteCap expansion rank hr
    q n M side
  let L := fun z => (14 * R^2) * (H a true z + H other false z)
  have hF : Integrable F μ :=
    Integrable.of_bound (measurable_jointFiniteCanonicalScore (B := B) lineCap trailCap
      incompleteCap expansion rank hr ports C a other f depth g _
      (fun A q f => measurable_chartExitPrefix A q f M) n Q).aestronglyMeasurable _
      (ae_of_all _ fun z => abs_jointFiniteCanonicalScore_le (B := B) lineCap trailCap
        incompleteCap expansion rank hr ports C a other f depth g _ hR hf hg
        (fun A q coins => chartExitPrefix_norm_le A q f hR hf M coins) n Q z)
  have hG : Integrable G μ :=
    Integrable.of_bound (measurable_jointFiniteCanonicalScore (B := B) lineCap trailCap
      incompleteCap expansion rank hr ports C a other f depth g _ measurable_chartExitPayoff n Q).aestronglyMeasurable _
      (ae_of_all _ fun z => abs_jointFiniteCanonicalScore_le (B := B) lineCap trailCap
        incompleteCap expansion rank hr ports C a other f depth g _ hR hf hg
        (fun A q coins => chartExitPayoff_norm_le A q f hR hf coins) n Q z)
  have hH q side : Integrable (H q side) μ := rootedSurvival_integrable (B := B)
    lineCap trailCap incompleteCap expansion rank hr q n M side p rate
  have hL : Integrable L μ := ((hH a true).add (hH other false)).const_mul _
  have hBlank := (Measure.quasiMeasurePreserving_fst (μ := D.prod (E.prod U)) (ν := T)).ae
    ((Measure.quasiMeasurePreserving_snd (μ := D) (ν := E.prod U)).ae
      ((Measure.quasiMeasurePreserving_fst (μ := E) (ν := U)).ae (markedEnvironment_blank_ae d p)))
  have hBound : ∀ᵐ z ∂μ, ‖F z - G z‖ ≤ L z := by
    filter_upwards [hBlank] with z hz
    have hQ : internalBonds (digitRootBox B (sampleDigits z.1) n) ⊆ Q := by
      change internalBonds (digitRootBox B (fun j k => z.1.1 (j,k)) n) ⊆ Q
      rw [← digitRootBox_extendDigitPrefix n z.1.1]
      intro q hq
      exact Finset.mem_union_left _ (internalBonds_subset_jointScoreFootprint n a other
        (readDigitPrefix n z.1.1) hq)
    have ha : physicalBond a ∈ Q := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    have ho : physicalBond other ∈ Q := Finset.mem_union_left _
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hp : ∀ q ∈ ports, physicalBond q ∈ Q := fun q hq =>
      physicalBond_mem_jointCylinderScoreFootprint (B := B) (b := b) n ports a other q hq
    unfold F G
    rw [Real.norm_eq_abs,jointFiniteCanonicalScore_eq_rootedPhysicalBoxScore (B := B)
      lineCap trailCap incompleteCap expansion rank hr ports C a other f depth g
        (fun A q f => chartExitPrefix A q f M) n Q z hz hQ ha ho hp,
      jointFiniteCanonicalScore_eq_rootedPhysicalBoxScore (B := B)
        lineCap trailCap incompleteCap expansion rank hr ports C a other f depth g
        chartExitPayoff n Q z hz hQ ha ho hp]
    exact physicalBoxScore_cutoff_error _ _ _ _ _ ports C a other f depth g hR hf hg M _
  change |(∫ z in S, F z ∂μ) - (∫ z in S, G z ∂μ)| ≤ _
  rw [← integral_sub hF.restrict hG.restrict,← Real.norm_eq_abs]
  calc
    _ ≤ ∫ z in S, L z ∂μ := norm_integral_le_of_norm_le hL.restrict
      (ae_restrict_of_ae hBound)
    _ ≤ ∫ z, L z ∂μ := setIntegral_le_integral hL
      (ae_of_all _ fun z => mul_nonneg (by positivity)
        (add_nonneg
          (rootedSurvival_nonneg (B := B) lineCap trailCap incompleteCap expansion rank hr a n M true z)
          (rootedSurvival_nonneg (B := B) lineCap trailCap incompleteCap expansion rank hr other n M false z)))
    _ ≤ _ := by
      change (∫ z, (14 * R^2) * (H a true z + H other false z) ∂μ) ≤ _
      rw [integral_const_mul,integral_add (hH a true) (hH other false)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [← two_mul] using add_le_add (rootedSurvival_integral_le (B := B) lineCap trailCap incompleteCap expansion
        rank hr a n M true p rate) (rootedSurvival_integral_le (B := B) lineCap trailCap incompleteCap expansion
        rank hr other n M false p rate)

set_option maxHeartbeats 1200000 in
/-- Uniform finite-volume cutoff estimate on the exact jointly rooted
canonical scalar. Both source tails have the physical uniform-root
normalization and the estimate is independent of box depth. -/
theorem jointFiniteCanonicalScore_cutoff_error (lineCap trailCap incompleteCap expansion : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (ports : List (State d)) (C : Set (List (RootedGraphReadout d))) (a other : State d)
    (f : State d → ℂ) (depth : ℕ)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ q, ‖f q‖ ≤ R) (hg : ∀ c path, ‖g c path‖ ≤ R)
    (n M : ℕ) (p : ℝ) (rate : I) :
    let μ := ((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d)
    let Q := jointCylinderScoreFootprint (B := B) (b := b) n ports a other
    |(∫ z, jointFiniteCanonicalScore (B := B) lineCap trailCap incompleteCap expansion
      rank hr ports C a other f depth g (fun A q f => chartExitPrefix A q f M) n Q z ∂μ) -
      (∫ z, jointFiniteCanonicalScore (B := B) lineCap trailCap incompleteCap expansion
        rank hr ports C a other f depth g chartExitPayoff n Q z ∂μ)| ≤
      (14 * R^2) * (2 * ((4 * (d : ℝ) * (B : ℝ)^d) / (M+1))) := by
  simpa using jointFiniteCanonicalScore_cutoff_error_on (B := B) Set.univ lineCap trailCap
    incompleteCap expansion rank hr ports C a other f depth g hR hf hg n M p rate

set_option maxHeartbeats 800000 in
/-- The full infinite rooted physical scalar satisfies the localized
annealed inequality for every bounded graph and named-path test. -/
theorem rootedInfiniteFullScore_integral_on_digits_nonpos (D : Set (Fin d × ℕ → Fin b))
    (hD : MeasurableSet D) (lineCap trailCap incompleteCap expansion : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (ports : List (State d)) (C : Set (List (RootedGraphReadout d))) (a other : State d) (hne : a ≠ other)
    (f : State d → ℂ) (depth : ℕ)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ q, ‖f q‖ ≤ R) (hg : ∀ c path, ‖g c path‖ ≤ R)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    (∫ z in {z : JointScoreSample b d | z.1.1 ∈ D}, rootedInfiniteFullScore (B := B) (b := b) lineCap trailCap incompleteCap expansion rank
      ports C a other f depth g z
      ∂((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d)) ≤ 0 := by
  let μ := ((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d)
  let S : Set (JointScoreSample b d) := {z | z.1.1 ∈ D}
  let Q n := jointCylinderScoreFootprint (B := B) (b := b) n ports a other
  let zeta (M : ℕ) := (14 * R^2) * (2 * ((4 * (d : ℝ) * (B : ℝ)^d) / (M+1)))
  have hM (M : ℕ) :
      (∫ z in S, rootedInfiniteScore (B := B) lineCap trailCap incompleteCap expansion rank
        ports C a other f depth g M z ∂μ) ≤ zeta M := by
    apply le_of_tendsto (jointFiniteCanonicalScore_integral_tendsto_on (B := B) S
      lineCap trailCap incompleteCap expansion rank hr ports C a other f depth g M hb p rate hpos hR hf hg)
    apply Eventually.of_forall
    intro n
    have hCut := jointFiniteCanonicalScore_cutoff_error_on (B := B) (b := b) S lineCap trailCap
      incompleteCap expansion rank hr ports C a other f depth g hR hf hg n M p rate
    have hFull := jointFiniteCanonicalScore_integral_on_digits_le (B := B) (b := b) lineCap trailCap
      incompleteCap expansion rank hr ports C a other hne f depth g D hD n (Q n) p rate hR hf hg
    exact (sub_le_iff_le_add.mp (le_trans (le_abs_self _) hCut)).trans
      (by linarith [hFull])
  have hζ : Tendsto zeta atTop (𝓝 0) := by
    have hM₀ : Tendsto (fun M : ℕ => (M : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hRate : Tendsto (fun M : ℕ => (4 * (d : ℝ) * (B : ℝ)^d) / ((M : ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hM₀
    simpa only [zeta,mul_zero] using
      (tendsto_const_nhds (x := (14 * R^2))).mul ((tendsto_const_nhds (x := (2 : ℝ))).mul hRate)
  exact le_of_tendsto_of_tendsto'
    (rootedInfiniteScore_integral_tendsto_full_on (B := B) lineCap trailCap incompleteCap expansion rank
      S ports C a other f depth g hR hf hg p rate) hζ hM

set_option maxHeartbeats 800000 in
/-- The full infinite rooted physical scalar satisfies the localized
annealed inequality for every bounded graph and named-path test. -/
theorem rootedInfiniteFullScore_integral_nonpos (lineCap trailCap incompleteCap expansion : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (ports : List (State d)) (C : Set (List (RootedGraphReadout d))) (a other : State d) (hne : a ≠ other)
    (f : State d → ℂ) (depth : ℕ)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ q, ‖f q‖ ≤ R) (hg : ∀ c path, ‖g c path‖ ≤ R)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    (∫ z, rootedInfiniteFullScore (B := B) (b := b) lineCap trailCap incompleteCap expansion rank
      ports C a other f depth g z
      ∂((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d)) ≤ 0 := by
  simpa using rootedInfiniteFullScore_integral_on_digits_nonpos (B := B) Set.univ
    MeasurableSet.univ lineCap trailCap incompleteCap expansion rank hr ports C a other hne
    f depth g hR hf hg hb p rate hpos

end LorentzMirror.Homogenization
