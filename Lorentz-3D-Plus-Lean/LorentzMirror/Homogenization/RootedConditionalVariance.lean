import LorentzMirror.Homogenization.RootedGraphLocalization
import LorentzMirror.Homogenization.LocalizedExitVariance

open MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]
variable (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)

local instance conditionalVarianceDartOptionSpace : MeasurableSpace (Option (PhysicalDart d)) := ⊤

theorem rootedPathSigma_le (a : State d) :
    rootedPathSigma (B := B) (b := b) lineCap trailCap incompleteCap expansion a ≤
      (inferInstance : MeasurableSpace (RootedSignedSample b d)) := by
  have h : Measurable (fun (s : RootedSignedSample b d) n =>
      rootedAssignedTrace (B := B) lineCap trailCap incompleteCap expansion s a n) :=
    measurable_pi_iff.mpr (measurable_rootedAssignedTrace (B := B)
      lineCap trailCap incompleteCap expansion a)
  exact h.comap_le

theorem integrable_payoffPair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun s => payoffPair (u s) (v s)) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hu.toLp u) (hv.toLp v)).congr ?_
  filter_upwards [MemLp.coeFn_toLp hu, MemLp.coeFn_toLp hv] with s hs ht
  rw [hs, ht, real_inner_complex_eq_payoffPair]

set_option maxHeartbeats 650000 in
/-- On the genuine two-source event the full revealed path gives the
conditional variance bound for the generated physical port report. -/
theorem rootedConditionalVariance_le (hr : Function.Injective rank)
    (a other : State d) (hne : a ≠ other) (f : State d → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ q, ‖f q‖ ≤ R)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    let Ω := RootedSignedSample b d
    let μ := (rootedSignedLaw b d p rate).restrict
      {s | rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank other s}
    let H := rootedGraphSigma (B := B) (b := b) lineCap trailCap incompleteCap expansion rank
    let P := H ⊔ rootedPathSigma (B := B) lineCap trailCap incompleteCap expansion a
    let u (q : State d) (s : Ω) := reportedWalkMean q f
      (rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s)
    let Y (q : State d) := rootedAssignedPayoff (b := b) f q
    let U (s : Ω) := Y other s - u other s
    let rhs (s : Ω) := payoffPair (u other s) (u a s) - payoffPair (Y other s) (Y a s)
    μ[fun s => ‖μ[U | P] s‖ ^ 2 | H] ≤ᵐ[μ] μ[rhs | H] := by
  intro Ω μ H P u Y U rhs
  letI : MeasurableSpace Ω := Prod.instMeasurableSpace
  let G : Set Ω := {s | rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank other s}
  let ν := rootedSignedLaw b d p rate
  letI : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  letI : IsProbabilityMeasure ν := by unfold ν rootedSignedLaw; infer_instance
  letI : IsFiniteMeasure μ := by
    change IsFiniteMeasure (ν.restrict G)
    exact isFiniteMeasure_restrict.mpr (measure_ne_top ν G)
  have hH := rootedGraphSigma_le (B := B) (b := b) lineCap trailCap incompleteCap expansion rank
  have hP := sup_le hH (rootedPathSigma_le (B := B) (b := b)
    lineCap trailCap incompleteCap expansion a)
  have hu (q : State d) : MemLp (u q) 2 μ :=
    MemLp.of_bound ((measurable_reportedWalkMean q f).comp
      (measurable_rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank)).aestronglyMeasurable
      R (ae_of_all _ fun s => reportedWalkMean_norm_le f hR hf q _)
  have hY (q : State d) : MemLp (Y q) 2 μ :=
    MemLp.of_bound (measurable_rootedAssignedPayoff f q).aestronglyMeasurable
      R (ae_of_all _ fun s => rootedAssignedPayoff_norm_le f hR hf q s)
  have hU : MemLp U 2 μ := (hY other).sub (hu other)
  have hrhs : Integrable rhs μ := (integrable_payoffPair (hu other) (hu a)).sub
    (integrable_payoffPair (hY other) (hY a))
  apply conditionalExitVariance_le_of_localized (mGraph := H) (mPath := P) le_sup_left hP U hU rhs hrhs
  intro C hC
  let m := μ.restrict C
  let stage n := rootedGraphCoordinates (B := B) (b := b) lineCap trailCap incompleteCap expansion rank n ⊔
    rootedPathCoordinates (B := B) lineCap trailCap incompleteCap expansion a n
  let v := (hU.restrict (s := C)).toLp U
  have hm : Monotone stage := fun _ _ hn => sup_le_sup
    (monotone_rootedGraphCoordinates _ _ _ _ _ hn) (monotone_rootedPathCoordinates _ _ _ _ _ hn)
  have hgen : (⨆ n, stage n) = P := iSup_rootedJointCoordinates _ _ _ _ _ a
  let bound := ∫ s, rhs s ∂m
  change ‖condExpL2 ℂ ℝ hP v‖ ^ 2 ≤ bound
  apply conditionalVariance_le_of_prefix_limits hP m stage hm hgen v (l := atTop)
    (fun _ : ℕ => bound) bound tendsto_const_nhds
  intro t ht
  let q : Lp ℂ 2 m := (lpMeasToLpTrimLie ℂ ℝ 2 m hP).symm t
  obtain ⟨n,S,g,hS,hg,hgAE⟩ := complexPrefixTestSpace_rooted_bounded
    (B := B) lineCap trailCap incompleteCap expansion rank hr a P (m.trim hP) t ht
  let w (s : Ω) :=
    let z := rootedPrefixObservation (B := B) lineCap trailCap incompleteCap expansion rank a n s
    g z.1 z.2
  have hq : ⇑q =ᵐ[m] w :=
    (lpTrimToLpMeas_ae_eq (𝕜 := ℝ) hP t).trans (ae_eq_of_ae_eq_trim hgAE)
  have hv : ⇑v =ᵐ[m] U := MemLp.coeFn_toLp (hU.restrict (s := C))
  have hw : MemLp w 2 m := (Lp.memLp q).ae_eq hq
  have hi : Integrable (fun s => payoffPair (U s) (w s)) m :=
    integrable_payoffPair (hU.restrict (s := C)) hw
  have hii : Integrable (fun s => payoffPair (w s) (w s)) m := integrable_payoffPair hw hw
  have hiii : Integrable rhs m := hrhs.restrict
  have hscalar := rootedProjectedScore_integral_on_graph (B := B) lineCap trailCap incompleteCap expansion
    rank hr a other hne f n C hC g (le_trans hR (le_max_left R S))
    (fun q => (hf q).trans (le_max_left R S)) (fun c path => (hg c path).trans (le_max_right R S))
    hb p rate hpos
  have hC₀ : MeasurableSet C := hH _ hC
  change (∫ s in C ∩ G, exitScore (Y a s) (Y other s) (w s) (u a s) (u other s) ∂ν) ≤ 0 at hscalar
  rw [← Measure.restrict_restrict hC₀] at hscalar
  change (∫ s, exitScore (Y a s) (Y other s) (w s) (u a s) (u other s) ∂m) ≤ 0 at hscalar
  have hterm (s : Ω) : exitScore (Y a s) (Y other s) (w s) (u a s) (u other s) =
      2 * payoffPair (U s) (w s) - payoffPair (w s) (w s) - rhs s := by
    unfold exitScore U rhs
    ring
  simp_rw [hterm] at hscalar
  have hsub := integral_sub ((hi.const_mul 2).sub hii) hiii
  simp only [Pi.sub_apply] at hsub
  rw [hsub, integral_sub (hi.const_mul 2) hii, integral_const_mul] at hscalar
  have hInner : ⟪v,q⟫_ℝ = ∫ s, payoffPair (U s) (w s) ∂m := by
    rw [L2.inner_def]
    exact integral_congr_ae (by
      filter_upwards [hv,hq] with s he he'
      rw [he,he',real_inner_complex_eq_payoffPair])
  have hSq : ‖q‖ ^ 2 = ∫ s, payoffPair (w s) (w s) ∂m := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    exact integral_congr_ae (hq.mono fun s he => by
      change ⟪q s, q s⟫_ℝ = payoffPair (w s) (w s)
      rw [he,real_inner_complex_eq_payoffPair])
  change ∃ F : ℕ → ℝ, Tendsto F atTop (𝓝 (2 * ⟪v,q⟫_ℝ - ‖q‖ ^ 2)) ∧
    ∀ᶠ n in atTop, F n ≤ bound
  refine ⟨fun _ => 2 * ⟪v,q⟫_ℝ - ‖q‖ ^ 2,tendsto_const_nhds,Eventually.of_forall fun _ => ?_⟩
  rw [hInner,hSq]
  exact sub_nonpos.mp hscalar

end LorentzMirror.Homogenization
