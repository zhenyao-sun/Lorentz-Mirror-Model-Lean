import LorentzMirror.Homogenization.RootedHierarchicalVariance
import LorentzMirror.Homogenization.RootedConditionalMean
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

open MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

set_option maxHeartbeats 550000 in
/-- Distinct actual sources have nonpositive graph-conditional
covariance of the two true exit payoffs after centering by their
physical harmonic walk means. -/
theorem actualExitResidual_conditional_covariance_le
    (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (a other : State d) (hne : a ≠ other)
    (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ q, ‖f q‖ ≤ R)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    let μ := (rootedSignedLaw b d p rate).restrict
      {s | rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank other s}
    let H := rootedHierarchicalGraphSigma (B := B) (b := b) lineCap trailCap incompleteCap expansion rank
    let u (q : State d) (s : RootedSignedSample b d) := reportedWalkMean q f
      (rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s)
    let Y (q : State d) := rootedAssignedPayoff (b := b) f q
    μ[fun s => payoffPair (Y other s-u other s) (Y a s-u a s) | H] ≤ᵐ[μ] 0 := by
  intro μ H u Y
  letI : MeasurableSpace (RootedSignedSample b d) := Prod.instMeasurableSpace
  let ν := rootedSignedLaw b d p rate
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν rootedSignedLaw; infer_instance
  let _ : IsFiniteMeasure μ := by dsimp only [μ]; infer_instance
  have hH : H ≤ (inferInstance : MeasurableSpace (RootedSignedSample b d)) :=
    rootedHierarchicalGraphSigma_le (B := B) (b := b) lineCap trailCap incompleteCap expansion rank
  have hm (q : State d) : Measurable[H] (u q) := by
    exact (measurable_rootedGraphWalkMean (B := B) (b := b)
      lineCap trailCap incompleteCap expansion rank q f).mono le_sup_right le_rfl
  have hu (q : State d) : MemLp (u q) 2 μ :=
    MemLp.of_bound ((hm q).mono hH le_rfl).aestronglyMeasurable R
      (ae_of_all _ fun s => reportedWalkMean_norm_le f hR hf q _)
  have hY (q : State d) : MemLp (Y q) 2 μ :=
    MemLp.of_bound (measurable_rootedAssignedPayoff f q).aestronglyMeasurable R
      (ae_of_all _ fun s => rootedAssignedPayoff_norm_le f hR hf q s)
  have hother : μ[Y other | H] =ᵐ[μ] u other :=
    rootedConditionalMean_eq_reportedWalkMean_on_twoSources (B := B) lineCap trailCap
      incompleteCap expansion rank hr a other f hR hf hb p rate hpos
  have ha : μ[Y a | H] =ᵐ[μ] u a := by
    have hs := rootedConditionalMean_eq_reportedWalkMean_on_twoSources (B := B)
      lineCap trailCap incompleteCap expansion rank hr other a f hR hf hb p rate hpos
    simpa only [μ,and_comm] using hs
  let U (q : State d) : RootedSignedSample b d → ℂ := fun s => Y q s - u q s
  have hU (q : State d) := (hY q).sub (hu q)
  have hZero (q : State d) (hq : μ[Y q | H] =ᵐ[μ] u q) : μ[U q | H] =ᵐ[μ] 0 := by
    have he := condExp_sub ((hY q).integrable (by norm_num)) ((hu q).integrable (by norm_num)) H
    have humean := condExp_of_stronglyMeasurable hH (hm q).stronglyMeasurable
      ((hu q).integrable (by norm_num))
    filter_upwards [he,hq] with s hs hv
    change μ[Y q - u q | H] s = 0
    rw [hs]
    change μ[Y q | H] s - μ[u q | H] s = 0
    rw [hv,humean,sub_self]
  let bil : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
    ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp Complex.reCLM Complex.reCLM) +
      ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp Complex.imCLM Complex.imCLM)
  have hbEq (v w : ℂ) : bil v w = payoffPair v w := by
    simp [bil,payoffPair]
  let g (s : RootedSignedSample b d) := payoffPair (u other s) (U a s)
  let k (s : RootedSignedSample b d) := payoffPair (U other s) (u a s)
  have hgi : Integrable g μ := integrable_payoffPair (hu other) (hU a)
  have hki : Integrable k μ := integrable_payoffPair (hU other) (hu a)
  have hg : μ[g | H] =ᵐ[μ] 0 := by
    have hpull := condExp_bilin_of_aestronglyMeasurable_left
      (m := H) bil
      (hm other).aestronglyMeasurable
      (show Integrable (fun s => bil (u other s) (U a s)) μ from by
        simp only [hbEq]; exact hgi)
      ((hU a).integrable (by norm_num))
    have hpull' : μ[g | H] =ᵐ[μ] fun s => payoffPair (u other s) (μ[U a | H] s) := by
      simpa only [g,hbEq] using hpull
    filter_upwards [hpull',hZero a ha] with s hs hz
    change μ[g | H] s = 0
    rw [hs,hz]
    change payoffPair (u other s) 0 = 0
    simp [payoffPair]
  have hk : μ[k | H] =ᵐ[μ] 0 := by
    have hpull := condExp_bilin_of_aestronglyMeasurable_right
      (m := H) bil
      (hm a).aestronglyMeasurable
      (show Integrable (fun s => bil (U other s) (u a s)) μ from by
        simp only [hbEq]; exact hki)
      ((hU other).integrable (by norm_num))
    have hpull' : μ[k | H] =ᵐ[μ] fun s => payoffPair (μ[U other | H] s) (u a s) := by
      simpa only [k,hbEq] using hpull
    filter_upwards [hpull',hZero other hother] with s hs hz
    change μ[k | H] s = 0
    rw [hs,hz]
    change payoffPair 0 (u a s) = 0
    simp [payoffPair]
  let Q (s : RootedSignedSample b d) := payoffPair (U other s) (U a s)
  let rhs (s : RootedSignedSample b d) := payoffPair (u other s) (u a s) - payoffPair (Y other s) (Y a s)
  have hvar := rootedHierarchicalConditionalVariance_le (B := B) lineCap trailCap incompleteCap
    expansion rank hr a other hne f hR hf hb p rate hpos
  have hrhs : 0 ≤ᵐ[μ] μ[rhs | H] := by
    refine (condExp_nonneg (m := H) ?_).trans hvar
    exact ae_of_all _ fun s => sq_nonneg _
  have hsum : Q = -rhs - g - k := by
    funext s
    simp only [Q,rhs,g,k,U,Pi.sub_apply,Pi.neg_apply,payoffPair,Complex.sub_re,Complex.sub_im]
    ring
  have hi : Integrable rhs μ := (integrable_payoffPair (hu other) (hu a)).sub
    (integrable_payoffPair (hY other) (hY a))
  rw [show (fun s => payoffPair (Y other s-u other s) (Y a s-u a s)) = Q from rfl,hsum]
  have hSub₁ := condExp_sub (f := -rhs) (g := g) hi.neg hgi H
  have hSub₂ := condExp_sub (f := -rhs - g) (g := k) (hi.neg.sub hgi) hki H
  filter_upwards [hrhs,hg,hk,condExp_neg rhs H,hSub₁,hSub₂] with s hs hgs hks hn h₁ h₂
  rw [h₂]
  change μ[-rhs-g | H] s - μ[k | H] s ≤ 0
  rw [h₁]
  change μ[-rhs | H] s - μ[g | H] s - μ[k | H] s ≤ 0
  rw [hn,hgs,hks]
  simpa using hs

end LorentzMirror.Homogenization
