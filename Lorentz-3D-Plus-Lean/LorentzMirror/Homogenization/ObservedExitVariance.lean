import LorentzMirror.Homogenization.PrefixDensity
import LorentzMirror.Homogenization.ExitVariational
import LorentzMirror.Homogenization.FiniteCovariance
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2

open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace

namespace LorentzMirror.Homogenization

variable {Ω : Type*}

/-- Complex bounded cylinder step functions, viewed in the real Hilbert
space of square-integrable terminal payoffs. -/
noncomputable def complexPrefixTestSpace [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : ℕ → MeasurableSpace Ω) :
    Submodule ℝ (Lp ℂ 2 μ) :=
  Submodule.span ℝ {f | ∃ (s : Set Ω) (hs : MeasurableSet s),
    s ∈ prefixEvents m ∧ ∃ c : ℂ, f = indicatorConstLp 2 hs (measure_ne_top μ s) c}

theorem complexPrefixTestSpace_dense [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {m : ℕ → MeasurableSpace Ω}
    (hm : Monotone m) (hgen : (⨆ n, m n) = m₀) :
    Dense (complexPrefixTestSpace μ m : Set (Lp ℂ 2 μ)) := by
  let P := complexPrefixTestSpace μ m
  have hD := prefixEvents_measureDense μ hm hgen
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  intro f
  change f ∈ P.topologicalClosure
  refine Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (fun f => f ∈ P.topologicalClosure) ?_ ?_ P.isClosed_topologicalClosure f
  · intro c s hs hμ
    have h := hD.indicatorConstLp_subset_closure 2 c
    refine closure_mono ?_ (h ⟨s,hs,hμ.ne,rfl⟩)
    rintro _ ⟨t,ht,hμt,rfl⟩
    exact Submodule.subset_span ⟨t,hD.measurable t ht,ht,c,rfl⟩
  · intro f g _ _ _ hf hg
    exact P.topologicalClosure.add_mem hf hg

/-- The complex real-Hilbert pairing is the finite covariance's payoff
pairing, including its sign of complex conjugation. -/
theorem real_inner_complex_eq_payoffPair (a b : ℂ) : ⟪a, b⟫_ℝ = payoffPair a b := by
  rw [Complex.inner, payoffPair_eq_re]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.star_def]
  ring

/-- The variance of the conditional mean follows from limits of the
finite scalar inequalities on the finite-prefix test space. This uses
the observation sigma field itself, and never requires convergence of
conditional means on different finite probability spaces. -/
theorem conditionalVariance_le_of_prefix_limits
    {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) (μ : @Measure Ω m₀) [IsFiniteMeasure μ]
    (stages : ℕ → MeasurableSpace Ω) (hprefix : Monotone stages)
    (hgen : (⨆ n, stages n) = m) (u : Lp ℂ 2 μ)
    {ι : Type*} {l : Filter ι} [l.NeBot] (B : ι → ℝ) (bound : ℝ)
    (hB : Tendsto B l (𝓝 bound))
    (h : ∀ t ∈ @complexPrefixTestSpace Ω m (μ.trim hm) _ stages,
      let g := (lpMeasToLpTrimLie ℂ ℝ 2 μ hm).symm t
      ∃ F : ι → ℝ, Tendsto F l (𝓝 (2 * ⟪u, (g : Lp ℂ 2 μ)⟫_ℝ - ‖g‖ ^ 2)) ∧
        ∀ᶠ i in l, F i ≤ B i) :
    ‖condExpL2 ℂ ℝ hm u‖ ^ 2 ≤ bound := by
  let e := (lpMeasToLpTrimLie ℂ ℝ 2 μ hm).symm
  let T := @complexPrefixTestSpace Ω m (μ.trim hm) _ stages
  have hdT : Dense (T : Set (Lp ℂ 2 (μ.trim hm))) :=
    @complexPrefixTestSpace_dense Ω m (μ.trim hm) _ stages hprefix hgen
  have hd : Dense (e '' (T : Set (Lp ℂ 2 (μ.trim hm)))) :=
    e.surjective.denseRange.dense_image e.continuous hdT
  apply variance_le_of_test_limits hd (condExpL2 ℂ ℝ hm u) bound hB
  rintro g ⟨t,ht,rfl⟩
  have hue : ⟪(condExpL2 ℂ ℝ hm u : Lp ℂ 2 μ), (e t : Lp ℂ 2 μ)⟫_ℝ =
      ⟪u, (e t : Lp ℂ 2 μ)⟫_ℝ :=
    inner_condExpL2_eq_inner_fun hm u (e t) (lpMeas.aestronglyMeasurable (e t))
  change ∃ F : ι → ℝ, Tendsto F l
    (𝓝 (2 * ⟪(condExpL2 ℂ ℝ hm u : Lp ℂ 2 μ), (e t : Lp ℂ 2 μ)⟫_ℝ - ‖e t‖ ^ 2)) ∧
      ∀ᶠ i in l, F i ≤ B i
  rw [hue]
  exact h t ht

end LorentzMirror.Homogenization
