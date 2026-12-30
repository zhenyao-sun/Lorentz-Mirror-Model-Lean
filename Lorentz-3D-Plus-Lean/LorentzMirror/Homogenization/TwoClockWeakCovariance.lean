import LorentzMirror.Moments.PhysicalStoppedFourier
import LorentzMirror.Homogenization.PhysicalClockIdentification

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical Topology ENNReal NNReal unitInterval

namespace LorentzMirror.Homogenization
open Moments
noncomputable section
set_option maxHeartbeats 130000
variable {d : ℕ}

/-- Continuous increment phase from time zero, using the physical
nonnegative time chart. -/
def clockPhase (ξ : Space d) (w : Path d) (r : ℝ) : ℂ :=
  spatialPhase ξ (w r.toNNReal - w 0)

theorem continuous_clockPhase (ξ : Space d) : Continuous (fun q : Path d × ℝ => clockPhase ξ q.1 q.2) := by
  unfold clockPhase
  apply (continuous_spatialPhase ξ).comp
  apply Continuous.sub
  · exact continuous_eval.comp (show Continuous (fun q : Path d × ℝ =>
      (q.1, q.2.toNNReal)) from continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
  · exact (continuous_eval_const _).comp continuous_fst

theorem continuous_clockPhase_comp {X : Type*} [TopologicalSpace X]
    (ξ : Space d) (w : X → Path d) (t : X → ℝ) (hw : Continuous w) (ht : Continuous t) :
    Continuous (fun x => clockPhase ξ (w x) (t x)) := by
  unfold clockPhase
  apply (continuous_spatialPhase ξ).comp
  apply Continuous.sub
  · exact continuous_eval.comp (show Continuous (fun x : X => (w x,(t x).toNNReal)) from
      hw.prodMk (continuous_real_toNNReal.comp ht))
  · exact (continuous_eval_const _).comp hw

@[simp] theorem norm_clockPhase (ξ : Space d) (w : Path d) (r : ℝ) :
    ‖clockPhase ξ w r‖ = 1 := norm_spatialPhase _ _

/-- The profile of an actual continuous path law. -/
def clockPhaseProfile (μ : ProbabilityMeasure (Path d)) (ξ : Space d) (r : ℝ) : ℂ :=
  ∫ w, clockPhase ξ w r ∂(μ : Measure (Path d))

theorem continuous_clockPhaseProfile (μ : ProbabilityMeasure (Path d)) (ξ : Space d) :
    Continuous (clockPhaseProfile μ ξ) := by
  refine continuous_of_dominated (μ := (μ : Measure (Path d)))
    (F := fun r w => clockPhase ξ w r) (bound := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
  · intro r
    exact ((continuous_clockPhase ξ).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · intro r
    exact ae_of_all _ fun _ => by simp
  · exact integrable_const _
  · apply ae_of_all
    intro w
    change Continuous (fun r : ℝ => spatialPhase ξ (w r.toNNReal - w 0))
    exact (continuous_spatialPhase ξ).comp
      ((w.continuous.comp continuous_real_toNNReal).sub continuous_const)

theorem norm_clockPhaseProfile_le (μ : ProbabilityMeasure (Path d)) (ξ : Space d) (r : ℝ) :
    ‖clockPhaseProfile μ ξ r‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp

/-- Laplace uniqueness on the real and imaginary parts of the first
stopped amplitude identifies every physical-time Fourier marginal. -/
theorem clockPhaseProfile_eq_gaussian (μ : ProbabilityMeasure (Path d)) (ξ : Space d)
    (a : ℝ) (ha : 0 ≤ a)
    (hfirst : ∀ s > (0 : ℝ),
      (∫ r, clockPhaseProfile μ ξ r ∂expMeasure s) = ((s/(s+a) : ℝ) : ℂ)) :
    ∀ r ≥ 0, clockPhaseProfile μ ξ r = (Real.exp (-a*r) : ℂ) := by
  let F := clockPhaseProfile μ ξ
  have hF := continuous_clockPhaseProfile μ ξ
  have hi (s : ℝ) (hs : 0 < s) : Integrable F (expMeasure s) := by
    haveI := isProbabilityMeasure_expMeasure hs
    exact (integrable_const (1 : ℝ)).mono' hF.measurable.aestronglyMeasurable
      (ae_of_all _ (norm_clockPhaseProfile_le μ ξ))
  have hunique (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, ‖L z‖ ≤ ‖z‖) (A : ℝ)
      (hLR : ∀ x : ℝ, L (x : ℂ) = A*x) :
      ∀ r ≥ 0, L (F r) = A * Real.exp (-a*r) := by
    apply profile_eq_exponential_of_clock (L.continuous.comp hF)
      (fun r => (hL (F r)).trans (norm_clockPhaseProfile_le μ ξ r)) ha A
    intro n
    let s := (n:ℝ)+1
    have hs : 0 < s := by dsimp [s]; positivity
    have h := congrArg L (hfirst s hs)
    rw [← L.integral_comp_comm (hi s hs),hLR,expMeasure_integral_eq_density s hs,
      integral_const_mul] at h
    have he : (∫ t in Ioi 0, Real.exp (-(s*t)) * (L ∘ F) t) = A/(s+a) := by
      apply mul_left_cancel₀ hs.ne'
      simpa only [Function.comp_apply] using
        (h.trans (by ring : A * (s / (s + a)) = s * (A / (s + a))))
    simpa only [s,neg_mul,Function.comp_apply] using he
  intro r hr
  apply Complex.ext
  · change (F r).re = Real.exp (-a*r)
    simpa using hunique Complex.reCLM (fun z => by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z)
      1 (by simp) r hr
  · change (F r).im = 0
    simpa using hunique Complex.imCLM (fun z => by simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm z)
      0 (by simp) r hr

set_option maxHeartbeats 460000 in
/-- Weak path convergence may be combined with the independently
coupled geometric pair. The case of the sum evaluates one forward
displacement, rather than treating the two increments as independent. -/
theorem clockPhase_pair_integral_tendsto
    {ι : Type*} {l : Filter ι} (μ : ι → ProbabilityMeasure (Path d))
    (μlim : ProbabilityMeasure (Path d)) (hμ : Tendsto μ l (𝓝 μlim))
    (N : ι → ℕ) (hN : Tendsto N l atTop) (s : ℝ) (hs : 0 < s)
    (ξ : Space d) (sum : Bool) :
    let A (q : ℝ × ℝ) := if sum then q.1+q.2 else q.2
    let G (k : ι) := (forwardClockProbability s hs (N k)).prod (forwardClockProbability s hs (N k))
    Tendsto (fun k => ∫ q, clockPhase ξ q.1 (A q.2) ∂((μ k).prod (G k) :
        Measure (Path d × (ℝ × ℝ)))) l
      (𝓝 (∫ q, clockPhase ξ q.1 (A q.2) ∂(μlim : Measure (Path d)).prod
        ((expMeasure s).prod (expMeasure s)))) := by
  intro A G
  have hC : Continuous A := by
    unfold A
    split
    · exact continuous_fst.add continuous_snd
    · exact continuous_snd
  let test : BoundedContinuousFunction (Path d × (ℝ × ℝ)) ℂ := BoundedContinuousFunction.mkOfBound
    ⟨fun q => clockPhase ξ q.1 (A q.2),
      continuous_clockPhase_comp ξ Prod.fst (A ∘ Prod.snd) continuous_fst
        (hC.comp continuous_snd)⟩ 2 (by
        intro x y
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans_eq (by simp; norm_num))
  have hg := (forwardClockProbability_tendsto s hs).comp hN
  have hpair := (ProbabilityMeasure.continuous_prod.tendsto
    (expClockProbability s hs,expClockProbability s hs)).comp (hg.prodMk_nhds hg)
  have h := (ProbabilityMeasure.continuous_prod.tendsto
    (μlim,(expClockProbability s hs).prod (expClockProbability s hs))).comp (hμ.prodMk_nhds hpair)
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h test

/-- Once the physical first-clock marginal has been identified, the
sum-clock covariance against any subsequential law is the squared
resolvent. The two clocks are independent of the single forward path. -/
theorem clockPhase_pair_sum_integral_eq (μ : ProbabilityMeasure (Path d)) (ξ : Space d)
    (a : ℝ) (ha : 0 ≤ a)
    (hfirst : ∀ s > (0 : ℝ),
      (∫ r, clockPhaseProfile μ ξ r ∂expMeasure s) = ((s/(s+a) : ℝ) : ℂ))
    (s : ℝ) (hs : 0 < s) :
    (∫ q, clockPhase ξ q.1 (q.2.1+q.2.2) ∂(μ : Measure (Path d)).prod
      ((expMeasure s).prod (expMeasure s))) = (((s/(s+a))^2 : ℝ) : ℂ) := by
  haveI := isProbabilityMeasure_expMeasure hs
  let f (q : Path d × (ℝ × ℝ)) := clockPhase ξ q.1 (q.2.1+q.2.2)
  have hsum : Continuous (fun q : ℝ × ℝ => q.1+q.2) := continuous_fst.add continuous_snd
  have hf : Continuous (fun q : Path d × (ℝ × ℝ) => clockPhase ξ q.1 ((fun t : ℝ × ℝ => t.1+t.2) q.2)) :=
    continuous_clockPhase_comp ξ Prod.fst ((fun t : ℝ × ℝ => t.1+t.2) ∘ Prod.snd)
      continuous_fst (hsum.comp continuous_snd)
  let m := (μ : Measure (Path d)).prod ((expMeasure s).prod (expMeasure s))
  have hb : Integrable (fun _ : Path d × (ℝ × ℝ) => (1:ℝ)) m := integrable_const _
  have hi : Integrable f m :=
    hb.mono' hf.measurable.aestronglyMeasurable (ae_of_all _ fun q => le_of_eq (norm_clockPhase _ _ _))
  change (∫ q, f q ∂_) = _
  rw [integral_prod_symm f hi]
  have hp : ∀ᵐ t ∂(expMeasure s).prod (expMeasure s), 0 ≤ t.1+t.2 := by
    have hfst : ∀ᵐ t : ℝ × ℝ ∂(expMeasure s).prod (expMeasure s), 0 ≤ t.1 :=
      (measurePreserving_fst (μ := expMeasure s) (ν := expMeasure s)).quasiMeasurePreserving.ae
        (ae_expMeasure_nonnegative s hs)
    have hsnd : ∀ᵐ t : ℝ × ℝ ∂(expMeasure s).prod (expMeasure s), 0 ≤ t.2 :=
      (measurePreserving_snd (μ := expMeasure s) (ν := expMeasure s)).quasiMeasurePreserving.ae
        (ae_expMeasure_nonnegative s hs)
    filter_upwards [hfst,hsnd] with t h₁ h₂
    exact add_nonneg h₁ h₂
  calc
    _ = ∫ q : ℝ × ℝ, (Real.exp (-a*(q.1+q.2)) : ℂ) ∂(expMeasure s).prod (expMeasure s) :=
      integral_congr_ae (hp.mono fun q hq => clockPhaseProfile_eq_gaussian μ ξ a ha hfirst _ hq)
    _ = _ := by
      rw [integral_complex_ofReal,physical_exponentialPair_gaussian s a hs ha]

/-- The first clock readout embedded in the joint product is precisely
the one-time Laplace transform of the path profile. -/
theorem clockPhase_pair_second_integral_eq (μ : ProbabilityMeasure (Path d)) (ξ : Space d)
    (s : ℝ) (hs : 0 < s) :
    (∫ q, clockPhase ξ q.1 q.2.2 ∂(μ : Measure (Path d)).prod
      ((expMeasure s).prod (expMeasure s))) =
      ∫ r, clockPhaseProfile μ ξ r ∂expMeasure s := by
  haveI : IsProbabilityMeasure (expMeasure s) := isProbabilityMeasure_expMeasure hs
  let f (q : Path d × (ℝ × ℝ)) := clockPhase ξ q.1 q.2.2
  have hc : Continuous (fun q : Path d × (ℝ × ℝ) => clockPhase ξ q.1 q.2.2) :=
    continuous_clockPhase_comp ξ Prod.fst (Prod.snd ∘ Prod.snd) continuous_fst
      ((continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ)).comp continuous_snd)
  let m := (μ : Measure (Path d)).prod ((expMeasure s).prod (expMeasure s))
  have hb : Integrable (fun _ : Path d × (ℝ × ℝ) => (1:ℝ)) m := integrable_const _
  have hi : Integrable f m :=
    hb.mono' hc.measurable.aestronglyMeasurable (ae_of_all _ fun q => le_of_eq (norm_clockPhase _ _ _))
  change (∫ q, f q ∂_) = _
  rw [integral_prod_symm f hi]
  change (∫ r : ℝ × ℝ, clockPhaseProfile μ ξ r.2 ∂(expMeasure s).prod (expMeasure s)) = _
  rw [← integral_map measurable_snd.aemeasurable]
  · rw [(measurePreserving_snd (μ := expMeasure s) (ν := expMeasure s)).map_eq]
  · exact (continuous_clockPhaseProfile μ ξ).measurable.aestronglyMeasurable

/-- On any weak cluster of the same path laws, the one-clock limits
determine the two-clock limit. The path in both evaluations is the
same random path. -/
theorem clockPhase_pair_sum_tendsto_of_first_of_weak
    {ι : Type*} {l : Filter ι} [l.NeBot] (μ : ι → ProbabilityMeasure (Path d))
    (μlim : ProbabilityMeasure (Path d)) (hμ : Tendsto μ l (𝓝 μlim))
    (N : ι → ℕ) (hN : Tendsto N l atTop) (ξ : Space d) (a : ℝ) (ha : 0 ≤ a)
    (hfirst : ∀ s (hs : 0 < s),
      Tendsto (fun k => ∫ q, clockPhase ξ q.1 q.2.2 ∂((μ k).prod
        ((forwardClockProbability s hs (N k)).prod (forwardClockProbability s hs (N k))) :
        Measure (Path d × (ℝ × ℝ)))) l (𝓝 ((s/(s+a) : ℝ) : ℂ)))
    (s : ℝ) (hs : 0 < s) :
    Tendsto (fun k => ∫ q, clockPhase ξ q.1 (q.2.1+q.2.2) ∂((μ k).prod
      ((forwardClockProbability s hs (N k)).prod (forwardClockProbability s hs (N k))) :
      Measure (Path d × (ℝ × ℝ)))) l (𝓝 (((s/(s+a))^2 : ℝ) : ℂ)) := by
  have hprof (r : ℝ) (hr : 0 < r) :
      (∫ t, clockPhaseProfile μlim ξ t ∂expMeasure r) = ((r/(r+a) : ℝ) : ℂ) := by
    have ht := clockPhase_pair_integral_tendsto μ μlim hμ N hN r hr ξ false
    simp only [Bool.false_eq_true, ite_false,clockPhase_pair_second_integral_eq μlim ξ r hr] at ht
    exact tendsto_nhds_unique ht (hfirst r hr)
  have ht := clockPhase_pair_integral_tendsto μ μlim hμ N hN s hs ξ true
  simpa only [ite_true,clockPhase_pair_sum_integral_eq μlim ξ a ha hprof s hs] using ht

/-- Tight path laws yield the full two-clock limit once all first-clock
amplitudes are supplied. The compactness argument uses the same path
law for every clock rate. -/
theorem clockPhase_pair_sum_tendsto_of_first_of_compact
    (μ : ℕ → ProbabilityMeasure (Path d))
    (S : Set (ProbabilityMeasure (Path d))) (hS : IsCompact S)
    (hmem : ∀ᶠ N in atTop, μ N ∈ S)
    (ξ : Space d) (a : ℝ) (ha : 0 ≤ a)
    (hfirst : ∀ s (hs : 0 < s),
      Tendsto (fun N => ∫ q, clockPhase ξ q.1 q.2.2 ∂((μ N).prod
        ((forwardClockProbability s hs N).prod (forwardClockProbability s hs N)) :
        Measure (Path d × (ℝ × ℝ)))) atTop (𝓝 ((s/(s+a) : ℝ) : ℂ)))
    (s : ℝ) (hs : 0 < s) :
    Tendsto (fun N => ∫ q, clockPhase ξ q.1 (q.2.1+q.2.2) ∂((μ N).prod
      ((forwardClockProbability s hs N).prod (forwardClockProbability s hs N)) :
      Measure (Path d × (ℝ × ℝ)))) atTop (𝓝 (((s/(s+a))^2 : ℝ) : ℂ)) := by
  let t := (((s/(s+a))^2 : ℝ) : ℂ)
  let f (N : ℕ) := ∫ q, clockPhase ξ q.1 (q.2.1+q.2.2) ∂((μ N).prod
    ((forwardClockProbability s hs N).prod (forwardClockProbability s hs N)) :
    Measure (Path d × (ℝ × ℝ)))
  change Tendsto f atTop (𝓝 t)
  by_contra hn
  obtain ⟨U,hU,hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  let L₀ := atTop ⊓ 𝓟 (f ⁻¹' U)ᶜ
  haveI : L₀.NeBot := frequently_mem_iff_neBot.mp hfreq
  have hmem₀ : ∀ᶠ N in L₀, μ N ∈ S := hmem.filter_mono inf_le_left
  obtain ⟨μlim,_,hcluster⟩ := hS.exists_mapClusterPt_of_frequently hmem₀.frequently
  let L := L₀ ⊓ comap μ (𝓝 μlim)
  haveI : L.NeBot := neBot_inf_comap_iff_map.mpr (by rw [inf_comm]; exact hcluster)
  have hL : L ≤ atTop := inf_le_left.trans inf_le_left
  have hμ : Tendsto μ L (𝓝 μlim) := tendsto_iff_comap.mpr inf_le_right
  have ht := clockPhase_pair_sum_tendsto_of_first_of_weak μ μlim hμ id hL ξ a ha
    (fun r hr => (hfirst r hr).mono_left hL) s hs
  have hf : ∀ᶠ N in L, f N ∈ U := ht.eventually_mem hU
  have hnf : ∀ᶠ N in L, f N ∉ U :=
    (show L ≤ 𝓟 (f ⁻¹' U)ᶜ from inf_le_left.trans inf_le_right) (mem_principal.mpr (fun _ h => h))
  exact (hf.and hnf).exists.elim fun _ h => h.2 h.1

end
end LorentzMirror.Homogenization
