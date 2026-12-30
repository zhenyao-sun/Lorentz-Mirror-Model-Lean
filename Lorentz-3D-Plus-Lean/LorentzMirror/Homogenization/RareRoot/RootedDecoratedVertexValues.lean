import LorentzMirror.Homogenization.RareRoot.RootedDecoratedHarmonic
import LorentzMirror.Homogenization.RareRoot.PlantedDecorationIncidence

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory Filter
open scoped Classical ENNReal NNReal unitInterval Topology BoundedContinuousFunction

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero b] [NeZero B]
set_option synthInstance.maxSize 512

private theorem rootedJointDecoration_zero_test
    (p : ℝ) (rank : State d → ℕ) (root : State d)
    (hθ : environmentLaw d p {ω | Nonreturning ω root} ≠ 0)
    (L M K h : ℝ) (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (payoffs : ℕ → State d → ℂ) (hf : ∀ n a, ‖payoffs n a‖ ≤ 1)
    (centers : ℕ → RootedSignedSample b d → ℂ) (hc : ∀ n z, ‖centers n z‖ ≤ 1)
    (hm : ∀ n, Measurable (centers n)) (law : ProbabilityMeasure (RootedDecorationSpace b d))
    (hlim :
      let μ (n : ℕ) : ProbabilityMeasure (RootedSignedSample b d) :=
        ⟨escapingSignedPalm p (rates n) root rank,
          escapingSignedPalm_isProbability p (rates n) (hpos n) root rank hθ⟩
      Tendsto (fun n => (μ n).map (rootedJointDecoration (B := B) L M K h rank root
        (payoffs n) (hf n) (centers n) (hc n))) atTop (𝓝 law))
    (F : RootedDecorationSpace b d →ᵇ ℝ≥0)
    (hF : ∀ n z, F (rootedJointDecoration (B := B) L M K h rank root
        (payoffs n) (hf n) (centers n) (hc n) z) = 0) :
    ∀ᵐ z ∂law.toMeasure, F z = 0 := by
  let μ (n : ℕ) : ProbabilityMeasure (RootedSignedSample b d) :=
    ⟨escapingSignedPalm p (rates n) root rank,
      escapingSignedPalm_isProbability p (rates n) (hpos n) root rank hθ⟩
  let record (n : ℕ) := rootedJointDecoration (B := B) L M K h rank root
    (payoffs n) (hf n) (centers n) (hc n)
  have hFm : Measurable (fun z : RootedDecorationSpace b d => (F z : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp F.continuous.measurable
  have hint (n : ℕ) : (∫⁻ z, (F z : ℝ≥0∞) ∂((μ n).map (record n)).toMeasure) = 0 := by
    change (∫⁻ z, (F z : ℝ≥0∞) ∂Measure.map (record n) (μ n).toMeasure) = 0
    rw [lintegral_map hFm (measurable_rootedJointDecoration L M K h rank root _ _ _ _ (hm n))]
    change (∫⁻ z, (F (record n z) : ℝ≥0∞) ∂(μ n).toMeasure) = 0
    simp [record,hF]
  have ht := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hlim F
  have hz : (∫⁻ z, (F z : ℝ≥0∞) ∂law.toMeasure) = 0 :=
    tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n => (hint n).symm)
  filter_upwards [(lintegral_eq_zero_iff hFm).mp hz] with z hz
  exact ENNReal.coe_eq_zero.mp hz

private theorem continuous_rootedDecorationValue (a : PhysicalDart d) :
    Continuous (fun z : RootedDecorationSpace b d => (z.2.2 a : ℂ)) :=
  continuous_subtype_val.comp ((continuous_apply a).comp continuous_snd.snd)

private theorem chartWalkMean_incoming_eq_all (A : PortWalkChart d)
    (x : Site d) (q v : Port d) (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) :
    chartWalkMean A (.inl (x,q)) f = chartWalkMean A (.inl (x,v)) f := by
  by_cases hh : (A.outgoing x).Nonempty
  · exact chartWalkMean_congr_incoming _ _ _ _ _ (by norm_num) hf hh
  · have he : A.outgoing x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hh
    have hz (p : Port d) : chartWalkMean A (.inl (x,p)) f = 0 := by
      have hhead (coins : ℕ → PortCoin d) (n : ℕ) :
          A.headAt (.inl (x,p)) coins n = .inl (x,p) := by
        induction n with
        | zero => rfl
        | succ j ih =>
          simp [PortWalkChart.headAt,ih,PortWalkChart.nextHead,he,selectPhysicalPort]
      have hpay (coins : ℕ → PortCoin d) : chartExitPayoff A (.inl (x,p)) f coins = 0 := by
        simp [chartExitPayoff,hhead]
      simp [chartWalkMean,hpay]
    rw [hz q,hz v]

/-- The finite graph values agree on all incoming labels of one
retained vertex. An observed outward root arrow has equal values
at its terminal tail and its core head. Both facts are closed under
the same decorated weak convergence used for the energy. -/
theorem rootedJointDecoration_limit_vertexValues
    (p : ℝ) (rank : State d → ℕ) (root : State d)
    (hθ : environmentLaw d p {ω | Nonreturning ω root} ≠ 0)
    (L M K h : ℝ) (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (payoffs : ℕ → State d → ℂ) (hf : ∀ n a, ‖payoffs n a‖ ≤ 1)
    (centers : ℕ → RootedSignedSample b d → ℂ) (hc : ∀ n z, ‖centers n z‖ ≤ 1)
    (hm : ∀ n, Measurable (centers n)) (law : ProbabilityMeasure (RootedDecorationSpace b d))
    (hlim :
      let μ (n : ℕ) : ProbabilityMeasure (RootedSignedSample b d) :=
        ⟨escapingSignedPalm p (rates n) root rank,
          escapingSignedPalm_isProbability p (rates n) (hpos n) root rank hθ⟩
      Tendsto (fun n => (μ n).map (rootedJointDecoration (B := B) L M K h rank root
        (payoffs n) (hf n) (centers n) (hc n))) atTop (𝓝 law)) :
    ∀ᵐ z ∂law.toMeasure,
      (∀ (x : Site d) (q v : Port d), z.2.2 (.inl (x,q)) = z.2.2 (.inl (x,v))) ∧
      ∀ (side : Bool) (h : State d),
        z.2.1 (rootedArrivalFlag (.inr (plantedTerminalName root side)) (.inl h)) = 1 →
          z.2.2 (.inr (plantedTerminalName root side)) = z.2.2 (.inl h) := by
  have hc₁ (x : Site d) (q v : Port d) :
      ∀ᵐ z ∂law.toMeasure, z.2.2 (.inl (x,q)) = z.2.2 (.inl (x,v)) := by
    let F : RootedDecorationSpace b d →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfCompact
      ⟨fun z => ‖(z.2.2 (.inl (x,q)) : ℂ) - (z.2.2 (.inl (x,v)) : ℂ)‖₊,
        continuous_nnnorm.comp ((continuous_rootedDecorationValue (.inl (x,q))).sub
          (continuous_rootedDecorationValue (.inl (x,v))))⟩
    have hz := rootedJointDecoration_zero_test p rank root hθ L M K h rates hpos payoffs hf
      centers hc hm law hlim F (fun i z => by
        change ‖(chartWalkMean _ (.inl (x,q)) (payoffs i) - centers i z) -
          (chartWalkMean _ (.inl (x,v)) (payoffs i) - centers i z)‖₊ = 0
        rw [chartWalkMean_incoming_eq_all _ x q v _ (hf i),sub_self,nnnorm_zero])
    filter_upwards [hz] with z hz
    exact Subtype.ext (sub_eq_zero.mp (nnnorm_eq_zero.mp hz))
  have hc₂ (side : Bool) (head : State d) :
      ∀ᵐ z ∂law.toMeasure,
        z.2.1 (rootedArrivalFlag (.inr (plantedTerminalName root side)) (.inl head)) = 1 →
          z.2.2 (.inr (plantedTerminalName root side)) = z.2.2 (.inl head) := by
    let t := plantedTerminalName root side
    let j := rootedArrivalFlag (.inr t) (.inl head)
    let F₀ (z : RootedDecorationSpace b d) :=
      if z.2.1 j = 1 then ‖(z.2.2 (.inr t) : ℂ) - (z.2.2 (.inl head) : ℂ)‖₊ else 0
    have hcl : IsClopen {z : RootedDecorationSpace b d | z.2.1 j = 1} := by
      have hv : Continuous (fun z : RootedDecorationSpace b d => z.2.1 j) :=
        (continuous_apply j).comp continuous_snd.fst
      exact ⟨(isClosed_discrete {1}).preimage hv,(isOpen_discrete {1}).preimage hv⟩
    let F : RootedDecorationSpace b d →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfCompact
      ⟨F₀,Continuous.if (by rw [hcl.frontier_eq]; simp)
        (continuous_nnnorm.comp ((continuous_rootedDecorationValue (.inr t)).sub
          (continuous_rootedDecorationValue (.inl head)))) continuous_const⟩
    have hz := rootedJointDecoration_zero_test p rank root hθ L M K h rates hpos payoffs hf
      centers hc hm law hlim F (fun i z => by
        change F₀ _ = _
        unfold F₀
        split_ifs with hflag
        · have hh := (rootedDecorationFlag_arrival_iff (B := B) L M K h rank z (.inr t) (.inl head)).mp hflag
          have ht : t = root ∨ t = reverseState root := by cases side <;> simp [t,plantedTerminalName]
          change ‖(rootedObservedWalkValue (B := B) L M K h rank root (payoffs i) (.inr t) z -
              centers i z) - (rootedObservedWalkValue (B := B) L M K h rank root (payoffs i) (.inl head) z -
              centers i z)‖₊ = 0
          simp [rootedObservedWalkValue,ht,hh.2]
        · rfl)
    filter_upwards [hz] with z hz hflag
    change F₀ z = 0 at hz
    rw [show F₀ z = ‖(z.2.2 (.inr t) : ℂ) - (z.2.2 (.inl head) : ℂ)‖₊ from ite_eq_left hflag] at hz
    exact Subtype.ext (sub_eq_zero.mp (nnnorm_eq_zero.mp hz))
  exact (ae_all_iff.mpr fun x => ae_all_iff.mpr fun q => ae_all_iff.mpr fun v => hc₁ x q v).and
    (ae_all_iff.mpr fun side => ae_all_iff.mpr fun head => hc₂ side head)

/-- The complete core-star equation with each physical port counted
once, passing to the same joint weak limit. -/
theorem rootedJointDecoration_limit_uniform_coreStar
    (p : ℝ) (rank : State d → ℕ) (root : State d)
    (hθ : environmentLaw d p {ω | Nonreturning ω root} ≠ 0)
    (L M K h : ℝ) (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (payoffs : ℕ → State d → ℂ) (hf : ∀ n a, ‖payoffs n a‖ ≤ 1)
    (centers : ℕ → RootedSignedSample b d → ℂ) (hc : ∀ n z, ‖centers n z‖ ≤ 1)
    (hm : ∀ n, Measurable (centers n)) (law : ProbabilityMeasure (RootedDecorationSpace b d))
    (hlim :
      let μ (n : ℕ) : ProbabilityMeasure (RootedSignedSample b d) :=
        ⟨escapingSignedPalm p (rates n) root rank,
          escapingSignedPalm_isProbability p (rates n) (hpos n) root rank hθ⟩
      Tendsto (fun n => (μ n).map (rootedJointDecoration (B := B) L M K h rank root
        (payoffs n) (hf n) (centers n) (hc n))) atTop (𝓝 law)) :
    ∀ᵐ z ∂law.toMeasure, ∀ (v : State d) (S : Finset (Port d)) (head : Port d → State d),
      decoratedCoreStar v S head z →
        (∑ q ∈ S, ((z.2.2 (.inl v) : ℂ) - (z.2.2 (.inl (head q)) : ℂ))) = 0 := by
  apply ae_all_iff.mpr
  intro v
  apply ae_all_iff.mpr
  intro S
  apply ae_all_iff.mpr
  intro head
  let F₀ (z : RootedDecorationSpace b d) :=
    if decoratedCoreStar v S head z then
      ‖∑ q ∈ S, ((z.2.2 (.inl v) : ℂ) - (z.2.2 (.inl (head q)) : ℂ))‖₊ else 0
  let F : RootedDecorationSpace b d →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfCompact
    ⟨F₀,Continuous.if (by rw [(isClopen_decoratedCoreStar (b := b) v S head).frontier_eq]; simp)
      (continuous_nnnorm.comp (continuous_finsetSum _ fun q _ =>
        (continuous_rootedDecorationValue (.inl v)).sub (continuous_rootedDecorationValue (.inl (head q)))))
      continuous_const⟩
  have hzero := rootedJointDecoration_zero_test p rank root hθ L M K h rates hpos payoffs hf
    centers hc hm law hlim F (fun i z => by
      let A := rootedInfiniteChart (B := B) L M K h rank z
      change F₀ _ = _
      unfold F₀
      split_ifs with hg
      · by_cases hS : S.Nonempty
        · have hOut : A.outgoing v.1 = S := by
            ext a
            exact (rootedDecorationFlag_outgoing_iff (B := B) L M K h rank z (.inl (v.1,a))).symm.trans (hg.1 a)
          have ha (a : Port d) (ha : a ∈ S) : A.jumpEnd (v.1,a) = .inl (head a) :=
            ((rootedDecorationFlag_arrival_iff (B := B) L M K h rank z _ _).mp (hg.2 a ha)).2
          have hmean := chartWalkMean_uniform_ports A v.1 v.2 (payoffs i) (by norm_num) (hf i)
            (hOut.symm ▸ hS)
          rw [hOut] at hmean
          have hhead :
              (∑ q ∈ S, chartWalkMean A (A.jumpEnd (v.1,q)) (payoffs i)) =
                ∑ q ∈ S, chartWalkMean A (.inl (head q)) (payoffs i) :=
            Finset.sum_congr rfl fun a ha' => by rw [ha a ha']
          rw [hhead] at hmean
          have hc' : (S.card : ℂ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
          have hmul := (eq_div_iff hc').mp hmean
          change ‖∑ q ∈ S, ((chartWalkMean A (.inl v) (payoffs i) - centers i z) -
            (chartWalkMean A (.inl (head q)) (payoffs i) - centers i z))‖₊ = 0
          simp_rw [sub_sub_sub_cancel_right]
          rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_comm (S.card : ℂ),hmul,sub_self,nnnorm_zero]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
          simp
      · rfl)
  filter_upwards [hzero] with z hz hstar
  change F₀ z = 0 at hz
  unfold F₀ at hz
  rw [ite_eq_left hstar] at hz
  exact nnnorm_eq_zero.mp hz

end LorentzMirror.Homogenization
