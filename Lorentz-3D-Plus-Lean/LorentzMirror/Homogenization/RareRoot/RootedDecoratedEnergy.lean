import LorentzMirror.Homogenization.RareRoot.RootedDecoratedLimit
import LorentzMirror.Homogenization.RareRoot.GroundedChargeCapOne

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory Filter
open scoped Classical ENNReal NNReal unitInterval Topology BoundedContinuousFunction

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero b] [NeZero B]
set_option synthInstance.maxSize 512
set_option maxHeartbeats 500000

/-- Squared energy on a single oriented core-to-core edge, with zero
cost when that exact named edge flag is absent. -/
noncomputable def decoratedCoreEdgeCost (a : State d × State d) (z : RootedDecorationSpace b d) :
    ℝ≥0 :=
  let flag := rootedArrivalFlag (.inl a.1) (.inl a.2)
  if z.2.1 flag = 1 then
    (Complex.normSq ((z.2.2 (.inl a.2) : ℂ) - (z.2.2 (.inl a.1) : ℂ))).toNNReal
  else 0

theorem continuous_decoratedCoreEdgeCost (a : State d × State d) :
    Continuous (decoratedCoreEdgeCost (b := b) a) := by
  let flag := rootedArrivalFlag (.inl a.1) (.inl a.2)
  have hg : Continuous (fun z : RootedDecorationSpace b d => z.2.1 flag) :=
    (continuous_apply flag).comp continuous_snd.fst
  have hv (s : State d) :
      Continuous (fun z : RootedDecorationSpace b d => (z.2.2 (.inl s) : ℂ)) :=
    continuous_subtype_val.comp ((continuous_apply (Sum.inl s : PhysicalDart d)).comp continuous_snd.snd)
  change Continuous (fun z : RootedDecorationSpace b d => if z.2.1 flag = 1 then
    (Complex.normSq ((z.2.2 (.inl a.2) : ℂ) - (z.2.2 (.inl a.1) : ℂ))).toNNReal else 0)
  have hc : IsClopen {z : RootedDecorationSpace b d | z.2.1 flag = 1} :=
    ⟨(isClosed_discrete {1}).preimage hg,(isOpen_discrete {1}).preimage hg⟩
  exact Continuous.if (by rw [hc.frontier_eq]; simp)
    (continuous_real_toNNReal.comp (Complex.continuous_normSq.comp ((hv a.2).sub (hv a.1))))
    continuous_const

theorem decoratedCoreEdgeCost_le (a : State d × State d) (z : RootedDecorationSpace b d) :
    decoratedCoreEdgeCost a z ≤ 16 := by
  unfold decoratedCoreEdgeCost
  dsimp only
  split
  · have h₁ := mem_closedBall_zero_iff.mp (z.2.2 (.inl a.1)).property
    have h₂ := mem_closedBall_zero_iff.mp (z.2.2 (.inl a.2)).property
    have hs : ‖(z.2.2 (.inl a.2) : ℂ) - (z.2.2 (.inl a.1) : ℂ)‖ ≤ 4 :=
      (norm_sub_le (z.2.2 (.inl a.2) : ℂ) (z.2.2 (.inl a.1) : ℂ)).trans (by linarith)
    rw [Real.toNNReal_le_iff_le_coe]
    change Complex.normSq _ ≤ (16 : ℝ)
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg ((z.2.2 (.inl a.2) : ℂ) - (z.2.2 (.inl a.1) : ℂ))]
  · norm_num

/-- For a finite collection of witnessed named edges, the decorated
energy is dominated by the true stationary coarse energy on a window
containing their tail sites. Centering cancels exactly. -/
theorem decoratedCoreEdges_le_coarse (L M K h : ℝ) (rank : State d → ℕ)
    (root : State d) (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (center : RootedSignedSample b d → ℂ) (hc : ∀ z, ‖center z‖ ≤ 1)
    (z : RootedSignedSample b d) (scale : ℕ) (J : Finset (State d × State d))
    (hJ : ∀ j ∈ J, cellWithin (4*scale) (gridCellIndex B j.1.1) 0) :
    (∑ a ∈ J, (decoratedCoreEdgeCost a (rootedJointDecoration (B := B) L M K h rank root
        f hf center hc z) : ℝ≥0∞)) ≤ rootedInfiniteCoarseEnergy (B := B) L M K h rank f scale z := by
  let names (a : State d × State d) : Prop :=
    rootedInfiniteArrowName (B := B) L M K h rank z (.inl a.1) ∧
      rootedInfiniteArrowEnd (B := B) L M K h z (.inl a.1) = .inl a.2
  let T := J.filter names
  let tail (a : State d × State d) : PhysicalDart d := .inl a.1
  let A := rootedInfiniteChart (B := B) L M K h rank z
  let E (a : PhysicalDart d) :=
    if rootedInfiniteArrowName (B := B) L M K h rank z a then
      let c := rootedInfiniteArrowEnd (B := B) L M K h z a
      if cellWithin (4*scale) (gridCellIndex B (namedChargeSite a)) 0 ∨
          cellWithin (4*scale) (gridCellIndex B (namedChargeSite c)) 0 then
        ENNReal.ofReal (Complex.normSq (groundedChartValue A f c - groundedChartValue A f a))
      else 0 else 0
  have hcost (a : State d × State d) (ha : a ∈ J) :
      (decoratedCoreEdgeCost a (rootedJointDecoration (B := B) L M K h rank root f hf center hc z) : ℝ≥0∞)
        = if names a then E (tail a) else 0 := by
    unfold decoratedCoreEdgeCost
    change ((if rootedFlagBit (names a) = 1 then
      (Complex.normSq (((chartWalkMean A (.inl a.2) f) - center z) -
        ((chartWalkMean A (.inl a.1) f) - center z))).toNNReal else 0 : ℝ≥0) : ℝ≥0∞) = _
    by_cases hn : names a
    · have hh : cellWithin (4*scale) (gridCellIndex B (namedChargeSite (tail a))) 0 := hJ a ha
      simp only [rootedFlagBit, hn, ite_true,
        E, tail, hn.1, hn.2, hh, true_or, ENNReal.ofReal, groundedChartValue]
      congr 3
      abel
    · simp [rootedFlagBit,hn]
  have hi : ∀ a ∈ T, ∀ c ∈ T, tail a = tail c → a = c := by
    intro a ha c hc he
    have ha' := (Finset.mem_filter.mp ha).2.2
    have hc' := (Finset.mem_filter.mp hc).2.2
    apply Prod.ext (Sum.inl.inj he)
    exact Sum.inl.inj (ha'.symm.trans (by rw [show (.inl a.1 : PhysicalDart d) = .inl c.1 from he]; exact hc'))
  calc
    _ = ∑ a ∈ T, E (tail a) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl hcost
    _ = ∑ a ∈ T.image tail, E a := (Finset.sum_image hi).symm
    _ ≤ ∑' a, E a := ENNReal.sum_le_tsum _

/-- A weak limit of the actual original-law decorated records has
finite expected total core-to-core energy. The proof tests finite
physical edge sets and removes the cap-one exceptional events. -/
theorem rootedJointDecoration_limit_coreEnergy_le
    (p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (r : PositiveRootSlot d) (hrCell : r.1 ∈ CutVolume.cellSites 0 B)
    (hθ : environmentLaw d p {ω | Nonreturning ω r.state} ≠ 0)
    (L M K h : ℝ) (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hrates : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (k : Fin d → ℝ) (ε : ℕ → ℝ)
    (centers : ℕ → RootedSignedSample b d → ℂ) (hc : ∀ n z, ‖centers n z‖ ≤ 1)
    (hm : ∀ n, Measurable (centers n))
    (law : ProbabilityMeasure (RootedDecorationSpace b d))
    (hlim :
      let μ (n : ℕ) : ProbabilityMeasure (RootedSignedSample b d) :=
        ⟨escapingSignedPalm p (rates n) r.state rank,
          escapingSignedPalm_isProbability p (rates n) (hpos n) r.state rank hθ⟩
      Tendsto (fun n => (μ n).map (rootedJointDecoration (B := B) L M K h rank r.state
        (groundedFourierPayoff k (ε n)) (fun a => (groundedFourierPayoff_norm k (ε n) a).le)
        (centers n) (hc n))) atTop (𝓝 law)) :
    (∫⁻ z, ∑' a : State d × State d, (decoratedCoreEdgeCost a z : ℝ≥0∞) ∂law.toMeasure) ≤
      ENNReal.ofReal ((24*d : ℝ) * (B : ℝ)^d) /
        (environmentLaw d p {ω | Nonreturning ω r.state}) := by
  let μ (n : ℕ) : ProbabilityMeasure (RootedSignedSample b d) :=
    ⟨escapingSignedPalm p (rates n) r.state rank,
      escapingSignedPalm_isProbability p (rates n) (hpos n) r.state rank hθ⟩
  let record (n : ℕ) := rootedJointDecoration (B := B) L M K h rank r.state
    (groundedFourierPayoff k (ε n)) (fun a => (groundedFourierPayoff_norm k (ε n) a).le)
    (centers n) (hc n)
  let P (n : ℕ) := (μ n).map (record n)
  let Q := ENNReal.ofReal ((24*d : ℝ) * (B : ℝ)^d) /
    (environmentLaw d p {ω | Nonreturning ω r.state})
  have hrecord (n : ℕ) : Measurable (record n) :=
    measurable_rootedJointDecoration L M K h rank r.state _ _ _ _ (hm n)
  have hcont (a : State d × State d) : Continuous (decoratedCoreEdgeCost (b := b) a) :=
    continuous_decoratedCoreEdgeCost a
  have hmeas (a : State d × State d) :
      Measurable (fun z : RootedDecorationSpace b d => (decoratedCoreEdgeCost a z : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp (hcont a).measurable
  rw [lintegral_tsum fun a => (hmeas a).aemeasurable,ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro J
  let span (a : State d × State d) : ℕ := ∑ i, Int.natAbs (gridCellIndex B a.1.1 i)
  let scale := J.sup span + 1
  have hscale : 0 < scale := Nat.zero_lt_succ _
  have hJ (a : State d × State d) (ha : a ∈ J) :
      cellWithin (4*scale) (gridCellIndex B a.1.1) 0 := by
    intro i
    simp only [Pi.zero_apply,sub_zero]
    have hi : Int.natAbs (gridCellIndex B a.1.1 i) ≤ span a :=
      Finset.single_le_sum (f := fun j => Int.natAbs (gridCellIndex B a.1.1 j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have ht := hi.trans (Finset.le_sup (f := span) ha)
    rw [← Int.natCast_natAbs]
    exact_mod_cast (show Int.natAbs (gridCellIndex B a.1.1 i) ≤ 4*scale by dsimp [scale]; omega)
  let G := rootedNoOtherCut (b := b) (groundedOffRootWindow B scale r)
  have hG : MeasurableSet G := measurableSet_rootedNoOtherCut _
  have hGmass : Tendsto (fun n => (μ n : Measure _ ) G) atTop (𝓝 1) :=
    escapingSignedPalm_no_other_cut_mass_tendsto p r.state rank hθ _ (by
      change r.bond ∉ groundedOffRootWindow B scale r
      simp [groundedOffRootWindow]) rates hpos hrates
  have hGbad : Tendsto (fun n => (μ n : Measure _) Gᶜ) atTop (𝓝 0) := by
    have he := (ENNReal.continuous_sub_left (a := 1) (by norm_num)).continuousAt.tendsto.comp hGmass
    simpa only [Function.comp_apply,tsub_self] using he.congr fun n => by
      rw [measure_compl hG (measure_ne_top _ _),measure_univ]
      rfl
  let F : RootedDecorationSpace b d →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfCompact
    ⟨fun z => ∑ a ∈ J, decoratedCoreEdgeCost a z,
      continuous_finsetSum _ fun a _ => hcont a⟩
  have hF (z : RootedDecorationSpace b d) : (F z : ℝ≥0∞) ≤ (16 : ℝ≥0∞) * J.card := by
    change ((∑ a ∈ J, decoratedCoreEdgeCost a z : ℝ≥0) : ℝ≥0∞) ≤ _
    rw [ENNReal.coe_finsetSum]
    exact (Finset.sum_le_sum fun a _ => ENNReal.coe_le_coe.mpr (decoratedCoreEdgeCost_le a z)).trans_eq
      (by simp [nsmul_eq_mul,mul_comm])
  have htest := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hlim F
  have hone (n : ℕ) :
      (∫⁻ z, F z ∂(P n).toMeasure) ≤ Q + (16 : ℝ≥0∞) * J.card * (μ n : Measure _) Gᶜ := by
    change (∫⁻ z, (F z : ℝ≥0∞) ∂ Measure.map (record n) (μ n : Measure _)) ≤ _
    have hFm : Measurable (fun z : RootedDecorationSpace b d => (F z : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp F.continuous.measurable
    rw [lintegral_map hFm (hrecord n)]
    let E := rootedInfiniteCoarseEnergy (B := B) (b := b) L M K h rank
      (groundedFourierPayoff k (ε n)) scale
    let a : RootedSignedSample b d → ℝ≥0∞ := G.indicator E
    let c : RootedSignedSample b d → ℝ≥0∞ := Gᶜ.indicator (fun _ => 16 * J.card)
    have ham : Measurable a := (measurable_rootedInfiniteCoarseEnergy L M K h rank
      (groundedFourierPayoff k (ε n)) (fun z => (groundedFourierPayoff_norm k (ε n) z).le) scale).indicator hG
    have hcap : (∫⁻ z, a z ∂(μ n : Measure _)) ≤ Q :=
      escapingSignedPalm_cap_one_coarseEnergy_le L M K h rank hr hb p (rates n) (hpos n)
        k (ε n) r hrCell scale hscale
    calc
      _ ≤ ∫⁻ z, (a + c) z ∂(μ n : Measure _) := by
        apply lintegral_mono
        intro z
        by_cases hz : z ∈ G
        · simp only [Pi.add_apply,a,c,Set.indicator_of_mem hz,
            Set.indicator_of_notMem (show z ∉ Gᶜ from by simpa using hz),add_zero]
          change ((∑ j ∈ J, decoratedCoreEdgeCost j (record n z) : ℝ≥0) : ℝ≥0∞) ≤ E z
          rw [ENNReal.coe_finsetSum]
          exact decoratedCoreEdges_le_coarse L M K h rank r.state _ _ _ _ z scale J hJ
        · simpa [a,c,hz] using hF (record n z)
      _ = (∫⁻ z, a z ∂(μ n : Measure _)) + (16 * J.card * (μ n : Measure _) Gᶜ) := by
        simp only [Pi.add_apply]
        rw [lintegral_add_left ham,show c = Gᶜ.indicator (fun _ => (16 : ℝ≥0∞) * J.card) from rfl,lintegral_indicator_const hG.compl]
      _ ≤ _ := add_le_add hcap le_rfl
  have htop : (16 : ℝ≥0∞) * J.card ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top J.card)
  have hupper := ENNReal.Tendsto.const_mul hGbad (Or.inr htop)
  have hupper' : Tendsto (fun n => Q + (16 : ℝ≥0∞) * J.card * (μ n : Measure _) Gᶜ) atTop (𝓝 Q) := by
    simpa only [mul_zero,add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => Q) atTop (𝓝 Q)).add hupper
  have he := le_of_tendsto_of_tendsto' htest hupper' hone
  rw [← lintegral_finsetSum J (fun a _ => hmeas a)]
  simpa only [F,BoundedContinuousFunction.mkOfCompact_apply,ContinuousMap.coe_mk,ENNReal.coe_finsetSum] using he

/-- The expected stationary bound obtained for the decorated limit
gives finite total energy almost surely. -/
theorem ae_decoratedCoreEnergy_lt_top (law : ProbabilityMeasure (RootedDecorationSpace b d))
    (Q : ℝ≥0∞) (hQ : Q ≠ ⊤)
    (h : (∫⁻ z, ∑' a : State d × State d, (decoratedCoreEdgeCost a z : ℝ≥0∞)
      ∂law.toMeasure) ≤ Q) :
    ∀ᵐ z ∂law.toMeasure, (∑' a : State d × State d, (decoratedCoreEdgeCost a z : ℝ≥0∞)) < ⊤ := by
  have hm : Measurable (fun z : RootedDecorationSpace b d =>
      ∑' a : State d × State d, (decoratedCoreEdgeCost a z : ℝ≥0∞)) :=
    Measurable.tsum fun a =>
      measurable_coe_nnreal_ennreal.comp (continuous_decoratedCoreEdgeCost a).measurable
  exact ae_lt_top hm (ne_top_of_le_ne_top hQ h)

end LorentzMirror.Homogenization
