import LorentzMirror.Homogenization.RareRoot.RootedSplitWeakLimit

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory Filter
open scoped Classical ENNReal NNReal unitInterval Topology BoundedContinuousFunction

namespace LorentzMirror.Homogenization

variable {n b B : ℕ} [NeZero B] [NeZero b]
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

/-- The fixed terminal test applied in the centered decoration law. -/
noncomputable def rootedTerminalDiscrepancy (root : State (n+3)) (side : Bool) :
    RootedDecorationSpace b (n+3) →ᵇ ℝ≥0 := by
  let name : PhysicalDart (n+3) := .inr (plantedTerminalName root side)
  have hc : Continuous (fun v : RootedDecorationSpace b (n+3) => (v.2.2 name : ℂ)) :=
    continuous_subtype_val.comp ((continuous_apply name).comp (continuous_snd.comp continuous_snd))
  exact BoundedContinuousFunction.mkOfCompact ⟨_,continuous_nnnorm.comp hc⟩

/-- The laws used in (24) put both observed terminal values and
the same original anchor centering into the compact record. -/
noncomputable def rootedFourierRecordLaw (L M K h p : ℝ) (rank : State (n+3) → ℕ)
    (root : State (n+3)) (hθ : environmentLaw (n+3) p {ω | Nonreturning ω root} ≠ 0)
    (k : Fin (n+3) → ℝ) (ε : ℝ) (ref : Port (n+3)) (R : ℕ)
    (rate : I) (hpos : 0 < (rate:ℝ)) : ProbabilityMeasure (RootedDecorationSpace b (n+3)) :=
  let f := groundedFourierPayoff k ε
  let hc := fun a => (groundedFourierPayoff_norm k ε a).le
  let μ : ProbabilityMeasure (RootedSignedSample b (n+3)) :=
    ⟨escapingSignedPalm p rate root rank,escapingSignedPalm_isProbability p rate hpos root rank hθ⟩
  μ.map
    (rootedJointDecoration (B := B) L M K h rank root f hc
      (rootedAnchorMean (B := B) L M K h rank f ref 0 R)
      (norm_rootedAnchorMean_le L M K h rank f hc ref 0 R))

theorem rootedFourierRecordLaw_terminalDiscrepancy (L M K h p : ℝ) (rank : State (n+3) → ℕ)
    (root : State (n+3)) (hθ : environmentLaw (n+3) p {ω | Nonreturning ω root} ≠ 0)
    (k : Fin (n+3) → ℝ) (ε : ℝ) (ref : Port (n+3)) (R : ℕ)
    (rate : I) (hpos : 0 < (rate:ℝ)) (side : Bool) :
    (∫⁻ v, (rootedTerminalDiscrepancy root side v : ℝ≥0∞)
      ∂(rootedFourierRecordLaw (B := B) (b := b) L M K h p rank root hθ k ε ref R rate hpos).toMeasure) =
    ∫⁻ z, ENNReal.ofReal ‖rootedObservedWalkValue (B := B) L M K h rank root
      (groundedFourierPayoff k ε) (.inr (plantedTerminalName root side)) z -
      rootedAnchorMean (B := B) L M K h rank (groundedFourierPayoff k ε) ref 0 R z‖
      ∂escapingSignedPalm (b := b) p rate root rank := by
  let f := groundedFourierPayoff k ε
  let hf := fun a => (groundedFourierPayoff_norm k ε a).le
  let center := rootedAnchorMean (B := B) (b := b) L M K h rank f ref 0 R
  let hc := norm_rootedAnchorMean_le (B := B) (b := b) L M K h rank f hf ref 0 R
  let record := rootedJointDecoration (B := B) L M K h rank root f hf center hc
  have hm : Measurable record := measurable_rootedJointDecoration L M K h rank root f hf center hc
    (measurable_rootedAnchorMean L M K h rank f hf ref 0 R)
  change ∫⁻ v, (rootedTerminalDiscrepancy root side v : ℝ≥0∞) ∂
    (escapingSignedPalm (b := b) p rate root rank).map record = _
  have hF : Measurable (fun v : RootedDecorationSpace b (n+3) =>
      (rootedTerminalDiscrepancy root side v : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp (rootedTerminalDiscrepancy root side).continuous.measurable
  rw [lintegral_map hF hm]
  simp only [ofReal_norm]
  rfl

/-- Compactness reduces the full sequential terminal discrepancy to its
vanishing almost surely on each subsequential weak limit of those laws. -/
theorem rootedTerminalDiscrepancy_tendsto_zero_of_all_subseq
    (root : State (n+3)) (side : Bool)
    (laws : ℕ → ProbabilityMeasure (RootedDecorationSpace b (n+3)))
    (hzero : ∀ (t : ℕ → ℕ) (law : ProbabilityMeasure (RootedDecorationSpace b (n+3))),
      StrictMono t → Tendsto (laws ∘ t) atTop (𝓝 law) →
      ∀ᵐ v ∂law.toMeasure, (v.2.2 (.inr (plantedTerminalName root side)) : ℂ) = 0) :
    Tendsto (fun j => ∫⁻ v, (rootedTerminalDiscrepancy root side v : ℝ≥0∞) ∂(laws j).toMeasure)
      atTop (𝓝 0) := by
  let F := rootedTerminalDiscrepancy (b := b) root side
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_contra hn
  have hbad : ∃ᶠ j in atTop, δ < ∫⁻ v, (F v : ℝ≥0∞) ∂(laws j).toMeasure := by
    simpa only [Filter.Frequently,not_lt,F] using hn
  obtain ⟨s,hs,hbad⟩ := extraction_of_frequently_atTop hbad
  obtain ⟨law,t,ht,hlaw⟩ := CompactSpace.tendsto_subseq (laws ∘ s)
  have heq : (∫⁻ v, (F v : ℝ≥0∞) ∂law.toMeasure) = 0 := by
    rw [← lintegral_zero (μ := law.toMeasure)]
    apply lintegral_congr_ae
    filter_upwards [hzero (s ∘ t) law (hs.comp ht) hlaw] with v hv
    change (‖(v.2.2 (.inr (plantedTerminalName root side)) : ℂ)‖₊ : ℝ≥0∞) = 0
    rw [hv,nnnorm_zero,ENNReal.coe_zero]
  have htest := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hlaw F
  rw [heq] at htest
  obtain ⟨j,hj⟩ := (htest.eventually_lt_const hδ).exists
  exact (not_lt_of_ge (hbad (t j)).le) hj

/-- The vanishing-rate sequential estimate underlying (24).
The independent cylinder transfer supplies only the physical incidence
on each limit law; every analytic input is derived from that law here. -/
theorem rootedFourier_terminalDiscrepancy_tendsto_zero_of_incidence
    (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ)
    (hcap : 2*(K:ℝ) < B) (hsize : (K:ℝ)+1 < B) (hpos : 0 < h)
    (r : PositiveRootSlot (n+3)) (hcell : r.1 ∈ CutVolume.cellSites 0 B)
    (hθ : environmentLaw (n+3) p {ω | Nonreturning ω r.state} ≠ 0)
    (s : ℝ≥0∞) (hs : s ≤ 1/2)
    (w : ∀ (q : Site (n+3)) top, FullBoxWitnessBound q B b top p L K M h s)
    (hspan : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : State (n+3)) (i : Fin (n+3)) (R : ℕ), 0 < R →
      ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
        {z | (R : ℝ)+1 ≤ |zeroGeometryDisplacement (B := B) L M K h a i z|} ≤ ENNReal.ofReal (C/(R:ℝ)^m))
    (rank : State (n+3) → ℕ) (hrank : Function.Injective rank)
    (k : Fin (n+3) → ℝ) (eps : ℕ → ℝ) (ref : Port (n+3)) (side : Bool)
    (rates : ℕ → I) (hpositive : ∀ j, 0 < (rates j : ℝ))
    (radii : ℕ → ℕ) (hdiv : Tendsto radii atTop atTop)
    (hrates : Tendsto (fun j => (rates j : ℝ)) atTop (𝓝 0))
    (hsmall : Tendsto (fun j => Real.sqrt (rates j : ℝ)*(radii j : ℝ)) atTop (𝓝 0))
    (hphysical :
      let laws (j : ℕ) := rootedFourierRecordLaw (B := B) (b := b) L M K h p rank r.state hθ
        k (eps j) ref (radii j) (rates j) (hpositive j)
      ∀ (t : ℕ → ℕ) (law : ProbabilityMeasure (RootedDecorationSpace b (n+3))),
        StrictMono t → Tendsto (laws ∘ t) atTop (𝓝 law) →
        ∀ᵐ v ∂law.toMeasure, RootedPhysicalIncidence B L M K h r.state v) :
    Tendsto (fun j =>
      ∫⁻ z, ENNReal.ofReal ‖rootedObservedWalkValue (B := B) L M K h rank r.state
        (groundedFourierPayoff k (eps j)) (.inr (plantedTerminalName r.state side)) z -
        rootedAnchorMean (B := B) L M K h rank (groundedFourierPayoff k (eps j)) ref 0 (radii j) z‖
        ∂escapingSignedPalm (b := b) p (rates j) r.state rank) atTop (𝓝 0) := by
  let test (j : ℕ) := ∫⁻ v, (rootedTerminalDiscrepancy r.state side v : ℝ≥0∞)
    ∂(rootedFourierRecordLaw (B := B) (b := b) L M K h p rank r.state hθ k (eps j) ref
      (radii j) (rates j) (hpositive j)).toMeasure
  convert_to Tendsto test atTop (𝓝 0) using 1
  · funext j
    exact (rootedFourierRecordLaw_terminalDiscrepancy L M K h p rank r.state hθ
      k (eps j) ref (radii j) (rates j) (hpositive j) side).symm
  apply rootedTerminalDiscrepancy_tendsto_zero_of_all_subseq r.state side
  intro t law ht hlim
  let f (j : ℕ) := groundedFourierPayoff k (eps (t j))
  let hf (j : ℕ) (a : State (n+3)) := (groundedFourierPayoff_norm k (eps (t j)) a).le
  let center (j : ℕ) := rootedAnchorMean (B := B) (b := b) L M K h rank (f j) ref 0 (radii (t j))
  have hc (j : ℕ) := norm_rootedAnchorMean_le (B := B) (b := b) L M K h rank (f j) (hf j) ref 0 (radii (t j))
  have hm (j : ℕ) : Measurable (center j) :=
    measurable_rootedAnchorMean L M K h rank (f j) (hf j) ref 0 (radii (t j))
  let rates' := rates ∘ t
  let hp' (j : ℕ) := hpositive (t j)
  have hr' : Tendsto (fun j => (rates' j : ℝ)) atTop (𝓝 0) := hrates.comp ht.tendsto_atTop
  have hd' : Tendsto (radii ∘ t) atTop atTop := hdiv.comp ht.tendsto_atTop
  have hsm' : Tendsto (fun j => Real.sqrt (rates' j : ℝ)*((radii ∘ t) j : ℝ)) atTop (𝓝 0) :=
    hsmall.comp ht.tendsto_atTop
  have hE := rootedJointDecoration_limit_coreEnergy_le p rank hrank (by omega : 1 < b) r hcell hθ
    L M K h rates' hp' hr' k (eps ∘ t) center hc hm law hlim
  have hfinite : ∀ᵐ v ∂law.toMeasure, (∑' a : State (n+3) × State (n+3),
      (decoratedCoreEdgeCost a v : ℝ≥0∞)) < ⊤ :=
    ae_decoratedCoreEnergy_lt_top law _ (ENNReal.div_ne_top ENNReal.ofReal_ne_top hθ) hE
  have hfrozen := rootedJointDecoration_limit_frozenMarginal p rank r.state hθ
    L M K h rates' hp' f hf center hc hm law hlim
  have hv := rootedJointDecoration_limit_vertexValues p rank r.state hθ
    L M K h rates' hp' f hf center hc hm law hlim
  have hstar := rootedJointDecoration_limit_uniform_coreStar p rank r.state hθ
    L M K h rates' hp' f hf center hc hm law hlim
  have hmean := rootedJointDecoration_limit_anchorMeanNorm_tendsto_zero hb L K M h p
    hcap hsize hpos r hcell hθ s hs w rank hrank k (eps ∘ t) ref rates' hp' (radii ∘ t) hd' hsm' law hlim
  filter_upwards [rootedSplitWeakLimit_zero hb L K M h p r.state hcap hsize hpos s hs w hspan law ref
    hfrozen (hphysical t law ht hlim) hv hstar hfinite hmean] with v hv
  exact hv side

end LorentzMirror.Homogenization
