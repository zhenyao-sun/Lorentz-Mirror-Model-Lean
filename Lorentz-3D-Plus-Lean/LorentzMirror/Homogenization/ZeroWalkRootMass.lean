import LorentzMirror.Homogenization.ZeroWalkMassTransport
import LorentzMirror.Homogenization.StationaryZeroCurrent
import LorentzMirror.Moments.SourceMomentConsequences

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention
open LorentzMirror.Retention.ClippedProbeScale

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- Total degree weight of the actual cell root for the auxiliary
walk. Its positivity follows from physical escape and core reach. -/
noncomputable def zeroWalkRootMass (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ) : ℝ≥0∞ :=
  ∫⁻ z, ∑ t : AmbientCell d B, (zeroWalkDegree L M K slope t z : ℝ≥0∞) ∂zeroObservedLaw b d p rank

private theorem measurable_zeroWalkDegree (L M K slope : ℝ) (t : AmbientCell d B) :
    Measurable (zeroWalkDegree (b := b) L M K slope t) := by
  have he : zeroWalkDegree (b := b) L M K slope t =
      fun z => ∑ q : Port d, if zeroOutgoing (B := B) L M K slope (walkCellState 0 (t,q)) z
        then (1 : ℕ) else 0 := by
    funext z
    exact Finset.card_filter _ _
  rw [he]
  refine Finset.measurable_sum _ fun q _ => measurable_const.ite ?_ measurable_const
  let a := walkCellState 0 (t,q)
  exact (measurableSet_zeroStarMem (B := B) L M K slope a).inter
    (measurableSet_eq_fun ((measurable_pi_apply a).comp measurable_snd) measurable_const)

theorem zeroWalkRootMass_ne_top (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) :
    zeroWalkRootMass (B := B) (b := b) L M K slope p rank ≠ ∞ := by
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (rootedZeroSignedLaw b d p) := by unfold rootedZeroSignedLaw; infer_instance
  let _ : IsProbabilityMeasure (zeroObservedLaw b d p rank) :=
    ⟨by rw [zeroObservedLaw,Measure.map_apply (measurable_observeZeroSigns rank hr)
      MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  apply ne_top_of_le_ne_top (ENNReal.natCast_ne_top (n := Fintype.card (AmbientCell d B) * Fintype.card (Port d)))
  unfold zeroWalkRootMass
  calc
    _ ≤ ∫⁻ _ : RootedZeroSignedSample b d, ((Fintype.card (AmbientCell d B) *
        Fintype.card (Port d) : ℕ) : ℝ≥0∞) ∂zeroObservedLaw b d p rank := by
      apply lintegral_mono
      intro z
      calc
        _ ≤ ∑ _ : AmbientCell d B, (Fintype.card (Port d) : ℝ≥0∞) :=
          Finset.sum_le_sum (fun t _ => by exact_mod_cast
            (Finset.card_le_univ (Finset.univ.filter fun q : Port d =>
              zeroOutgoing (B := B) L M K slope (walkCellState 0 (t,q)) z)))
        _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
    _ = _ := by simp

theorem zeroWalkRootMass_pos_of_escape (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b) (hd : 0 < d)
    (hesc : 0 < environmentLaw d p (escapeEvent hd))
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0) :
    0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank := by
  let ν := zeroObservedLaw b d p rank
  let μ := (gridDigitLaw b d).prod (markedEnvironmentLaw d p)
  let ξ := rootedZeroSignedLaw b d p
  let obs := observeZeroSigns (b := b) rank
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hobs := observeZeroSigns_preserves (b := b) p rank hr
  have hfst : MeasurePreserving (Prod.fst : RootedZeroSignedSample b d → RootedZeroCutSample b d) ξ μ :=
    measurePreserving_fst
  let deg := zeroWalkDegree (b := b) (B := B) (d := d) L M K slope
  by_contra! h
  have hz : (∫⁻ z, ∑ t, (deg t z : ℝ≥0∞) ∂ν) = 0 := le_antisymm h zero_le
  have hm : Measurable (fun z => ∑ t, (deg t z : ℝ≥0∞)) :=
    Finset.measurable_sum _ (fun t _ => measurable_from_nat.comp (measurable_zeroWalkDegree L M K slope t))
  have hdeg : ∀ᵐ z ∂ν, ∀ t, deg t z = 0 := by
    filter_upwards [(lintegral_eq_zero_iff hm).mp hz] with z hz' t
    have hh : (deg t z : ℝ≥0∞) ≤ ∑ s, (deg s z : ℝ≥0∞) :=
      Finset.single_le_sum (f := fun s => (deg s z : ℝ≥0∞))
        (fun _ _ => zero_le) (Finset.mem_univ t)
    have hv : (deg t z : ℝ≥0∞) = 0 := le_antisymm (hh.trans_eq hz') zero_le
    exact_mod_cast hv
  have hshift : ∀ᵐ z ∂ν, ∀ q : Site d, ∀ t, deg t (shiftZeroObserved (B := B) q z) = 0 :=
    ae_all_iff.mpr fun q => (shiftZeroObserved_preserves (B := B) p q rank hr).quasiMeasurePreserving.ae hdeg
  have hbal := ae_zeroObservedStar_balance (b := b) (B := B) L M K slope rank hr p
  have hfstbox := (Measure.quasiMeasurePreserving_fst (μ := gridDigitLaw b d)
      (ν := markedEnvironmentLaw d p)).ae
    (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B))
  let e : RootedZeroSignedSample b d → Environment d := fun z y => (z.1.2 y).2
  have hfield : MeasurePreserving e ξ (environmentLaw d p) := by
    have hmatch : MeasurePreserving (fun f : Site d → Bool × Matching d => fun y => (f y).2)
        (markedEnvironmentLaw d p) (environmentLaw d p) :=
      ⟨measurable_pi_iff.mpr fun y => measurable_snd.comp (measurable_pi_apply y),
        markedEnvironmentLaw_map_matching d p⟩
    have hmark : MeasurePreserving (Prod.snd : RootedZeroCutSample b d → Site d → Bool × Matching d)
        μ (markedEnvironmentLaw d p) := measurePreserving_snd
    exact hmatch.comp (hmark.comp hfst)
  suffices hn : ∀ᵐ z ∂ξ, e z ∉ escapeEvent hd by
    have hmapped : ∀ᵐ w ∂environmentLaw d p, w ∉ escapeEvent hd := by
      rw [← hfield.map_eq,ae_map_iff hfield.measurable.aemeasurable (measurableSet_escapeEvent hd).compl]
      exact hn
    exact hesc.ne' (by simpa only [ae_iff,Set.mem_setOf_eq,not_not,Set.setOf_mem_eq] using hmapped)
  filter_upwards [hobs.quasiMeasurePreserving.ae hshift,hobs.quasiMeasurePreserving.ae hbal,
    hfst.quasiMeasurePreserving.ae hfstbox,
    hfst.quasiMeasurePreserving.ae (ae_zeroCore_firstHit_of_miss_null (B := B) L M K slope p hmiss),
    hfst.quasiMeasurePreserving.ae (ae_zeroSampleCore_translate (B := B) L M K slope p hb)]
    with z hz hbalZ hbox hfirst hcov
  intro he
  let a : State d := root hd
  have ha : Nonreturning (e z) a := he
  obtain ⟨m,hm,_⟩ := hfirst a ha
  let t := stateAt (e z) a (m+1)
  let core := zeroSampleCore (B := B) L M K slope z.1
  have hc : t.1 ∈ core := by
    change t.1 ∈ zeroSampleCore L M K slope z.1
    rw [zeroSampleCore_eq_of_exhaustion (B := B) L M K slope z.1 hbox]
    exact hm
  have hnr : Nonreturning (e z) t := (nonreturning_stateAt_iff _ _ _).mpr ha
  let star := zeroCurrentPorts (e z) core t.1
  have hstar : t.2 ∈ star := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,hnr⟩
  obtain ⟨u,hu⟩ : ∃ u ∈ star, (obs z).2 (t.1,u) = true := by
    cases hs : (obs z).2 (t.1,t.2)
    · have hpos : 0 < (star.filter (fun q => (obs z).2 (t.1,q) = false)).card :=
        Finset.card_pos.mpr ⟨t.2,Finset.mem_filter.mpr ⟨hstar,hs⟩⟩
      have heq := hbalZ t.1
      change (star.filter (fun q => (obs z).2 (t.1,q) = true)).card =
        (star.filter (fun q => (obs z).2 (t.1,q) = false)).card at heq
      rw [← heq] at hpos
      obtain ⟨u,hu⟩ := Finset.card_pos.mp hpos
      exact ⟨u,(Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hu).2⟩
    · exact ⟨t.2,hstar,hs⟩
  let q := walkCellIndex B t.1
  let v := walkWithinCell B t.1
  let x := walkCellSite B 0 v
  have hx : cellOffset B q + x = t.1 := by
    rw [walkCellSite_translate,add_zero]
    exact walkCellSite_reconstruct t.1
  have hp : u ∈ (Finset.univ : Finset (Port d)).filter
      (fun r => zeroOutgoing (B := B) L M K slope (walkCellState 0 (v,r))
        (shiftZeroObserved (B := B) q (obs z))) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change u ∈ zeroCurrentPorts (translate (cellOffset B q) (e z))
      (zeroSampleCore (B := B) L M K slope (translateZeroGeometry (B := B) q z.1)) x ∧
        (obs z).2 (cellOffset B q + x,u) = true
    have hcore : zeroSampleCore (B := B) L M K slope (translateZeroGeometry (B := B) q z.1) =
        (cellOffset B q + ·) ⁻¹' core := Set.ext (hcov q)
    rw [hcore,zeroCurrentPorts_cellTranslate,hx]
    exact hu
  exact (Finset.card_pos.mpr ⟨u,hp⟩).ne' (hz q v)

/-- The original source scales give the auxiliary walk a finite,
positive normalization at all sufficiently small positive densities. -/
theorem exists_odd_sourceZeroWalkRootMass (n : ℕ) :
    ∃ b : ℕ, Odd b ∧ 1 < b ∧ ∃ s : ℝ, 0 < s ∧
      ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] [NeZero b],
        ∀ (rank : State (n+3) → ℕ), Function.Injective rank →
          zeroWalkRootMass (B := box p) (b := b) (lineMarkQuota p)
            (sourceTrailMarkQuota (n+3) p) (expansionSliceQuota p) (s*p*(box p:ℝ)) p rank
            ∈ Set.Ioo 0 ∞ := by
  obtain ⟨b,hod,hb,s,hs,hsource⟩ := exists_odd_sourceRootedCurrents n
  refine ⟨b,hod,hb,s,hs,?_⟩
  filter_upwards [hsource,sourceEscape_positive_eventually n] with p hp hesc
  intro hB hb' rank hr
  exact ⟨zeroWalkRootMass_pos_of_escape _ _ _ _ p rank hr hb (by omega) hesc (@hp hB hb').1,
    lt_top_iff_ne_top.mpr (zeroWalkRootMass_ne_top _ _ _ _ p rank hr)⟩

/-- The degree-biased auxiliary walk starts with this probability
law on the original recentered observed geometry and the root slot. -/
noncomputable def zeroWalkPalmLaw (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ) :
    Measure (ZeroWalkView b d B) :=
  (zeroWalkRootMass (B := B) (b := b) L M K slope p rank)⁻¹ •
    ((zeroObservedLaw b d p rank).prod Measure.count).withDensity
      (fun view => (zeroWalkDegree L M K slope view.2 view.1 : ℝ≥0∞))

theorem lintegral_zeroWalkPalmLaw (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (test : ZeroWalkView b d B → ℝ≥0∞) (htest : Measurable test) :
    (∫⁻ view, test view ∂zeroWalkPalmLaw L M K slope p rank) =
      (zeroWalkRootMass (B := B) (b := b) L M K slope p rank)⁻¹ *
        ∫⁻ z, ∑ t, (zeroWalkDegree L M K slope t z : ℝ≥0∞) * test (z,t)
          ∂zeroObservedLaw b d p rank := by
  have hdeg : Measurable (fun view : ZeroWalkView b d B =>
      (zeroWalkDegree L M K slope view.2 view.1 : ℝ≥0∞)) := by
    exact measurable_from_prod_countable_left fun t =>
      measurable_from_nat.comp (measurable_zeroWalkDegree L M K slope t)
  rw [zeroWalkPalmLaw,lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ hdeg htest]
  congr 1
  rw [lintegral_prod _ (hdeg.mul htest).aemeasurable]
  apply lintegral_congr
  intro z
  rw [lintegral_count,tsum_fintype]
  rfl

theorem isProbabilityMeasure_zeroWalkPalmLaw (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (hfin : zeroWalkRootMass (B := B) (b := b) L M K slope p rank ≠ ∞) :
    IsProbabilityMeasure (zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank) := by
  constructor
  calc
    _ = ∫⁻ _ : ZeroWalkView b d B, (1 : ℝ≥0∞) ∂zeroWalkPalmLaw L M K slope p rank := by simp
    _ = _ := by
      rw [lintegral_zeroWalkPalmLaw L M K slope p rank _ measurable_const]
      simp only [mul_one]
      exact ENNReal.inv_mul_cancel hpos.ne' hfin

private theorem measurable_zeroWalkStepExpectation (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (test : ZeroWalkView b d B → ℝ≥0∞) (htest : Measurable test) :
    Measurable (zeroWalkStepExpectation L M K slope test) := by
  apply measurable_from_prod_countable_left
  intro t
  have hdeg := measurable_zeroWalkDegree (b := b) L M K slope t
  let numerator (q : Port d) (z : RootedZeroSignedSample b d) :=
    if zeroOutgoing (B := B) L M K slope (walkCellState 0 (t,q)) z then
      match observedZeroEndpoint (B := B) L M K slope (walkCellState 0 (t,q)) z with
      | some (.inl a) => test (shiftZeroObserved (B := B) (walkCellIndex B a.1) z,
          walkWithinCell B a.1)
      | _ => 0
    else 0
  have hnum q : Measurable (numerator q) := by
    have hrepr (z : RootedZeroSignedSample b d) : numerator q z = ∑' a : State d,
        if zeroOrientedJoin (B := B) L M K slope (walkCellState 0 (t,q)) a z
        then test (shiftZeroObserved (B := B) (walkCellIndex B a.1) z,walkWithinCell B a.1)
        else 0 := by
      unfold numerator
      by_cases ho : zeroOutgoing (B := B) L M K slope (walkCellState 0 (t,q)) z
      · cases he : observedZeroEndpoint (B := B) L M K slope (walkCellState 0 (t,q)) z with
        | none => simp [zeroOrientedJoin,ho,he]
        | some w =>
          cases w with
          | inl a =>
            simp only [ho,if_true,he,zeroOrientedJoin,true_and,Option.some.injEq,Sum.inl.injEq]
            simp [eq_comm,tsum_ite_eq]
          | inr e => simp [zeroOrientedJoin,ho,he]
      · simp [zeroOrientedJoin,ho]
    simp only [funext hrepr]
    apply Measurable.tsum
    intro a
    exact (htest.comp ((shiftZeroObserved_preserves (B := B) p (walkCellIndex B a.1) rank hr).measurable.prodMk
      measurable_const)).ite (measurableSet_zeroOrientedJoin (B := B) L M K slope _ a) measurable_const
  exact (htest.comp (measurable_id.prodMk measurable_const)).ite
    (measurableSet_eq_fun hdeg measurable_const)
    ((Finset.measurable_sum _ fun q _ => hnum q).div (measurable_from_nat.comp hdeg))

theorem zeroWalkPalmLaw_stationary (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (test : ZeroWalkView b d B → ℝ≥0∞) (htest : Measurable test) :
    (∫⁻ view, zeroWalkStepExpectation L M K slope test view ∂zeroWalkPalmLaw L M K slope p rank) =
      ∫⁻ view, test view ∂zeroWalkPalmLaw L M K slope p rank := by
  have hstep := measurable_zeroWalkStepExpectation L M K slope p rank hr test htest
  rw [lintegral_zeroWalkPalmLaw (B := B) L M K slope p rank (zeroWalkStepExpectation L M K slope test) hstep,
    lintegral_zeroWalkPalmLaw (B := B) L M K slope p rank test htest,
    zeroWalk_uniform_step_stationary L M K slope p rank hr hb hmiss test htest]

end LorentzMirror.Homogenization
