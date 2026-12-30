import LorentzMirror.Homogenization.RootedCutoffPass
import LorentzMirror.Homogenization.RootedScoreProjection
import LorentzMirror.Homogenization.FullHarmonicWalk

open Filter MeasureTheory
open scoped Classical Topology ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]
variable (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)

local notation "A[" w "]" =>
  rootedInfiniteChart (B := B) lineCap trailCap incompleteCap expansion rank w
local notation "K[" w "]" =>
  rootedInfiniteCore (B := B) lineCap trailCap incompleteCap expansion w

/-- Arrival head just after the actual infinite source arrow, with the
physical sink label retained also for a direct terminal arrow. -/
noncomputable def rootedWalkSourceHead (a : State d) (w : RootedSignedSample b d) : PhysicalDart d :=
  ((namedReturn (sampleMatching w.1) (sampleCut w.1) (K[w]) (.inr a)).map Prod.snd).getD (.inr a)

local notation "start[" a "," w "]" =>
  rootedWalkSourceHead (B := B) lineCap trailCap incompleteCap expansion a w

noncomputable def rootedJointWalkLaw (b d : ℕ) [NeZero b] (p : ℝ) (rate : I) :
    Measure (JointScoreSample b d) :=
  (((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d))

instance rootedJointWalkLaw_probability (p : ℝ) (rate : I) :
    IsProbabilityMeasure (rootedJointWalkLaw b d p rate) := by
  unfold rootedJointWalkLaw gridDigitLaw scoreCoinLaw commonSignLaw
  infer_instance

/-- The fixed-depth survival indicator of the actual infinite walk,
restricted to a genuine cut source of the signed rooted graph. -/
noncomputable def rootedInfiniteSurvival (a : State d) (M : ℕ) (side : Bool)
    (z : JointScoreSample b d) : ℝ :=
  let w := scoreSigned z
  let tape := if side then z.2.2.1 else z.2.2.2
  if rootedOutgoingCutSource rank a w ∧ chartHeadSite ((A[w]).headAt start[a,w] tape M) ≠ none
  then 1 else 0

private theorem measurableSet_rootedOutgoingSource (a : State d) :
    MeasurableSet {w : RootedSignedSample b d | rootedOutgoingCutSource rank a w} :=
  ((measurable_pi_apply (physicalBond a)).comp (measurable_sampleCut.comp measurable_fst)
    (measurableSet_singleton true)).inter (measurableSet_hasOutgoingPathWitness rank a).compl

local instance rootedAbsorptionDartSpace : MeasurableSpace (PhysicalDart d) := ⊤
local instance rootedAbsorptionDartSingleton : MeasurableSingletonClass (PhysicalDart d) := ⟨fun _ => trivial⟩
local instance rootedAbsorptionHitSpace : MeasurableSpace (Option (ℕ × PhysicalDart d)) := ⊤
local instance rootedAbsorptionHitSingleton : MeasurableSingletonClass (Option (ℕ × PhysicalDart d)) := ⟨fun _ => trivial⟩

private theorem measurable_rootedWalkSourceHead (a : State d) :
    Measurable (rootedWalkSourceHead (B := B) (b := b) lineCap trailCap incompleteCap expansion a) :=
  (measurable_of_countable (fun o : Option (ℕ × PhysicalDart d) =>
    (o.map Prod.snd).getD (.inr a))).comp
    (measurable_rootedInfiniteReturn (B := B) lineCap trailCap incompleteCap expansion (.inr a))

private theorem measurable_rootedInfiniteSurvival (a : State d) (M : ℕ) (side : Bool) :
    Measurable (rootedInfiniteSurvival (B := B) (b := b) lineCap trailCap incompleteCap expansion
      rank a M side) := by
  let tape (z : JointScoreSample b d) := if side then z.2.2.1 else z.2.2.2
  have htape : Measurable tape := by cases side <;> exact
    (by first | exact measurable_snd.comp (measurable_snd.comp measurable_snd)
              | exact measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hm := measurable_rootedInfiniteHeadAt (B := B) lineCap trailCap incompleteCap expansion
    rank M scoreSigned measurable_scoreSigned (fun z => start[a,scoreSigned z])
    ((measurable_rootedWalkSourceHead (B := B) (b := b) lineCap trailCap incompleteCap expansion a).comp
      measurable_scoreSigned) tape htape
  exact measurable_const.ite
    ((measurable_scoreSigned (measurableSet_rootedOutgoingSource (b := b) rank a)).inter
      (hm (show MeasurableSet {a : PhysicalDart d | chartHeadSite a ≠ none} from trivial)))
    measurable_const

private theorem rootedSurvival_eventually_eq_infinite_slice
    (hr : Function.Injective rank) (a : State d) (M : ℕ) (side : Bool)
    (digits : Fin d × ℕ → Fin b) (η : Site d → Bool × Matching d)
    (bits : State d → Bool) (coins : (ℕ → PortCoin d) × (ℕ → PortCoin d))
    (rate : I) (hpos : 0 < (rate : ℝ))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (fun j k => digits (j,k)) n) :
    ∀ᵐ cut ∂latticeCutLaw d rate, ∀ᶠ n in atTop,
      let z : JointScoreSample b d := ((digits,η,cut),bits,coins)
      rootedSurvival (B := B) lineCap trailCap incompleteCap expansion rank hr a n M side z =
        rootedInfiniteSurvival (B := B) lineCap trailCap incompleteCap expansion rank a M side z := by
  let D := fun j k => digits (j,k)
  let boxes := digitRootBox B D
  let ω := fun x => (η x).2
  let mark := fun x => (η x).1
  let Kₙ cut n := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω D cut n
  let K cut := infiniteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω D cut
  have hCore := markedGridCore_eventually_ae (B := B) lineCap trailCap incompleteCap expansion
    mark ω D (Nat.pos_of_ne_zero (NeZero.ne b)) rate hpos hex
  filter_upwards [hCore, physicalPortWalkChart_eventually_ae ω rate hpos rank hr bits boxes Kₙ K hex hCore,
    rootedFiniteSourceAt_eventually_eq (B := B) lineCap trailCap incompleteCap expansion rank hr
      digits η bits rate hpos hex, all_active_namedAssignedReturns_ae ω rate hpos]
    with cut hcore hchart hsource hreturn
  let z : JointScoreSample b d := ((digits,η,cut),bits,coins)
  let w := scoreSigned z
  let V n := CutVolume.mk (boxes n) cut
  let S n := sharedPhysicalPathSigns (V n) ω rank hr bits
  let Aₙ n := physicalPortWalkChart (V n) ω (Kₙ cut n)
    ((V n).orientationFromSigns ω (Kₙ cut n) (S n))
  let startₙ n := ((namedReturn ω (finiteBoxCut (V n)) (Kₙ cut n : Set (Site d))
    (.inr a)).map Prod.snd).getD (.inr a)
  let tape := if side then coins.1 else coins.2
  have hA : A[w] = infinitePhysicalPortWalkChart ω cut (K cut) (sharedInfiniteForward ω cut rank bits) :=
    rootedInfiniteChart_eq_shared (B := B) lineCap trailCap incompleteCap expansion rank w hr hex
  have hs : ∀ᶠ n in atTop, rootedFiniteSourceAt (V n) ω (S n) a ↔
      rootedOutgoingCutSource rank a w := hsource a
  by_cases h : rootedOutgoingCutSource rank a w
  · have ha : cut (physicalBond a) = true := h.1
    have hstart : ∀ᶠ n in atTop, startₙ n = start[a,w] :=
      (namedReturn_boxMatching_eventually_eq ω cut (K cut) boxes (Kₙ cut) (fun _ => ω)
        (fun _ _ _ => rfl) hex hcore (.inr a) ha rfl (hreturn (.inr a) ha _)).mono
        fun _ hn => congrArg (fun r : Option (ℕ × PhysicalDart d) =>
          (r.map Prod.snd).getD (.inr a)) hn
    have hout : ∀ x, ∀ᶠ n in atTop, (Aₙ n).outgoing x = (A[w]).outgoing x := by
      intro x
      rw [hA]
      exact hchart.1 x
    have hend : ∀ x p, p ∈ (A[w]).outgoing x → ∀ᶠ n in atTop,
        (Aₙ n).jumpEnd (x,p) = (A[w]).jumpEnd (x,p) := by
      intro x p hp
      rw [hA] at hp ⊢
      exact hchart.2 x p hp
    filter_upwards [hs,(A[w]).headAt_eventually_eq Aₙ start[a,w] startₙ tape hstart hout hend M]
      with n hn hM
    change (if rootedFiniteSourceAt (V n) ω (S n) a ∧
      chartHeadSite ((Aₙ n).headAt (startₙ n) tape M) ≠ none then (1 : ℝ) else 0) =
        if rootedOutgoingCutSource rank a w ∧
          chartHeadSite ((A[w]).headAt start[a,w] tape M) ≠ none then (1 : ℝ) else 0
    rw [hn,hM M le_rfl]
  · filter_upwards [hs] with n hn
    change (if rootedFiniteSourceAt (V n) ω (S n) a ∧
      chartHeadSite ((Aₙ n).headAt (startₙ n) tape M) ≠ none then (1 : ℝ) else 0) =
        if rootedOutgoingCutSource rank a w ∧
          chartHeadSite ((A[w]).headAt start[a,w] tape M) ≠ none then (1 : ℝ) else 0
    rw [hn]
    simp [h]

/-- The infinite one-source survival bound is the limit of the exact
finite physical survival tests under the original rooted product law. -/
theorem rootedInfiniteSurvival_integral_le (hr : Function.Injective rank)
    (a : State d) (M : ℕ) (side : Bool) (hb : 1 < b) (p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) :
    (∫ z, rootedInfiniteSurvival (B := B) (b := b) lineCap trailCap incompleteCap expansion
      rank a M side z ∂(rootedJointWalkLaw b d p rate)) ≤ (4 * (d : ℝ) * (B : ℝ)^d) / (M+1) := by
  let μ := (rootedJointWalkLaw b d p rate)
  let H := rootedInfiniteSurvival (B := B) (b := b) lineCap trailCap incompleteCap expansion rank a M side
  let F n := rootedSurvival (B := B) (b := b) lineCap trailCap incompleteCap expansion rank hr a n M side
  let G n (z : JointScoreSample b d) :=
    -jointFiniteCanonicalScore (B := B) lineCap trailCap incompleteCap expansion rank hr
      [] Set.univ a a (fun _ => 0) 0 (fun _ _ => 0) (survivalReadout M) n
      (jointCylinderScoreFootprint (B := B) (b := b) n [] a a) (duplicateTape side z)
  have hH : Measurable H := measurable_rootedInfiniteSurvival (B := B)
    lineCap trailCap incompleteCap expansion rank a M side
  have hG (n : ℕ) : Measurable (G n) :=
    ((measurable_jointFiniteCanonicalScore (B := B) (b := b) lineCap trailCap incompleteCap
      expansion rank hr [] Set.univ a a (fun _ => 0) 0 (fun _ _ => 0) (survivalReadout M)
      (measurable_survivalReadout M) n (jointCylinderScoreFootprint (B := B) (b := b) n [] a a)).comp
        (measurable_duplicateTape (b := b) (d := d) side)).neg
  have hE : MeasurableSet {z | ∀ᶠ n in atTop, G n z = H z} := by
    rw [show {z | ∀ᶠ n in atTop, G n z = H z} =
      ⋃ m : ℕ, ⋂ n : ℕ, ⋂ _ : m ≤ n, {z | G n z = H z} from by ext z; simp [eventually_atTop]]
    exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => measurableSet_eq_fun (hG n) hH
  let D := gridDigitLaw b d
  let E := markedEnvironmentLaw d p
  let T := scoreCoinLaw d
  let U := latticeCutLaw d rate
  let _ : IsProbabilityMeasure D := by unfold D gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure T := by unfold T scoreCoinLaw; infer_instance
  have hmap := cutLastScoreSample_preserves (b := b) (d := d) p rate
  have hblank := (Measure.quasiMeasurePreserving_fst (μ := D.prod E) (ν := T)).ae
    ((Measure.quasiMeasurePreserving_snd (μ := D) (ν := E)).ae (markedEnvironment_blank_ae d p))
  have hd := (Measure.quasiMeasurePreserving_fst (μ := D.prod E) (ν := T)).ae
    ((Measure.quasiMeasurePreserving_fst (μ := D) (ν := E)).ae
      (digitRootBox_exhausts_ae (B := B) (d := d) hb (Nat.pos_of_ne_zero (NeZero.ne B))))
  have hlim : ∀ᵐ z ∂μ, ∀ᶠ n in atTop, G n z = H z := by
    change ∀ᵐ z ∂((D.prod (markedCutSampleLaw d p rate)).prod T), ∀ᶠ n in atTop, G n z = H z
    rw [← hmap.map_eq]
    apply (ae_map_iff hmap.measurable.aemeasurable hE).mpr
    apply (Measure.ae_prod_iff_ae_ae (hmap.measurable hE)).mpr
    filter_upwards [hblank,hd] with z hblank hbox
    filter_upwards [rootedSurvival_eventually_eq_infinite_slice (B := B) lineCap trailCap incompleteCap
      expansion rank hr a M side z.1.1 z.1.2 z.2.1 z.2.2 rate hpos hbox] with cut hc
    filter_upwards [hc] with n hn
    exact (rootedSurvival_eq_canonical_negative (B := B) lineCap trailCap incompleteCap expansion
      rank hr a n M side (cutLastScoreSample (z,cut)) hblank).symm.trans hn
  have hAE : ∀ᵐ z ∂μ, ∀ n, F n z = G n z := by
    have hgood := (Measure.quasiMeasurePreserving_fst (μ := D.prod (E.prod U)) (ν := T)).ae
      ((Measure.quasiMeasurePreserving_snd (μ := D) (ν := E.prod U)).ae
        ((Measure.quasiMeasurePreserving_fst (μ := E) (ν := U)).ae (markedEnvironment_blank_ae d p)))
    exact hgood.mono fun z hz n => rootedSurvival_eq_canonical_negative (B := B) lineCap trailCap
      incompleteCap expansion rank hr a n M side z hz
  have ht : Tendsto (fun n => ∫ z, F n z ∂μ) atTop (𝓝 (∫ z, H z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · exact fun n => (rootedSurvival_integrable (B := B) lineCap trailCap incompleteCap expansion
        rank hr a n M side p rate).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (rootedSurvival_nonneg (B := B) lineCap trailCap incompleteCap expansion
          rank hr a n M side z)]
        exact rootedSurvival_le_one (B := B) lineCap trailCap incompleteCap expansion rank hr a n M side z
    · filter_upwards [hAE,hlim] with z he hl
      exact tendsto_nhds_of_eventually_eq (hl.mono fun n hn => (he n).trans hn)
  exact le_of_tendsto ht (Eventually.of_forall fun n =>
    rootedSurvival_integral_le (B := B) lineCap trailCap incompleteCap expansion rank hr a n M side p rate)

/-- At a genuine fixed-rate cut source the actual infinite common-coin
walk reaches a named sink almost surely, jointly with the rooted
marking, hierarchy, cuts and signs. -/
theorem ae_rootedWalk_absorbs (hr : Function.Injective rank)
    (a : State d) (side : Bool) (hb : 1 < b) (p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ z ∂(rootedJointWalkLaw b d p rate), rootedOutgoingCutSource rank a (scoreSigned z) →
      ∃ (M : ℕ) (t : State d), (A[scoreSigned z]).headAt start[a,scoreSigned z]
        (if side then z.2.2.1 else z.2.2.2) M = .inr t := by
  let μ := (rootedJointWalkLaw b d p rate)
  let H M := rootedInfiniteSurvival (B := B) (b := b) lineCap trailCap incompleteCap expansion
    rank a M side
  let E : Set (JointScoreSample b d) := ⋂ M : ℕ, {z | H M z = 1}
  have hE : MeasurableSet E := MeasurableSet.iInter fun n =>
    (measurable_rootedInfiniteSurvival (B := B) lineCap trailCap incompleteCap expansion rank a n side)
      (measurableSet_singleton 1)
  have hm (M : ℕ) : μ.real E ≤ ∫ z, H M z ∂μ := by
    have hH : Integrable (H M) μ := by
      refine Integrable.of_bound
        (measurable_rootedInfiniteSurvival (B := B) lineCap trailCap incompleteCap expansion
          rank a M side).aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
      have hv : H M z = 0 ∨ H M z = 1 := by
        unfold H rootedInfiniteSurvival
        dsimp only
        by_cases hh : rootedOutgoingCutSource rank a (scoreSigned z) ∧
          chartHeadSite ((A[scoreSigned z]).headAt start[a,scoreSigned z]
            (if side then z.2.2.1 else z.2.2.2) M) ≠ none
        · exact Or.inr (ite_eq_left hh)
        · exact Or.inl (ite_eq_right hh)
      rcases hv with hv | hv <;> rw [hv] <;> norm_num
    have he : ∫ z, E.indicator (fun _ => (1 : ℝ)) z ∂μ = μ.real E := by
      rw [integral_indicator hE,integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul,mul_one]
      rfl
    rw [← he]
    apply integral_mono (Integrable.indicator (integrable_const _) hE) hH
    intro z
    by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem hz]
      exact le_of_eq (Set.mem_iInter.mp hz M).symm
    · rw [Set.indicator_of_notMem hz]
      unfold H rootedInfiniteSurvival
      dsimp only
      exact ite_nonneg zero_le_one le_rfl
  have hz : μ.real E ≤ 0 := by
    have hM : Tendsto (fun M : ℕ => (M : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact ge_of_tendsto (tendsto_const_nhds.div_atTop hM) (Eventually.of_forall fun M =>
      (hm M).trans (rootedInfiniteSurvival_integral_le (B := B) lineCap trailCap incompleteCap expansion
        rank hr a M side hb p rate hpos))
  have hzero : μ E = 0 := by
    have h := le_antisymm hz ENNReal.toReal_nonneg
    simpa [Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top] using h
  have hae : ∀ᵐ z ∂μ, z ∉ E := ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using hzero)
  filter_upwards [hae] with z hz hs
  by_contra! hn
  apply hz
  apply Set.mem_iInter.mpr
  intro M
  have hn' : chartHeadSite ((A[scoreSigned z]).headAt start[a,scoreSigned z]
        (if side then z.2.2.1 else z.2.2.2) M) ≠ none := by
    cases ht : (A[scoreSigned z]).headAt start[a,scoreSigned z]
        (if side then z.2.2.1 else z.2.2.2) M with
    | inl t => simp [chartHeadSite]
    | inr t => exact (hn M t ht).elim
  exact ite_eq_left (And.intro hs hn')

/-- For almost every actual signed graph, the conditional graph walk
from every named genuine source absorbs under its own independent
common coin tape. -/
theorem ae_rootedWalk_conditionalAbsorption (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ w ∂rootedSignedLaw b d p rate, ∀ a : State d, rootedOutgoingCutSource rank a w →
      ∀ᵐ coins ∂walkCoinLaw d, ∃ (M : ℕ) (t : State d),
        (A[w]).headAt start[a,w] coins M = .inr t := by
  let μ := rootedSignedLaw b d p rate
  let _ : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw gridDigitLaw commonSignLaw; infer_instance
  let ν := walkCoinLaw d
  let _ : IsProbabilityMeasure ν := walkCoinLaw_probability d
  have h (a : State d) : ∀ᵐ w ∂μ, rootedOutgoingCutSource rank a w →
      ∀ᵐ coins ∂ν, ∃ (M : ℕ) (t : State d), (A[w]).headAt start[a,w] coins M = .inr t := by
    let Q : Set (RootedSignedSample b d × (ℕ → PortCoin d)) :=
      {z | rootedOutgoingCutSource rank a z.1 →
        ∃ (M : ℕ) (t : State d), (A[z.1]).headAt start[a,z.1] z.2 M = .inr t}
    have hQ : MeasurableSet Q := by
      have he : Q = (Prod.fst ⁻¹' {w | rootedOutgoingCutSource rank a w})ᶜ ∪
          ⋃ M : ℕ, ⋃ t : State d,
            {z | (A[z.1]).headAt start[a,z.1] z.2 M = .inr t} := by
        ext z
        simp [Q,imp_iff_not_or]
      rw [he]
      refine (measurable_fst (measurableSet_rootedOutgoingSource (b := b) rank a)).compl.union ?_
      refine MeasurableSet.iUnion fun M => MeasurableSet.iUnion fun t => ?_
      exact (measurable_rootedInfiniteHeadAt (B := B) lineCap trailCap incompleteCap expansion
        rank M Prod.fst measurable_fst (fun z => start[a,z.1])
        ((measurable_rootedWalkSourceHead (B := B) (b := b) lineCap trailCap incompleteCap
          expansion a).comp measurable_fst) Prod.snd measurable_snd) (measurableSet_singleton _)
    let ρ := (gridDigitLaw b d).prod (markedCutSampleLaw d p rate)
    let signs := commonSignLaw d
    let _ : IsProbabilityMeasure signs := by unfold signs commonSignLaw; infer_instance
    let assoc := (measurePreserving_prodAssoc ρ signs (ν.prod ν)).symm
    have hfst : MeasurePreserving (Prod.fst : (ℕ → PortCoin d) × (ℕ → PortCoin d) → (ℕ → PortCoin d))
        (ν.prod ν) ν := measurePreserving_fst
    let m := (MeasurePreserving.id μ).prod hfst
    have hm : MeasurePreserving (fun z : JointScoreSample b d => (scoreSigned z,z.2.2.1))
        ((rootedJointWalkLaw b d p rate)) (μ.prod ν) := m.comp assoc
    have hAE : ∀ᵐ z ∂μ.prod ν, z ∈ Q := by
      rw [← hm.map_eq]
      apply (ae_map_iff hm.measurable.aemeasurable hQ).mpr
      exact ae_rootedWalk_absorbs (B := B) lineCap trailCap incompleteCap expansion rank hr a true
        hb p rate hpos
    filter_upwards [(Measure.ae_prod_iff_ae_ae hQ).mp hAE] with w hw hs
    exact hw.mono fun _ hq => hq hs
  exact ae_all_iff.mpr h

/-- Reproducing the finite named stars and genuine source head gives
convergence of full physical walk means on each fixed-rate cut slice.
The absorption premise is verified separately by
`ae_rootedWalk_conditionalAbsorption` on the original rooted law. -/
theorem rootedWalkMean_tendsto_exhaustion_slice (hr : Function.Injective rank)
    (a : State d) (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R)
    (digits : Fin d × ℕ → Fin b) (η : Site d → Bool × Matching d)
    (bits : State d → Bool) (rate : I) (hpos : 0 < (rate : ℝ))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (fun j k => digits (j,k)) n) :
    ∀ᵐ cut ∂latticeCutLaw d rate,
      let w : RootedSignedSample b d := ((digits,η,cut),bits)
      rootedOutgoingCutSource rank a w →
      (∀ᵐ coins ∂walkCoinLaw d, ∃ (M : ℕ) (t : State d), (A[w]).headAt start[a,w] coins M = .inr t) →
      Tendsto (fun n =>
        let V := CutVolume.mk (digitRootBox B (sampleDigits w.1) n) cut
        let K := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion (sampleMark w.1)
          (sampleMatching w.1) (sampleDigits w.1) cut n
        let O := V.orientationFromSigns (sampleMatching w.1) K
          (sharedPhysicalPathSigns V (sampleMatching w.1) rank hr bits)
        let head := ((namedReturn (sampleMatching w.1) (finiteBoxCut V) (K : Set (Site d))
          (.inr a)).map Prod.snd).getD (.inr a)
        chartWalkMean (physicalPortWalkChart V (sampleMatching w.1) K O) head f)
        atTop (𝓝 (chartWalkMean A[w] start[a,w] f)) := by
  let D := fun j k => digits (j,k)
  let boxes := digitRootBox B D
  let ω := fun x => (η x).2
  let mark := fun x => (η x).1
  let Kₙ cut n := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω D cut n
  let K cut := infiniteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω D cut
  have hCore := markedGridCore_eventually_ae (B := B) lineCap trailCap incompleteCap expansion
    mark ω D (Nat.pos_of_ne_zero (NeZero.ne b)) rate hpos hex
  filter_upwards [hCore,
    physicalPortWalkChart_eventually_ae ω rate hpos rank hr bits boxes Kₙ K hex hCore,
    all_active_namedAssignedReturns_ae ω rate hpos] with cut hcore hchart hreturn
  dsimp only
  intro hs habs
  let w : RootedSignedSample b d := ((digits,η,cut),bits)
  let V n := CutVolume.mk (boxes n) cut
  let S n := sharedPhysicalPathSigns (V n) ω rank hr bits
  let Aₙ n := physicalPortWalkChart (V n) ω (Kₙ cut n)
    ((V n).orientationFromSigns ω (Kₙ cut n) (S n))
  let startₙ n := ((namedReturn ω (finiteBoxCut (V n)) (Kₙ cut n : Set (Site d))
    (.inr a)).map Prod.snd).getD (.inr a)
  have ha : cut (physicalBond a) = true := hs.1
  have hA : A[w] = infinitePhysicalPortWalkChart ω cut (K cut) (sharedInfiniteForward ω cut rank bits) :=
    rootedInfiniteChart_eq_shared (B := B) lineCap trailCap incompleteCap expansion rank w hr hex
  have hstart : ∀ᶠ n in atTop, startₙ n = start[a,w] :=
    (namedReturn_boxMatching_eventually_eq ω cut (K cut) boxes (Kₙ cut) (fun _ => ω)
      (fun _ _ _ => rfl) hex hcore (.inr a) ha rfl (hreturn (.inr a) ha _)).mono
      fun _ hn => congrArg (fun r : Option (ℕ × PhysicalDart d) =>
        (r.map Prod.snd).getD (.inr a)) hn
  have hout : ∀ x, ∀ᶠ n in atTop, (Aₙ n).outgoing x = (A[w]).outgoing x := by
    intro x
    rw [hA]
    exact hchart.1 x
  have hend : ∀ x p, p ∈ (A[w]).outgoing x → ∀ᶠ n in atTop,
      (Aₙ n).jumpEnd (x,p) = (A[w]).jumpEnd (x,p) := by
    intro x p hp
    rw [hA] at hp ⊢
    exact hchart.2 x p hp
  exact chartWalkMean_tendsto_of_stabilizes A[w] Aₙ start[a,w] startₙ hstart hout hend habs f hR hf

end LorentzMirror.Homogenization
