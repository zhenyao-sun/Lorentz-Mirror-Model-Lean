import LorentzMirror.Homogenization.RootedCutoffShift
import LorentzMirror.Escape.Retention.PhysicalLineSpacing
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- A selected source's depth-cutoff event on the actual rooted
sample. The selector chooses one of the two independent tapes. -/
noncomputable def rootedSurvival (lineCap trailCap incompleteCap expansion : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : State d) (n M : ℕ) (side : Bool) (z : JointScoreSample b d) : ℝ :=
  let sample := z.1
  let V := CutVolume.mk (digitRootBox B (sampleDigits sample) n) (sampleCut sample)
  let ω := sampleMatching sample
  let K := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
    (sampleMark sample) ω (sampleDigits sample) (sampleCut sample) n
  finiteSourceSurvival V ω K (sharedPhysicalPathSigns V ω rank hr z.2.1) a M
    (if side then z.2.2.1 else z.2.2.2)

noncomputable def survivalReadout (M : ℕ) (A : PortWalkChart d) (q : PhysicalDart d)
    (_ : State d → ℂ) (tape : ℕ → PortCoin d) : ℂ :=
  if tape ∈ chartSurvival A q M then 1 else 0

theorem measurable_survivalReadout (M : ℕ) (A : PortWalkChart d)
    (q : PhysicalDart d) (f : State d → ℂ) : Measurable (survivalReadout M A q f) :=
  measurable_const.ite (measurableSet_chartSurvival A q M) measurable_const

private theorem physicalBoxScore_survival (V : CutVolume d) (ω : Environment d)
    (K : Finset (Site d)) (s : V.PathSigns ω) (mark : Site d → Bool)
    (a : State d) (M : ℕ) (tape : ℕ → PortCoin d) :
    physicalBoxScoreWith (survivalReadout M) V ω s K mark [] Set.univ a a
      (fun _ => 0) 0 (fun _ _ => 0) (tape,tape) =
      - finiteSourceSurvival V ω K s a M tape := by
  unfold physicalBoxScoreWith finiteSourceSurvival
  dsimp only
  simp only [Set.mem_univ,true_and,and_self,chartSurvival,survivalReadout,Set.mem_ofPred_eq]
  have hs (q : State d) :
      ((terminalReadout ω (keptBonds V.sites V.cuts) (reverseState q)).map
          ((fun _ : State d => (0 : ℂ)) ∘ Prod.snd)).getD 0 = 0 := by
    cases terminalReadout _ _ _ <;> rfl
  rw [hs]
  by_cases h : rootedFiniteSourceAt V ω s a
  · simp only [h,true_and,ite_true]
    split <;> rename_i hh <;> norm_num [hh,exitScore,payoffPair]
  · simp only [h,false_and,ite_false,neg_zero]

def duplicateTape (side : Bool) (z : JointScoreSample b d) : JointScoreSample b d :=
  let tape := if side then z.2.2.1 else z.2.2.2
  (z.1,z.2.1,tape,tape)

theorem measurable_duplicateTape (side : Bool) :
    Measurable (duplicateTape (b := b) (d := d) side) := by
  cases side
  · change Measurable (fun z : JointScoreSample b d => (z.1,z.2.1,z.2.2.2,z.2.2.2))
    fun_prop
  · change Measurable (fun z : JointScoreSample b d => (z.1,z.2.1,z.2.2.1,z.2.2.1))
    fun_prop

theorem rootedSurvival_eq_canonical_negative
    (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (a : State d) (n M : ℕ) (side : Bool)
    (z : JointScoreSample b d)
    (hblank : ∀ x, sampleMark z.1 x = false → sampleMatching z.1 x = Matching.straight d) :
    rootedSurvival (B := B) lineCap trailCap incompleteCap expansion rank hr a n M side z =
    - jointFiniteCanonicalScore (B := B) lineCap trailCap incompleteCap expansion rank hr
      [] Set.univ a a (fun _ => 0) 0 (fun _ _ => 0) (survivalReadout M) n
      (jointCylinderScoreFootprint (B := B) (b := b) n [] a a) (duplicateTape side z) := by
  let Q := jointCylinderScoreFootprint (B := B) (b := b) n ([] : List (State d)) a a
  have hQ : internalBonds (digitRootBox B (sampleDigits z.1) n) ⊆ Q := by
    change internalBonds (digitRootBox B (fun j k => z.1.1 (j,k)) n) ⊆ Q
    rw [← digitRootBox_extendDigitPrefix n z.1.1]
    intro q hq
    exact Finset.mem_union_left _ (internalBonds_subset_jointScoreFootprint n a a
      (readDigitPrefix n z.1.1) hq)
  have ha : physicalBond a ∈ Q := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  rw [jointFiniteCanonicalScore_eq_rootedPhysicalBoxScore (B := B) lineCap trailCap incompleteCap
    expansion rank hr [] Set.univ a a (fun _ => 0) 0 (fun _ _ => 0) (survivalReadout M) n Q
      (duplicateTape side z) hblank hQ ha ha (by simp)]
  unfold rootedPhysicalBoxScore duplicateTape
  dsimp only
  rw [physicalBoxScore_survival,neg_neg]
  rfl

theorem rootedSurvival_nonneg (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (a : State d) (n M : ℕ) (side : Bool)
    (z : JointScoreSample b d) :
    0 ≤ rootedSurvival (B := B) lineCap trailCap incompleteCap expansion rank hr a n M side z := by
  unfold rootedSurvival finiteSourceSurvival
  dsimp only
  split_ifs <;> norm_num

theorem rootedSurvival_le_one (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (a : State d) (n M : ℕ) (side : Bool)
    (z : JointScoreSample b d) :
    rootedSurvival (B := B) lineCap trailCap incompleteCap expansion rank hr a n M side z ≤ 1 := by
  unfold rootedSurvival finiteSourceSurvival
  dsimp only
  split_ifs <;> norm_num

theorem rootedSurvival_integrable (lineCap trailCap incompleteCap expansion : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (a : State d)
    (n M : ℕ) (side : Bool) (p : ℝ) (rate : I) :
    Integrable (rootedSurvival (B := B) (b := b) lineCap trailCap incompleteCap expansion rank hr a n M side)
      (((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d)) := by
  let D := gridDigitLaw b d
  let E := markedEnvironmentLaw d p
  let U := latticeCutLaw d rate
  let T := scoreCoinLaw d
  let _ : IsProbabilityMeasure D := by unfold D gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure T := by unfold T scoreCoinLaw; infer_instance
  have hBlank := (Measure.quasiMeasurePreserving_fst (μ := D.prod (E.prod U)) (ν := T)).ae
    ((Measure.quasiMeasurePreserving_snd (μ := D) (ν := E.prod U)).ae
      ((Measure.quasiMeasurePreserving_fst (μ := E) (ν := U)).ae (markedEnvironment_blank_ae d p)))
  have hEq := hBlank.mono fun z hz => rootedSurvival_eq_canonical_negative (B := B)
    lineCap trailCap incompleteCap expansion rank hr a n M side z hz
  have hF := (measurable_jointFiniteCanonicalScore (B := B) (b := b) lineCap trailCap incompleteCap
    expansion rank hr [] Set.univ a a (fun _ => 0) 0 (fun _ _ => 0) (survivalReadout M)
    (measurable_survivalReadout M) n (jointCylinderScoreFootprint (B := B) (b := b) n [] a a)).comp
      (measurable_duplicateTape (b := b) (d := d) side)
  apply Integrable.of_bound (hF.neg.aestronglyMeasurable.congr ?_) 1
  swap
  · filter_upwards [hEq] with z hz
    exact hz.symm
  exact ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (rootedSurvival_nonneg (B := B) lineCap trailCap incompleteCap
      expansion rank hr a n M side z)]
    exact rootedSurvival_le_one (B := B) lineCap trailCap incompleteCap expansion rank hr a n M side z

/-- Express the rooted survival on a fixed digit slice as a measurable
finite-coordinate observation of the marked physical profile. -/
private theorem rootedSurvival_slice_aemeasurable (lineCap trailCap incompleteCap expansion : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (a : State d)
    (n M : ℕ) (side : Bool) (p : ℝ) (rate : I) (digits : Fin d × ℕ → Fin b) :
    AEMeasurable (fun z : MarkedCutSample d × ScoreCoins d =>
      rootedSurvival (B := B) lineCap trailCap incompleteCap expansion rank hr a n M side
        ((digits,z.1),z.2)) ((markedCutSampleLaw d p rate).prod (scoreCoinLaw d)) := by
  let E := markedEnvironmentLaw d p
  let U := latticeCutLaw d rate
  let T := scoreCoinLaw d
  have hBlank := (Measure.quasiMeasurePreserving_fst (μ := E.prod U) (ν := T)).ae
    ((Measure.quasiMeasurePreserving_fst (μ := E) (ν := U)).ae (markedEnvironment_blank_ae d p))
  let P (z : MarkedCutSample d × ScoreCoins d) : JointScoreSample b d := ((digits,z.1),z.2)
  have hP : Measurable P := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hEq := hBlank.mono fun z hz => rootedSurvival_eq_canonical_negative (B := B)
    lineCap trailCap incompleteCap expansion rank hr a n M side (P z) hz
  have hF := (measurable_jointFiniteCanonicalScore (B := B) (b := b) lineCap trailCap incompleteCap
    expansion rank hr [] Set.univ a a (fun _ => 0) 0 (fun _ _ => 0) (survivalReadout M)
    (measurable_survivalReadout M) n (jointCylinderScoreFootprint (B := B) (b := b) n [] a a)).comp
      ((measurable_duplicateTape (b := b) (d := d) side).comp hP)
  apply hF.neg.aemeasurable.congr
  filter_upwards [hEq] with z hz
  exact hz.symm

theorem translateMarkedCutSample_cancel (x : Site d) (z : MarkedCutSample d) :
    translateMarkedCutSample x (translateMarkedCutSample (-x) z) = z := by
  apply Prod.ext
  · funext y
    simp [translateMarkedCutSample,← add_assoc]
  · funext e
    change z.2 (shiftBond (-x) (shiftBond x e)) = z.2 e
    exact congrArg z.2 ((shiftBond x).symm_apply_apply e)

theorem digitAmbientRoot_surjective (n : ℕ) :
    Function.Surjective (fun z : Fin d × ℕ → Fin b => digitAmbientRoot (fun j k => z (j,k)) n) := by
  intro c
  by_contra h
  have hz : (fun z : Fin d × ℕ → Fin b => digitAmbientRoot (fun j k => z (j,k)) n)
      ⁻¹' {c} = ∅ := by
    ext z
    exact ⟨fun hz => h ⟨z,hz⟩,False.elim⟩
  have he := congrArg (fun μ : Measure (AmbientCell d (b^n)) => μ {c})
    (digitAmbientRoot_map (b := b) (d := d) n)
  rw [Measure.map_apply (measurable_digitAmbientRoot n) (measurableSet_singleton _),hz,
    measure_empty,uniformOn_univ,Measure.count_singleton,one_div] at he
  exact (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) he.symm

private noncomputable def centeredSourceAtRoot
    (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (a : State d) (n M : ℕ) (side : Bool)
    (c : AmbientCell d (b^n)) (z : MarkedCutSample d × ScoreCoins d) : ℝ :=
  let x := ambientCellCorner B c
  let V := CutVolume.mk (cube d (B*b^n)) z.1.2
  let U := rebaseVolume V x
  let ω := fun y => (z.1.1 y).2
  let K := uncenteredMarkedGridCore (B := B) (b := b) lineCap trailCap incompleteCap expansion
    (fun y => (z.1.1 y).1) ω z.1.2 n
  finiteSourceSurvival U (translate x ω) (rebaseBox K x)
    (sharedPhysicalPathSigns U (translate x ω) rank hr z.2.1) a M
      (if side then z.2.2.1 else z.2.2.2)

private theorem centeredSourceAtRoot_eq_rootedSurvival
    (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (a : State d) (n M : ℕ) (side : Bool)
    (digits : Fin d × ℕ → Fin b) (z : MarkedCutSample d × ScoreCoins d) :
    let c := digitAmbientRoot (fun j k => digits (j,k)) n
    centeredSourceAtRoot (B := B) lineCap trailCap incompleteCap expansion rank hr a n M side c z =
      rootedSurvival (B := B) lineCap trailCap incompleteCap expansion rank hr a n M side
        ((digits,translateMarkedCutSample (ambientCellCorner B c) z.1),z.2) := by
  intro c
  let x := ambientCellCorner B c
  let V := CutVolume.mk (cube d (B*b^n)) z.1.2
  let U := rebaseVolume V x
  let ω := fun y => (z.1.1 y).2
  let mark := fun y => (z.1.1 y).1
  let K := uncenteredMarkedGridCore (B := B) (b := b) lineCap trailCap incompleteCap expansion
    mark ω z.1.2 n
  have hK := finiteMarkedGridCore_eq_rebase_uncentered (B := B) lineCap trailCap incompleteCap
    expansion mark ω z.1.2 (fun j k => digits (j,k)) n
  change finiteSourceSurvival U (translate x ω) (rebaseBox K x)
    (sharedPhysicalPathSigns U (translate x ω) rank hr z.2.1) a M _ =
    finiteSourceSurvival U (translate x ω)
      (finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
        (fun y => mark (x+y)) (translate x ω) (fun j k => digits (j,k)) (z.1.2 ∘ shiftBond x) n)
      (sharedPhysicalPathSigns U (translate x ω) rank hr z.2.1) a M _
  rw [hK]

private theorem centeredSourceAtRoot_aemeasurable (lineCap trailCap incompleteCap expansion : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (a : State d)
    (n M : ℕ) (side : Bool) (p : ℝ) (rate : I) (c : AmbientCell d (b^n)) :
    AEMeasurable (centeredSourceAtRoot (B := B) lineCap trailCap incompleteCap expansion
      rank hr a n M side c) ((markedCutSampleLaw d p rate).prod (scoreCoinLaw d)) := by
  obtain ⟨digits,hd⟩ := digitAmbientRoot_surjective n c
  change digitAmbientRoot (fun j k => digits (j,k)) n = c at hd
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (scoreCoinLaw d) := by unfold scoreCoinLaw; infer_instance
  let P := (translateMarkedCutSample_preserves p rate (ambientCellCorner B c)).prod
    (MeasurePreserving.id (scoreCoinLaw d))
  have h := (rootedSurvival_slice_aemeasurable (B := B) lineCap trailCap incompleteCap expansion
    rank hr a n M side p rate digits).comp_quasiMeasurePreserving P.quasiMeasurePreserving
  apply h.congr
  exact ae_of_all _ fun z => by
    have he := centeredSourceAtRoot_eq_rootedSurvival (B := B) lineCap trailCap
      incompleteCap expansion rank hr a n M side digits z
    dsimp only at he
    rw [hd] at he
    exact he.symm

private theorem centeredSourceAtRoot_joint_integrable (lineCap trailCap incompleteCap expansion : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (a : State d)
    (n M : ℕ) (side : Bool) (p : ℝ) (rate : I) :
    Integrable (Function.uncurry (centeredSourceAtRoot (B := B) lineCap trailCap incompleteCap
      expansion rank hr a n M side)) ((uniformOn (Set.univ : Set (AmbientCell d (b^n)))).prod
        ((markedCutSampleLaw d p rate).prod (scoreCoinLaw d))) := by
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (scoreCoinLaw d) := by unfold scoreCoinLaw; infer_instance
  let μ := (markedCutSampleLaw d p rate).prod (scoreCoinLaw d)
  let ν := uniformOn (Set.univ : Set (AmbientCell d (b^n)))
  let F : AmbientCell d (b^n) → MarkedCutSample d × ScoreCoins d → ℝ :=
    centeredSourceAtRoot (B := B) lineCap trailCap incompleteCap expansion rank hr a n M side
  have hF (c : AmbientCell d (b^n)) : AEMeasurable (F c) μ :=
    centeredSourceAtRoot_aemeasurable (B := B) (b := b) lineCap trailCap incompleteCap expansion
      rank hr a n M side p rate c
  let G (c : AmbientCell d (b^n)) := (hF c).mk (F c)
  have hG : Measurable (Function.uncurry G) :=
    measurable_from_prod_countable_right fun c => (hF c).measurable_mk
  have he : ∀ᵐ z ∂μ, ∀ c, F c z = G c z :=
    ae_all_iff.mpr fun c => (hF c).ae_eq_mk
  have hEq : Function.uncurry F =ᵐ[ν.prod μ] Function.uncurry G :=
    ((Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae he).mono fun z hz => hz z.1
  apply Integrable.of_bound (hG.aestronglyMeasurable.congr hEq.symm) 1
  exact ae_of_all _ fun z => by
    change ‖F z.1 z.2‖ ≤ 1
    unfold F centeredSourceAtRoot finiteSourceSurvival
    dsimp only
    split_ifs <;> norm_num

/-- Uniform ambient-cell sampling and physical translation on the
original marked-and-cut field, with any independent auxiliary tape. -/
theorem uncenterMarkedSample_preserves {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (n : ℕ) (p : ℝ) (rate : I) :
    MeasurePreserving
      (fun z : (RootedGridSample b d) × A =>
        let c := digitAmbientRoot (sampleDigits z.1) n
        (c,translateMarkedCutSample (-ambientCellCorner B c) z.1.2,z.2))
      (((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod μ)
      ((uniformOn (Set.univ : Set (AmbientCell d (b^n)))).prod
        ((markedCutSampleLaw d p rate).prod μ)) := by
  let D := gridDigitLaw b d
  let E := markedCutSampleLaw d p rate
  let T := μ
  let ν := uniformOn (Set.univ : Set (AmbientCell d (b^n)))
  let _ : IsProbabilityMeasure D := by unfold D gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure T := inferInstanceAs (IsProbabilityMeasure μ)
  let _ : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let root (ξ : Fin d × ℕ → Fin b) := digitAmbientRoot (fun j k => ξ (j,k)) n
  have hroot : MeasurePreserving root D ν := ⟨measurable_digitAmbientRoot n,digitAmbientRoot_map n⟩
  have hshift : Measurable (fun z : AmbientCell d (b^n) × MarkedCutSample d =>
      translateMarkedCutSample (-ambientCellCorner B z.1) z.2) :=
    measurable_from_prod_countable_right fun c =>
      (translateMarkedCutSample_preserves p rate (-ambientCellCorner B c)).measurable
  let h₁ := hroot.skew_product (g := fun z => translateMarkedCutSample (-ambientCellCorner B (root z)))
    (hshift.comp ((hroot.measurable.comp measurable_fst).prodMk measurable_snd))
    (ae_of_all _ fun z => (translateMarkedCutSample_preserves p rate (-ambientCellCorner B (root z))).map_eq)
  exact (measurePreserving_prodAssoc ν E T).comp (h₁.prod (MeasurePreserving.id T))

private theorem uncenterScoreSample_preserves (n : ℕ) (p : ℝ) (rate : I) :
    MeasurePreserving
      (fun z : JointScoreSample b d =>
        let c := digitAmbientRoot (sampleDigits z.1) n
        (c,translateMarkedCutSample (-ambientCellCorner B c) z.1.2,z.2))
      (((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d))
      ((uniformOn (Set.univ : Set (AmbientCell d (b^n)))).prod
        ((markedCutSampleLaw d p rate).prod (scoreCoinLaw d))) := by
  let : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let : IsProbabilityMeasure (scoreCoinLaw d) := by unfold scoreCoinLaw; infer_instance
  exact uncenterMarkedSample_preserves (B := B) (b := b) (scoreCoinLaw d) n p rate

private theorem measurable_finiteSourceSurvival (V : CutVolume d) (ω : Environment d)
    (K : Finset (Site d)) (s : V.PathSigns ω) (a : State d) (M : ℕ) :
    Measurable (finiteSourceSurvival V ω K s a M) := by
  let A := physicalPortWalkChart V ω K (V.orientationFromSigns ω K s)
  let start := ((namedReturn ω (finiteBoxCut V) (K : Set (Site d)) (.inr a)).map Prod.snd).getD (.inr a)
  have hm : MeasurableSet {tape : ℕ → PortCoin d | rootedFiniteSourceAt V ω s a ∧
      chartHeadSite (A.headAt start tape M) ≠ none} :=
    (show MeasurableSet {tape : ℕ → PortCoin d | rootedFiniteSourceAt V ω s a} from
      MeasurableSet.const _).inter (measurableSet_chartSurvival A start M)
  unfold finiteSourceSurvival
  exact measurable_const.ite hm measurable_const

private theorem centeredSourceAtRoot_integral_signs (lineCap trailCap incompleteCap expansion : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (a : State d)
    (n M : ℕ) (side : Bool) (c : AmbientCell d (b^n)) (z : MarkedCutSample d) :
    let V := CutVolume.mk (cube d (B*b^n)) z.2
    let ω := fun y => (z.1 y).2
    let K := uncenteredMarkedGridCore (B := B) (b := b) lineCap trailCap incompleteCap expansion
      (fun y => (z.1 y).1) ω z.2 n
    let q := shiftState (ambientCellCorner B c) a
    (∫ coins, centeredSourceAtRoot (B := B) lineCap trailCap incompleteCap expansion rank hr
      a n M side c (z,coins) ∂scoreCoinLaw d) =
    ∫ coins, finiteSourceSurvival V ω K (sharedPhysicalPathSigns V ω rank hr coins.1) q M
      (if side then coins.2.1 else coins.2.2) ∂scoreCoinLaw d := by
  intro V ω K q
  let x := ambientCellCorner B c
  let U := rebaseVolume V x
  let E := pathSignsTransport (rebaseFullJumpEquiv V x ω) (rebaseFullJumpEquiv_reverse V x ω)
  let F (s : V.PathSigns ω × ((ℕ → PortCoin d) × (ℕ → PortCoin d))) :=
    finiteSourceSurvival V ω K s.1 q M (if side then s.2.1 else s.2.2)
  have hF : Measurable F := by
    apply measurable_from_prod_countable_right
    intro s
    exact (measurable_finiteSourceSurvival V ω K s q M).comp
      (by cases side <;> first | exact measurable_snd | exact measurable_fst)
  let f₁ := Prod.map (E ∘ sharedPhysicalPathSigns U (translate x ω) rank hr)
    (id : ((ℕ → PortCoin d) × (ℕ → PortCoin d)) → _)
  let f₂ := Prod.map (sharedPhysicalPathSigns V ω rank hr)
    (id : ((ℕ → PortCoin d) × (ℕ → PortCoin d)) → _)
  have hS (V : CutVolume d) (ω : Environment d) :
      Measurable (sharedPhysicalPathSigns V ω rank hr) :=
    measurable_to_countable' (measurableSet_sharedPhysicalPathSigns V ω rank hr)
  have hf₁ : Measurable f₁ := ((measurable_of_countable E).comp
    ((hS U (translate x ω)).comp measurable_fst)).prodMk measurable_snd
  have hf₂ : Measurable f₂ := ((hS V ω).comp measurable_fst).prodMk measurable_snd
  have hm : (scoreCoinLaw d).map f₁ = (scoreCoinLaw d).map f₂ :=
    rebaseCommonSignTapes_law V x ω rank rank hr hr
  calc
    _ = ∫ z, F (f₁ z) ∂scoreCoinLaw d := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => finiteSourceSurvival_rebase V x ω K
        (sharedPhysicalPathSigns U (translate x ω) rank hr z.1) a M _
    _ = ∫ z, F z ∂(scoreCoinLaw d).map f₁ :=
      (integral_map hf₁.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ z, F z ∂(scoreCoinLaw d).map f₂ := by rw [hm]
    _ = _ := integral_map hf₂.aemeasurable hF.aestronglyMeasurable

private theorem finiteSourceSurvival_integral_tapes (V : CutVolume d) (ω : Environment d)
    (K : Finset (Site d)) (s : V.PathSigns ω) (q : State d) (M : ℕ) (side : Bool) :
    (∫ coins : (ℕ → PortCoin d) × (ℕ → PortCoin d),
      finiteSourceSurvival V ω K s q M (if side then coins.1 else coins.2)
      ∂(walkCoinLaw d).prod (walkCoinLaw d)) =
    ∫ tape, finiteSourceSurvival V ω K s q M tape ∂walkCoinLaw d := by
  cases side
  · change (∫ coins : (ℕ → PortCoin d) × (ℕ → PortCoin d),
      finiteSourceSurvival V ω K s q M coins.2 ∂(walkCoinLaw d).prod (walkCoinLaw d)) = _
    rw [← integral_map measurable_snd.aemeasurable
      (measurable_finiteSourceSurvival V ω K s q M).aestronglyMeasurable,Measure.map_snd_prod]
    simp
  · change (∫ coins : (ℕ → PortCoin d) × (ℕ → PortCoin d),
      finiteSourceSurvival V ω K s q M coins.1 ∂(walkCoinLaw d).prod (walkCoinLaw d)) = _
    rw [← integral_map measurable_fst.aemeasurable
      (measurable_finiteSourceSurvival V ω K s q M).aestronglyMeasurable,Measure.map_fst_prod]
    simp

private theorem centeredSourceAtRoot_sum_integrals_le
    (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : State d) (n M : ℕ) (side : Bool) (z : MarkedCutSample d) :
    (∑ c : AmbientCell d (b^n), ∫ coins, centeredSourceAtRoot (B := B) lineCap trailCap
      incompleteCap expansion rank hr a n M side c (z,coins) ∂scoreCoinLaw d) /
      Fintype.card (AmbientCell d (b^n)) ≤ (4 * (d : ℝ) * (B : ℝ)^d) / (M+1) := by
  let V := CutVolume.mk (cube d (B*b^n)) z.2
  let ω := fun y => (z.1 y).2
  let K := uncenteredMarkedGridCore (B := B) (b := b) lineCap trailCap incompleteCap expansion
    (fun y => (z.1 y).1) ω z.2 n
  let signs := sharedPhysicalPathSigns V ω rank hr
  let H (c : AmbientCell d (b^n)) (bits : State d → Bool) (tape : ℕ → PortCoin d) :=
    finiteSourceSurvival V ω K (signs bits) (shiftState (ambientCellCorner B c) a) M tape
  let ν := commonSignLaw d
  let τ := walkCoinLaw d
  let _ : IsProbabilityMeasure ν := by unfold ν commonSignLaw; infer_instance
  have hH (c : AmbientCell d (b^n)) :
      Integrable (fun z : (State d → Bool) × ((ℕ → PortCoin d) × (ℕ → PortCoin d)) =>
        H c z.1 (if side then z.2.1 else z.2.2)) (ν.prod (τ.prod τ)) := by
    have hm : Measurable signs :=
      measurable_to_countable' (measurableSet_sharedPhysicalPathSigns V ω rank hr)
    have hfun : Measurable (fun z : V.PathSigns ω × (ℕ → PortCoin d) =>
        finiteSourceSurvival V ω K z.1 (shiftState (ambientCellCorner B c) a) M z.2) :=
      measurable_from_prod_countable_right fun s => measurable_finiteSourceSurvival V ω K s _ M
    have hside : Measurable (fun z : (State d → Bool) × ((ℕ → PortCoin d) × (ℕ → PortCoin d)) =>
        if side then z.2.1 else z.2.2) := by
      cases side <;> simp only [reduceCtorEq,ite_false,ite_true] <;> fun_prop
    exact Integrable.of_bound (hfun.comp ((hm.comp measurable_fst).prodMk hside)).aestronglyMeasurable
      1 (ae_of_all _ fun z => by unfold H finiteSourceSurvival; dsimp only; split_ifs <;> norm_num)
  have hInner (c : AmbientCell d (b^n)) :
      Integrable (fun bits => ∫ tape, H c bits tape ∂τ) ν := by
    have h := (hH c).integral_prod_left
    have he (bits : State d → Bool) :
        (∫ t : (ℕ → PortCoin d) × (ℕ → PortCoin d), H c bits
          (if side then t.1 else t.2) ∂τ.prod τ) = ∫ tape, H c bits tape ∂τ :=
      finiteSourceSurvival_integral_tapes V ω K (signs bits) (shiftState (ambientCellCorner B c) a) M side
    exact h.congr (ae_of_all _ he)
  have hOnce (c : AmbientCell d (b^n)) :
      (∫ coins, centeredSourceAtRoot (B := B) lineCap trailCap incompleteCap expansion
        rank hr a n M side c (z,coins) ∂scoreCoinLaw d) =
      ∫ bits, ∫ tape, H c bits tape ∂τ ∂ν := by
    rw [centeredSourceAtRoot_integral_signs (B := B)]
    change (∫ h, H c h.1 (if side then h.2.1 else h.2.2) ∂ν.prod (τ.prod τ)) = _
    rw [integral_prod _ (hH c)]
    apply integral_congr_ae
    exact ae_of_all _ fun bits => finiteSourceSurvival_integral_tapes V ω K (signs bits)
      (shiftState (ambientCellCorner B c) a) M side
  simp_rw [hOnce]
  rw [← integral_finset_sum _ (fun c _ => hInner c),← integral_div]
  calc
    _ ≤ ∫ _ : State d → Bool, (4 * (d : ℝ) * (B : ℝ)^d) / (M+1) ∂ν := by
      apply integral_mono (by
        apply Integrable.div_const
        exact integrable_finset_sum _ (fun c _ => hInner c)) (integrable_const _)
      intro bits
      exact finiteSourceSurvival_uniformCells_le V ω K (signs bits) a.1 a.2
        (Nat.pos_of_ne_zero (NeZero.ne B)) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne b)) _) rfl M
    _ = _ := by simp

set_option maxHeartbeats 1500000 in
/-- A genuine selected physical root has its exact uniform-cell walk
tail bound in the joint rooted marked, cut, sign and two-tape law. -/
theorem rootedSurvival_integral_le (lineCap trailCap incompleteCap expansion : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (a : State d)
    (n M : ℕ) (side : Bool) (p : ℝ) (rate : I) :
    (∫ z, rootedSurvival (B := B) (b := b) lineCap trailCap incompleteCap expansion rank hr
      a n M side z ∂((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod
        (scoreCoinLaw d)) ≤ (4 * (d : ℝ) * (B : ℝ)^d) / (M+1) := by
  let E := markedCutSampleLaw d p rate
  let T := scoreCoinLaw d
  let ν := uniformOn (Set.univ : Set (AmbientCell d (b^n)))
  let μ := ((gridDigitLaw b d).prod E).prod T
  let H := rootedSurvival (B := B) (b := b) lineCap trailCap incompleteCap expansion rank hr a n M side
  let F : AmbientCell d (b^n) → MarkedCutSample d × ScoreCoins d → ℝ :=
    centeredSourceAtRoot (B := B) lineCap trailCap incompleteCap expansion rank hr a n M side
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure T := by unfold T scoreCoinLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hF : Integrable (Function.uncurry F) (ν.prod (E.prod T)) :=
    centeredSourceAtRoot_joint_integrable (B := B) lineCap trailCap incompleteCap expansion
      rank hr a n M side p rate
  let e (z : JointScoreSample b d) :=
    (digitAmbientRoot (sampleDigits z.1) n,
      translateMarkedCutSample (-ambientCellCorner B (digitAmbientRoot (sampleDigits z.1) n)) z.1.2,
        z.2)
  have he : MeasurePreserving e μ (ν.prod (E.prod T)) := uncenterScoreSample_preserves (B := B) n p rate
  have hExact (z : JointScoreSample b d) : H z = Function.uncurry F (e z) := by
    let c := digitAmbientRoot (sampleDigits z.1) n
    let x := ambientCellCorner B c
    obtain ⟨⟨digits,⟨m,cut⟩⟩,⟨s,t⟩⟩ := z
    have h := centeredSourceAtRoot_eq_rootedSurvival (B := B) lineCap trailCap incompleteCap
      expansion rank hr a n M side digits (translateMarkedCutSample (-x) (m,cut),s,t)
    dsimp only at h
    change F c (translateMarkedCutSample (-x) (m,cut),s,t) = H
      ((digits,translateMarkedCutSample x (translateMarkedCutSample (-x) (m,cut))),s,t) at h
    rw [translateMarkedCutSample_cancel] at h
    exact h.symm
  let S (z : (AmbientCell d (b^n) × MarkedCutSample d) × ScoreCoins d) := F z.1.1 (z.1.2,z.2)
  let assoc := measurePreserving_prodAssoc ν E T
  have hS : Integrable S ((ν.prod E).prod T) := assoc.integrable_comp_of_integrable hF
  have hMap : (∫ z, H z ∂μ) = ∫ z, F z.1 z.2 ∂ν.prod (E.prod T) := by
    simp only [hExact]
    rw [← he.map_eq]
    exact (integral_map he.measurable.aemeasurable (he.map_eq.symm ▸ hF.aestronglyMeasurable)).symm
  change (∫ z, H z ∂μ) ≤ _
  rw [hMap]
  have hAssoc : (∫ z, F z.1 z.2 ∂ν.prod (E.prod T)) = ∫ z, S z ∂(ν.prod E).prod T := by
    rw [← assoc.map_eq]
    exact integral_map assoc.measurable.aemeasurable (assoc.map_eq.symm ▸ hF.aestronglyMeasurable)
  rw [hAssoc,integral_prod S hS,integral_prod_symm _ hS.integral_prod_left]
  calc
    _ ≤ ∫ _ : MarkedCutSample d, (4 * (d : ℝ) * (B : ℝ)^d) / (M+1) ∂E := by
      apply integral_mono hS.integral_prod_left.integral_prod_right (integrable_const _)
      intro z
      change (∫ c, ∫ coins, F c (z,coins) ∂T ∂ν) ≤ _
      have hν : ν = (↑(Fintype.card (AmbientCell d (b^n))) : ℝ≥0∞)⁻¹ • Measure.count := by
        apply Measure.ext
        intro s hs
        rw [show ν s = Measure.count s / Fintype.card (AmbientCell d (b^n)) from uniformOn_univ,
          Measure.smul_apply,smul_eq_mul,ENNReal.div_eq_inv_mul]
      rw [hν,integral_smul_measure,integral_count]
      simp only [ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul]
      rw [mul_comm,← div_eq_mul_inv]
      exact centeredSourceAtRoot_sum_integrals_le (B := B) lineCap trailCap incompleteCap expansion
        rank hr a n M side z
    _ = _ := by simp [E]

end LorentzMirror.Homogenization
