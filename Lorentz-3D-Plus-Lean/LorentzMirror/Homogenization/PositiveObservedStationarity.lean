import LorentzMirror.Homogenization.RootedGraphStability
import LorentzMirror.Homogenization.FairSignTransport
import LorentzMirror.Homogenization.NamedRouteCellTranslation
import LorentzMirror.Homogenization.RootedScoreProjection

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- Realized physical directions of the cut pieces. Inactive ports
carry the false sentinel used in the original graph report. -/
noncomputable def positiveForward (rank : State d → ℕ) (z : RootedSignedSample b d)
    (a : State d) : Bool :=
  decide (Active (sampleMatching z.1) (infiniteKept (sampleCut z.1)) a ∧
    hasOutgoingPathWitness rank a z)

theorem measurable_positiveForward (rank : State d → ℕ) :
    Measurable (positiveForward (b := b) rank) := by
  apply measurable_pi_iff.mpr
  intro a
  have he : MeasurableSet {z : RootedSignedSample b d |
      Active (sampleMatching z.1) (infiniteKept (sampleCut z.1)) a ∧ hasOutgoingPathWitness rank a z} :=
    (measurable_fst (measurableSet_sampleInfiniteActive a)).inter
      (measurableSet_hasOutgoingPathWitness rank a)
  let G (z : RootedSignedSample b d) := if z ∈ {z |
      Active (sampleMatching z.1) (infiniteKept (sampleCut z.1)) a ∧
        hasOutgoingPathWitness rank a z} then true else false
  have hG : Measurable G := measurable_const.ite he measurable_const
  convert hG using 1
  funext z
  unfold G positiveForward
  split <;> simp_all

noncomputable def observePositiveSigns (rank : State d → ℕ) (z : RootedSignedSample b d) :
    RootedSignedSample b d :=
  (z.1,positiveForward rank z)

theorem measurable_observePositiveSigns (rank : State d → ℕ) :
    Measurable (observePositiveSigns (b := b) rank) :=
  measurable_fst.prodMk (measurable_positiveForward rank)

noncomputable def positiveObservedLaw (b d : ℕ) [NeZero b] (p : ℝ) (rate : I)
    (rank : State d → ℕ) : Measure (RootedSignedSample b d) :=
  (rootedSignedLaw b d p rate).map (observePositiveSigns rank)

theorem observePositiveSigns_preserves (p : ℝ) (rate : I) (rank : State d → ℕ) :
    MeasurePreserving (observePositiveSigns (b := b) rank) (rootedSignedLaw b d p rate)
      (positiveObservedLaw b d p rate rank) :=
  ⟨measurable_observePositiveSigns rank,rfl⟩

private theorem positiveForward_finite_eventually
    (rank : State d → ℕ) (hr : Function.Injective rank) (digits : Fin d × ℕ → Fin b)
    (η : Site d → Bool × Matching d) (cut : PhysicalBond d → Bool)
    (boxes : ℕ → Finset (Site d))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (hAct : ∀ a, ∀ᶠ n in atTop, Active (fun y => (η y).2) (keptBonds (boxes n) (cutSet cut)) a ↔
      Active (fun y => (η y).2) (infiniteKept cut) a)
    (hW : ∀ a, Active (fun y => (η y).2) (infiniteKept cut) a →
      Nonempty (FullNamedPathWitness (fun y => (η y).2) cut a))
    (bits : State d → Bool) (a : State d) :
    ∀ᶠ n in atTop,
      let V := CutVolume.mk (boxes n) cut
      let ω := fun y => (η y).2
      decide ((V.exposureBoxOrientation ω (sharedPhysicalPathSigns V ω rank hr bits)).outward a) =
        positiveForward rank ((digits,η,cut),bits) a := by
  let ω := fun y => (η y).2
  let V (n : ℕ) := CutVolume.mk (boxes n) cut
  let s (n : ℕ) := sharedPhysicalPathSigns (V n) ω rank hr bits
  let z : RootedSignedSample b d := ((digits,η,cut),bits)
  have hSign := eventually_sharedPhysicalForward ω cut rank hr bits boxes boxes hex hAct hW a
  filter_upwards [hex a.1,hAct a,hSign] with n hn ha hs
  change decide (((V n).exposureBoxOrientation ω (s n)).outward a) =
    decide (Active ω (infiniteKept cut) a ∧ hasOutgoingPathWitness rank a z)
  congr 1
  apply propext
  have hA : ((V n).exposureBoxOrientation ω (s n)).active a ↔ Active ω (infiniteKept cut) a := by
    change (a.1 ∈ boxes n ∧ Active ω (keptBonds (boxes n) (cutSet cut)) a) ↔ _
    exact (and_iff_right hn).trans ha
  constructor
  · rintro ⟨h,hout⟩
    have hinf := hA.mp h
    let e := (V n).elementaryJump ω ((V n).activeHalfDart ω ⟨a,h⟩)
    have hs' := hs e (show finiteDartName (V n) e.val.val = .inl a from rfl)
    have hf : ((V n).orientationFromSigns ω (boxes n) (s n)).forward e = true := hout
    exact ⟨hinf,(hasOutgoingPathWitness_iff_sharedInfiniteForward rank hr a z boxes hex hinf).mpr
      (hs'.symm.trans hf)⟩
  · rintro ⟨hinf,hout⟩
    have h := hA.mpr hinf
    let e := (V n).elementaryJump ω ((V n).activeHalfDart ω ⟨a,h⟩)
    have hs' := hs e (show finiteDartName (V n) e.val.val = .inl a from rfl)
    exact ⟨h,hs'.trans
      ((hasOutgoingPathWitness_iff_sharedInfiniteForward rank hr a z boxes hex hinf).mp hout)⟩

/-- Conditional direction laws on the whole physical incidence field
are independent of the ranks used to address the common sign tape. -/
theorem positiveForward_rank_map_ae (rank other : State d → ℕ)
    (hr : Function.Injective rank) (ho : Function.Injective other)
    (digits : Fin d × ℕ → Fin b) (η : Site d → Bool × Matching d)
    (rate : I) (hpos : 0 < (rate : ℝ))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (fun i j => digits (i,j)) n) :
    ∀ᵐ cut ∂latticeCutLaw d rate,
      (commonSignLaw d).map (fun bits => positiveForward rank ((digits,η,cut),bits)) =
      (commonSignLaw d).map (fun bits => positiveForward other ((digits,η,cut),bits)) := by
  let μ := commonSignLaw d
  let _ : IsProbabilityMeasure μ := by unfold μ commonSignLaw; infer_instance
  let ω := fun y => (η y).2
  let boxes := digitRootBox B (fun i j => digits (i,j))
  filter_upwards [eventually_boxActivity_iff_ae ω rate hpos boxes hex,
    all_active_fullNamedPathWitness_ae ω rate hpos] with cut ha hw
  let F (r : State d → ℕ) (bits : State d → Bool) := positiveForward r ((digits,η,cut),bits)
  have hm (r : State d → ℕ) : Measurable (F r) :=
    (measurable_positiveForward (b := b) r).comp (measurable_const.prodMk measurable_id)
  change μ.map (F rank) = μ.map (F other)
  refine Measure.ext_of_generateFrom_of_iUnion (measurableCylinders (fun _ : State d => Bool))
    (fun _ => Set.univ) generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    (by ext; simp) ?_ ?_ ?_
  · intro _
    exact (mem_measurableCylinders _).mpr ⟨∅,Set.univ,MeasurableSet.univ,(cylinder_univ _).symm⟩
  · intro _
    rw [Measure.map_apply (hm rank) MeasurableSet.univ,Set.preimage_univ,measure_univ]
    norm_num
  · intro C hC
    obtain ⟨s,U,hU,rfl⟩ := (mem_measurableCylinders _).mp hC
    let read (bits : State d → Bool) (a : s) := bits a.val
    have hread : Measurable read := measurable_pi_iff.mpr fun a => measurable_pi_apply a.val
    let V (n : ℕ) := CutVolume.mk (boxes n) cut
    let O (n : ℕ) (t : (V n).PathSigns ω) (a : s) :=
      decide (((V n).exposureBoxOrientation ω t).outward a.val)
    let G (r : State d → ℕ) (hr' : Function.Injective r) (n : ℕ) (bits : State d → Bool) :=
      O n (sharedPhysicalPathSigns (V n) ω r hr' bits)
    have hG r hr' n : Measurable (G r hr' n) :=
      (measurable_of_countable (O n)).comp
        (measurable_to_countable' (measurableSet_sharedPhysicalPathSigns (V n) ω r hr'))
    have he n : μ.map (G rank hr n) = μ.map (G other ho n) := by
      have hsign (r : State d → ℕ) (hr' : Function.Injective r) :
          Measurable (sharedPhysicalPathSigns (V n) ω r hr') :=
        measurable_to_countable' (measurableSet_sharedPhysicalPathSigns (V n) ω r hr')
      change μ.map (O n ∘ sharedPhysicalPathSigns (V n) ω rank hr) =
        μ.map (O n ∘ sharedPhysicalPathSigns (V n) ω other ho)
      rw [← Measure.map_map (measurable_of_countable (O n)) (hsign rank hr),
        ← Measure.map_map (measurable_of_countable (O n)) (hsign other ho)]
      simp only [μ,sharedPhysicalPathSigns_map_uniform]
    let test := U.indicator (fun _ => (1 : ℝ≥0∞))
    have ht : Measurable test := measurable_const.indicator hU
    have hl (r : State d → ℕ) (hr' : Function.Injective r) :
        Tendsto (fun n => ∫⁻ bits, test (G r hr' n bits) ∂μ) atTop
          (𝓝 (∫⁻ bits, test (read (F r bits)) ∂μ)) := by
      apply tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      · exact fun n => ht.comp (hG r hr' n)
      · exact fun n => Eventually.of_forall fun _ => indicator_le_self' (fun _ _ => zero_le) _
      · simp [μ]
      · exact Eventually.of_forall fun bits => by
          apply tendsto_nhds_of_eventually_eq
          have h := eventually_all.mpr (fun a : s =>
            positiveForward_finite_eventually r hr' digits η cut boxes hex ha hw bits a.val)
          exact h.mono fun n hn => congrArg test (funext hn)
    have hl' : (∫⁻ bits, test (read (F rank bits)) ∂μ) = ∫⁻ bits, test (read (F other bits)) ∂μ := by
      refine tendsto_nhds_unique (hl rank hr) ((hl other ho).congr fun n => ?_)
      rw [← lintegral_map ht (hG other ho n),← lintegral_map ht (hG rank hr n),he]
    change (μ.map (F rank)) (read ⁻¹' U) = (μ.map (F other)) (read ⁻¹' U)
    rw [Measure.map_apply (hm rank) (hread hU),Measure.map_apply (hm other) (hread hU)]
    have hInt (r : State d → ℕ) : (∫⁻ bits, test (read (F r bits)) ∂μ) =
        μ (F r ⁻¹' (read ⁻¹' U)) := by
      have he : (fun bits => test (read (F r bits))) =
          (F r ⁻¹' (read ⁻¹' U)).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext bits
        by_cases hh : read (F r bits) ∈ U <;> simp [test,hh]
      rw [he,lintegral_indicator ((hm r) (hread hU))]
      simp
    rw [hInt rank,hInt other] at hl'
    exact hl'


private theorem namedTurn_shift_empty (ω : Environment d) (x : Site d) :
    Function.Semiconj (shiftDart x) (namedTurn (translate x ω) ∅) (namedTurn ω ∅) := by
  intro a
  cases a <;> simp [namedTurn,shiftDart,shiftState,translate]

private theorem namedStep_shift_empty (ω : Environment d) (cut : PhysicalBond d → Bool)
    (x : Site d) :
    Function.Semiconj (shiftDart x) (namedStep (translate x ω) (cut ∘ shiftBond x) ∅)
      (namedStep ω cut ∅) := by
  have hc : Function.Semiconj (shiftDart x) (namedCross (cut ∘ shiftBond x)) (namedCross cut) := by
    intro a
    cases a with
    | inr _ => rfl
    | inl a =>
      by_cases h : cut (physicalBond (shiftState x a)) = true <;>
        simp [namedCross,Function.comp_apply,shiftDart,← physicalBond_shiftState,h,reverseState_shiftState]
  exact (namedTurn_shift_empty ω x).comp_right hc

/-- Whole-cell translation of the original variables, including the
cut flags on unoriented physical bonds and the independent sign tape. -/
def shiftPositiveObserved (q : Site d) (z : RootedSignedSample b d) : RootedSignedSample b d :=
  ((translateGridDigits q z.1.1,translateMarkedCutSample (cellOffset B q) z.1.2),
    z.2 ∘ shiftState (cellOffset B q))

theorem shiftPositiveTape_preserves (p : ℝ) (rate : I) (q : Site d) :
    MeasurePreserving (shiftPositiveObserved (B := B) (b := b) q)
      (rootedSignedLaw b d p rate) (rootedSignedLaw b d p rate) := by
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  exact ((translateGridDigits_preserves q).prod
    (translateMarkedCutSample_preserves p rate (cellOffset B q))).prod
    (commonSignLaw_reindex_flip_preserves (shiftStateEquiv (cellOffset B q)) (fun _ => false))

theorem hasOutgoingPathWitness_shift (rank : State d → ℕ) (q : Site d)
    (z : RootedSignedSample b d) (a : State d) :
    hasOutgoingPathWitness (rank ∘ shiftState (cellOffset B q)) a (shiftPositiveObserved (B := B) q z) ↔
      hasOutgoingPathWitness rank (shiftState (cellOffset B q) a) z := by
  let x := cellOffset B q
  let ω := sampleMatching z.1
  let cut := sampleCut z.1
  let A := namedStep (translate x ω) (cut ∘ shiftBond x) ∅
  let D := namedStep ω cut ∅
  have h (n : ℕ) (s : State d) :
      shiftDart x ((A^[n]) (.inr s)) = (D^[n]) (.inr (shiftState x s)) :=
    (namedStep_shift_empty ω cut x).iterate_right n (.inr s)
  have hturn (n : ℕ) (s : State d) :
      namedTurn ω ∅ ((D^[n]) (.inr (shiftState x s))) = (D^[n]) (.inr (shiftState x s)) ↔
      namedTurn (translate x ω) ∅ ((A^[n]) (.inr s)) = (A^[n]) (.inr s) := by
    rw [← h,← namedTurn_shift_empty ω x,(shiftDart_injective x).eq_iff]
  change (∃ w : FullNamedPathWitness (translate x ω) (cut ∘ shiftBond x) a,
    sharedPathForward (rank ∘ shiftState x) (z.2 ∘ shiftState x) w.first w.last = true) ↔
    ∃ w : FullNamedPathWitness ω cut (shiftState x a), sharedPathForward rank z.2 w.first w.last = true
  constructor
  · rintro ⟨w,hw⟩
    let v : FullNamedPathWitness ω cut (shiftState x a) := {
      first := shiftState x w.first
      last := shiftState x w.last
      firstCut := by simpa only [Function.comp_apply,physicalBond_shiftState] using w.firstCut
      lastCut := by simpa only [Function.comp_apply,physicalBond_shiftState] using w.lastCut
      length := w.length
      index := w.index
      positive := w.positive
      onPath := w.onPath
      visit := (h w.index w.first).symm.trans (congrArg (shiftDart x) w.visit)
      finish := (h w.length w.first).symm.trans (congrArg (shiftDart x) w.finish)
      noEarlier := fun n hn hn' he => w.noEarlier n hn hn' ((hturn n w.first).mp he)
    }
    exact ⟨v,hw⟩
  · rintro ⟨w,hw⟩
    let E := shiftStateEquiv x
    let s := E.symm w.first
    let t := E.symm w.last
    have hs : shiftState x s = w.first := E.apply_symm_apply _
    have ht : shiftState x t = w.last := E.apply_symm_apply _
    let v : FullNamedPathWitness (translate x ω) (cut ∘ shiftBond x) a := {
      first := s
      last := t
      firstCut := by simp only [Function.comp_apply,← physicalBond_shiftState,hs,w.firstCut]
      lastCut := by simp only [Function.comp_apply,← physicalBond_shiftState,ht,w.lastCut]
      length := w.length
      index := w.index
      positive := w.positive
      onPath := w.onPath
      visit := (shiftDart_injective x) ((h w.index s).trans (by rw [hs]; exact w.visit))
      finish := (shiftDart_injective x) ((h w.length s).trans (by rw [hs]; change D^[w.length] (.inr w.first) = .inr (shiftState x t); rw [ht]; exact w.finish))
      noEarlier := fun n hn hn' he => w.noEarlier n hn hn' (by
        have H := (hturn n s).mpr he
        rwa [hs] at H)
    }
    refine ⟨v,?_⟩
    change sharedPathForward (rank ∘ shiftState x) (z.2 ∘ shiftState x) s t = true
    unfold sharedPathForward
    simpa only [Function.comp_apply,hs,ht,sharedPathForward] using hw

theorem active_shift_infiniteKept (ω : Environment d) (cut : PhysicalBond d → Bool)
    (x : Site d) (a : State d) :
    Active (translate x ω) (infiniteKept (cut ∘ shiftBond x)) a ↔
      Active ω (infiniteKept cut) (shiftState x a) := by
  simp only [Active,physicalBond_mem_infiniteKept,Function.comp_apply,← physicalBond_shiftState,
    ← stateAt_shiftState,reverseState_shiftState]

theorem observePositiveSigns_shift (rank : State d → ℕ) (q : Site d)
    (z : RootedSignedSample b d) :
    observePositiveSigns (rank ∘ shiftState (cellOffset B q)) (shiftPositiveObserved (B := B) q z) =
      shiftPositiveObserved (B := B) q (observePositiveSigns rank z) := by
  apply Prod.ext
  · rfl
  · funext a
    change positiveForward (rank ∘ shiftState (cellOffset B q)) (shiftPositiveObserved (B := B) q z) a =
      positiveForward rank z (shiftState (cellOffset B q) a)
    unfold positiveForward
    have hAct := active_shift_infiniteKept (sampleMatching z.1) (sampleCut z.1) (cellOffset B q) a
    exact Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]
      exact and_congr hAct (hasOutgoingPathWitness_shift (B := B) rank q z a))


theorem positiveObservedLaw_rank_eq (B : ℕ) [NeZero B] (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (hb : 1 < b) (rank other : State d → ℕ) (hr : Function.Injective rank)
    (ho : Function.Injective other) :
    positiveObservedLaw b d p rate rank = positiveObservedLaw b d p rate other := by
  let γ := gridDigitLaw b d
  let η := markedEnvironmentLaw d p
  let κ := latticeCutLaw d rate
  let ν := commonSignLaw d
  let μ := γ.prod (η.prod κ)
  let _ : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure η := by unfold η markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν commonSignLaw; infer_instance
  have hobs (r : State d → ℕ) : Measurable (observePositiveSigns (b := b) r) :=
    measurable_observePositiveSigns r
  let _ (r : State d → ℕ) : IsProbabilityMeasure (positiveObservedLaw b d p rate r) :=
    ⟨by
      change ((μ.prod ν).map (observePositiveSigns r)) Set.univ = 1
      rw [Measure.map_apply (hobs r) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  apply Measure.ext_prod
  intro U V hU hV
  let A (r : State d → ℕ) := observePositiveSigns r ⁻¹' (U ×ˢ V)
  have hA (r : State d → ℕ) : MeasurableSet (A r) := hobs r (hU.prod hV)
  have hF (r : State d → ℕ) (z : RootedGridSample b d) :
      Measurable (fun bits => positiveForward r (z,bits)) :=
    (measurable_positiveForward r).comp (measurable_const.prodMk measurable_id)
  change ((μ.prod ν).map (observePositiveSigns rank)) (U ×ˢ V) =
    ((μ.prod ν).map (observePositiveSigns other)) (U ×ˢ V)
  rw [Measure.map_apply (hobs rank) (hU.prod hV),Measure.map_apply (hobs other) (hU.prod hV)]
  change (μ.prod ν) (A rank) = (μ.prod ν) (A other)
  rw [Measure.prod_apply (hA rank), Measure.prod_apply (hA other)]
  apply lintegral_congr_ae
  let E := {z : RootedGridSample b d |
    ν (Prod.mk z ⁻¹' A rank) = ν (Prod.mk z ⁻¹' A other)}
  have hE : MeasurableSet E := measurableSet_eq_fun
    (measurable_measure_prodMk_left (hA rank)) (measurable_measure_prodMk_left (hA other))
  change ∀ᵐ z ∂γ.prod (η.prod κ), z ∈ E
  apply (Measure.ae_prod_iff_ae_ae hE).mpr
  filter_upwards [digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B)] with digits hd
  apply (Measure.ae_prod_iff_ae_ae (measurable_const.prodMk measurable_id hE)).mpr
  apply Eventually.of_forall
  intro marks
  filter_upwards [positiveForward_rank_map_ae (B := B) rank other hr ho digits marks rate hpos hd]
    with cut h
  let z : RootedGridSample b d := (digits,marks,cut)
  change ν (Prod.mk z ⁻¹' A rank) = ν (Prod.mk z ⁻¹' A other)
  by_cases hz : z ∈ U
  · have hs (r : State d → ℕ) : Prod.mk z ⁻¹' A r = (fun bits => positiveForward r (z,bits)) ⁻¹' V := by
      ext bits
      exact and_iff_right hz
    rw [hs rank,hs other,← Measure.map_apply (hF rank z) hV,← Measure.map_apply (hF other z) hV]
    exact congrArg (fun m => m V) h
  · have hs (r : State d → ℕ) : Prod.mk z ⁻¹' A r = ∅ := by
      ext bits
      exact iff_false_intro (fun hh => hz hh.1)
    rw [hs rank,hs other]

/-- The actual positive-cut signed observed law is stationary in the
same physical cell coordinates as the zero-cut observed law. -/
theorem shiftPositiveObserved_preserves (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (hb : 1 < b) (q : Site d) (rank : State d → ℕ) (hr : Function.Injective rank) :
    MeasurePreserving (shiftPositiveObserved (B := B) (b := b) q)
      (positiveObservedLaw b d p rate rank) (positiveObservedLaw b d p rate rank) := by
  let s := shiftPositiveObserved (B := B) (b := b) (d := d) q
  let r := rank ∘ shiftState (cellOffset B q)
  have hS := shiftPositiveTape_preserves (B := B) (b := b) p rate q
  have he : s ∘ observePositiveSigns rank = observePositiveSigns r ∘ s :=
    funext fun z => (observePositiveSigns_shift (B := B) rank q z).symm
  refine ⟨hS.measurable,?_⟩
  unfold positiveObservedLaw
  rw [Measure.map_map hS.measurable (measurable_observePositiveSigns rank),he,
    ← Measure.map_map (measurable_observePositiveSigns r) hS.measurable,hS.map_eq]
  exact positiveObservedLaw_rank_eq B p rate hpos hb r rank
    (hr.comp (shiftState_injective _)) hr

end LorentzMirror.Homogenization
