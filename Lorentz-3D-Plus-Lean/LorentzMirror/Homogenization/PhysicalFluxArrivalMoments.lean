import LorentzMirror.Homogenization.SourceFluxMoments
import LorentzMirror.Homogenization.FairSignTransport

open MeasureTheory Filter Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention LorentzMirror.Retention.ClippedProbeScale

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- Reverse every physical orientation under the original signed law,
keeping all the marks, pairings, cut bonds and grid digits. -/
def reverseFluxSigns (z : RootedSignedSample b d) : RootedSignedSample b d :=
  (z.1,fun a => !z.2 a)

theorem reverseFluxSigns_preserves (p : ℝ) (rate : I) :
    MeasurePreserving (reverseFluxSigns (b := b) (d := d))
      (rootedSignedLaw b d p rate) (rootedSignedLaw b d p rate) := by
  let μ := (gridDigitLaw b d).prod (markedCutSampleLaw d p rate)
  letI : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  letI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have hflip : MeasurePreserving (fun bits : State d → Bool => fun q => !bits q)
      (commonSignLaw d) (commonSignLaw d) :=
    commonSignLaw_reindex_flip_preserves (Equiv.refl _) (fun _ => true)
  exact (MeasurePreserving.id μ).prod hflip

theorem coreFluxArrow_iff (L M K h : ℝ) (rank : State d → ℕ)
    (z : RootedSignedSample b d) (a : State d) :
    rootedInfiniteArrowName (B := B) L M K h rank z (.inl a) ↔
      rootedFluxDart (B := B) L M K h z (.inl a) ∧ hasOutgoingPathWitness rank a z := by
  change a.2 ∈ (infinitePhysicalPortWalkChart (sampleMatching z.1) (sampleCut z.1)
      (rootedInfiniteCore (B := B) L M K h z) (fun q => decide (hasOutgoingPathWitness rank q z))).outgoing a.1 ↔ _
  rw [mem_infinitePhysicalOutgoingPorts_iff,decide_eq_true_eq]
  exact and_assoc.symm

private theorem measurableSet_rootedFluxDart (L M K h : ℝ) (a : PhysicalDart d) :
    MeasurableSet {z : RootedSignedSample b d | rootedFluxDart (B := B) L M K h z a} := by
  cases a with
  | inl q =>
    have he : MeasurableSet {z : RootedGridSample b d |
      q.1 ∈ infiniteMarkedGridCore (B := B) L M K h (sampleMark z)
        (sampleMatching z) (sampleDigits z) (sampleCut z) ∧
      Active (sampleMatching z) (infiniteKept (sampleCut z)) q} :=
      (measurableSet_infiniteMarkedGridCore (B := B) L M K h q.1).inter
        (measurableSet_sampleInfiniteActive q)
    exact measurable_fst he
  | inr q =>
    exact ((measurable_pi_apply (physicalBond q)).comp
      (measurable_sampleCut.comp measurable_fst)) (measurableSet_singleton true)

theorem measurableSet_rootedFluxArrowName (L M K h : ℝ) (rank : State d → ℕ)
    (a : PhysicalDart d) :
    MeasurableSet {z : RootedSignedSample b d | rootedInfiniteArrowName (B := B) L M K h rank z a} := by
  cases a with
  | inl q =>
    simp_rw [coreFluxArrow_iff]
    exact (measurableSet_rootedFluxDart (B := B) (b := b) L M K h (.inl q)).inter
      (measurableSet_hasOutgoingPathWitness rank q)
  | inr q =>
    exact (measurableSet_rootedFluxDart (B := B) (b := b) L M K h (.inr q)).inter
      (measurableSet_hasOutgoingPathWitness rank q).compl

local instance fluxArrivalDartSpace : MeasurableSpace (PhysicalDart d) := ⊤
local instance fluxArrivalDartSingleton : MeasurableSingletonClass (PhysicalDart d) := ⟨fun _ => trivial⟩
local instance fluxArrivalReturnSpace : MeasurableSpace (Option (ℕ × PhysicalDart d)) := ⊤

theorem measurable_rootedInfiniteFluxSlotMoment (L M K h : ℝ) (rank : State d → ℕ)
    (a : PhysicalDart d) (i : Fin d) (r : ℕ) :
    Measurable (rootedInfiniteFluxSlotMoment (B := B) (b := b) L M K h rank a i r) := by
  let F (r' : Option (ℕ × PhysicalDart d)) :=
    |rootedDartPosition ((r'.map Prod.snd).getD a) i - rootedDartPosition a i|^r
  have hm : Measurable (fun z : RootedSignedSample b d =>
      F (rootedInfiniteNamedReturn (B := B) L M K h a z.1)) :=
    (measurable_of_countable F).comp
      ((measurable_rootedInfiniteNamedReturn (B := B) (b := b) L M K h a).comp measurable_fst)
  exact hm.ite (measurableSet_rootedFluxArrowName (B := B) (b := b) L M K h rank a) measurable_const

private theorem sharedPathForward_flip_bits (rank : State d → ℕ)
    (bits : State d → Bool) (a t : State d) :
    sharedPathForward rank (fun x => !bits x) a t = !sharedPathForward rank bits a t := by
  unfold sharedPathForward
  split <;> rfl

private theorem rootedFluxDart_of_outgoing (L M K h : ℝ) (rank : State d → ℕ)
    (z : RootedSignedSample b d) (a : PhysicalDart d)
    (ha : rootedInfiniteArrowName (B := B) L M K h rank z a) :
    rootedFluxDart (B := B) L M K h z a := by
  cases a with
  | inl q => exact ((coreFluxArrow_iff L M K h rank z q).mp ha).1
  | inr q => exact ha.1

private theorem rootedFluxArrowName_flip_ae (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate, ∀ a : PhysicalDart d,
      rootedFluxDart (B := B) L M K h z a →
      (rootedInfiniteArrowName (B := B) L M K h rank (reverseFluxSigns z) a ↔
        ¬ rootedInfiniteArrowName (B := B) L M K h rank z a) := by
  let D := gridDigitLaw b d
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have hprod : MeasurePreserving (Prod.fst : RootedSignedSample b d → RootedGridSample b d)
      (rootedSignedLaw b d p rate) (D.prod (markedCutSampleLaw d p rate)) :=
    measurePreserving_fst
  have hd : MeasurePreserving (fun z : RootedSignedSample b d => z.1.1)
      (rootedSignedLaw b d p rate) D := measurePreserving_fst.comp hprod
  filter_upwards [hd.quasiMeasurePreserving.ae (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B)),
    ae_rootedSigned_fullNamedWitness p rate hpos] with z hbox hw
  let boxes := digitRootBox B (sampleDigits z.1)
  have hflip (a : State d) (ha : Active (sampleMatching z.1) (infiniteKept (sampleCut z.1)) a) :
      hasOutgoingPathWitness rank a (reverseFluxSigns z) ↔ ¬ hasOutgoingPathWitness rank a z := by
    rw [hasOutgoingPathWitness_iff_sharedInfiniteForward rank hr a (reverseFluxSigns z) boxes hbox ha,
      hasOutgoingPathWitness_iff_sharedInfiniteForward rank hr a z boxes hbox ha]
    change sharedInfiniteForward (sampleMatching z.1) (sampleCut z.1) rank (fun q => !z.2 q) a = true ↔
      ¬ sharedInfiniteForward (sampleMatching z.1) (sampleCut z.1) rank z.2 a = true
    unfold sharedInfiniteForward
    rw [dite_eq_left (hw a ha),dite_eq_left (hw a ha),sharedPathForward_flip_bits]
    cases sharedPathForward rank z.2 (Classical.choice (hw a ha)).first
      (Classical.choice (hw a ha)).last <;> decide
  intro a ha
  cases a with
  | inl q =>
    rw [coreFluxArrow_iff,coreFluxArrow_iff,hflip q ha.2]
    have hav : rootedFluxDart (B := B) L M K h (reverseFluxSigns z) (.inl q) := ha
    tauto
  | inr q =>
    have hc : sampleCut z.1 (physicalBond q) = true := ha
    have ha' : Active (sampleMatching z.1) (infiniteKept (sampleCut z.1)) q :=
      Or.inl ⟨0,by simp [hc]⟩
    change (sampleCut z.1 (physicalBond q) = true ∧ ¬ hasOutgoingPathWitness rank q (reverseFluxSigns z)) ↔
      ¬ (sampleCut z.1 (physicalBond q) = true ∧ ¬ hasOutgoingPathWitness rank q z)
    rw [hflip q ha']
    tauto

/-- The absolute coordinate moment of the unique physical arrow
arriving at this named receiving dart, with vacancies charged zero. -/
noncomputable def rootedArrivalFluxSlotMoment (L M K h : ℝ) (rank : State d → ℕ)
    (a : PhysicalDart d) (i : Fin d) (r : ℕ) (z : RootedSignedSample b d) : ℝ :=
  if rootedFluxDart (B := B) L M K h z a ∧ ¬ rootedInfiniteArrowName (B := B) L M K h rank z a then
    |rootedDartPosition a i - rootedDartPosition (rootedInfiniteArrowEnd (B := B) L M K h z a) i|^r
  else 0

theorem measurable_rootedArrivalFluxSlotMoment (L M K h : ℝ) (rank : State d → ℕ)
    (a : PhysicalDart d) (i : Fin d) (r : ℕ) :
    Measurable (rootedArrivalFluxSlotMoment (B := B) (b := b) L M K h rank a i r) := by
  let F (r' : Option (ℕ × PhysicalDart d)) :=
    |rootedDartPosition a i - rootedDartPosition ((r'.map Prod.snd).getD a) i|^r
  have hm : Measurable (fun z : RootedSignedSample b d =>
      F (rootedInfiniteNamedReturn (B := B) L M K h a z.1)) :=
    (measurable_of_countable F).comp
      ((measurable_rootedInfiniteNamedReturn (B := B) (b := b) L M K h a).comp measurable_fst)
  exact hm.ite ((measurableSet_rootedFluxDart (B := B) L M K h a).inter
    (measurableSet_rootedFluxArrowName (B := B) L M K h rank a).compl) measurable_const

/-- Arrival and departure slots have the same moment under the
original signed law. The reversal uses the same physical endpoints. -/
theorem rootedArrivalFluxSlotMoment_lintegral_eq_departure
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) (a : PhysicalDart d) (i : Fin d) (r : ℕ) :
    (∫⁻ z, ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := B) L M K h rank a i r z)
      ∂rootedSignedLaw b d p rate) =
    ∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i r z)
      ∂rootedSignedLaw b d p rate := by
  let F (z : RootedSignedSample b d) :=
    ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i r z)
  have hF : Measurable F := (measurable_rootedInfiniteFluxSlotMoment L M K h rank a i r).ennreal_ofReal
  refine Eq.trans ?_ ((reverseFluxSigns_preserves p rate).lintegral_comp hF)
  apply lintegral_congr_ae
  filter_upwards [rootedFluxArrowName_flip_ae (B := B) L M K h rank hr hb p rate hpos] with z hz
  have hend : rootedInfiniteArrowEnd (B := B) L M K h (reverseFluxSigns z) a =
      rootedInfiniteArrowEnd (B := B) L M K h z a := rfl
  have hgate : rootedInfiniteArrowName (B := B) L M K h rank (reverseFluxSigns z) a ↔
      rootedFluxDart (B := B) L M K h z a ∧ ¬ rootedInfiniteArrowName (B := B) L M K h rank z a :=
    ⟨fun he =>
      let hv := rootedFluxDart_of_outgoing L M K h rank (reverseFluxSigns z) a he
      ⟨hv,(hz a hv).mp he⟩,fun he => (hz a he.1).mpr he.2⟩
  simp only [F,rootedArrivalFluxSlotMoment,rootedInfiniteFluxSlotMoment,hend,hgate]
  split
  · rename_i h
    rw [abs_sub_comm]
  · rfl


/-- At the head of a genuine oriented jump the receiving-slot
observable is exactly the power of its physical displacement. -/
theorem rootedArrivalFluxSlotMoment_at_head {L M K h : ℝ}
    {rank : State d → ℕ} {z : RootedSignedSample b d}
    (P : RootedFluxPairing (B := B) L M K h rank z)
    (e : RootedFluxArrow (B := B) L M K h rank z) (i : Fin d) (r : ℕ) :
    rootedArrivalFluxSlotMoment (B := B) L M K h rank (P.inDart e) i r z = |P.displacement i e|^r := by
  have hv : rootedFluxDart (B := B) L M K h z (P.inDart e) := (P.pair e.val).property
  have hn : ¬ rootedInfiniteArrowName (B := B) L M K h rank z (P.inDart e) :=
    fun he => (P.flip e.val).mp he e.property
  have he : rootedInfiniteArrowEnd (B := B) L M K h z (P.inDart e) = e.val.val := by
    unfold rootedInfiniteArrowEnd
    have ht := P.ret (P.pair e.val)
    rw [P.inv e.val] at ht
    change rootedInfiniteNamedReturn (B := B) L M K h (P.inDart e) z.1 = _ at ht
    rw [ht]
    rfl
  rw [rootedArrivalFluxSlotMoment,if_pos ⟨hv,hn⟩,he]
  unfold RootedFluxPairing.displacement
  change _ = |RootedFluxPairing.vertexPosition (namedCurrentVertex (P.inDart e)) i -
    RootedFluxPairing.vertexPosition (namedCurrentVertex e.val.val) i|^r
  simp only [RootedFluxPairing.vertexPosition_namedCurrentVertex]

/-- One common source-scale fourth-moment bound covers every
physical departure and arrival slot in the actual signed law. -/
theorem sourceFluxDepartureArrivalFourthMoment_eventually
    (n b : ℕ) (hb : 16*(3^(n+3)+2) ≤ b) (s : ℝ)
    (hw : ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (anchor : Site (n+3)) (top : ℕ), ∀ [NeZero (box p)],
      FullBoxWitnessBound anchor (box p) b top p (lineMarkQuota p)
        (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p) (s*p*(box p:ℝ)) (ENNReal.ofReal (p^2))) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] [NeZero b],
      ∃ A : ℝ≥0∞, A < ∞ ∧ ∀ (rate : I), 0 < (rate : ℝ) →
        ∀ (rank : State (n+3) → ℕ), Function.Injective rank →
          ∀ (a : PhysicalDart (n+3)) (i : Fin (n+3)),
            (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := box p)
              (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p) (expansionSliceQuota p)
              (s*p*(box p:ℝ)) rank a i 4 z) ∂rootedSignedLaw b (n+3) p rate) ≤ A ∧
            (∫⁻ z, ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := box p)
              (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p) (expansionSliceQuota p)
              (s*p*(box p:ℝ)) rank a i 4 z) ∂rootedSignedLaw b (n+3) p rate) ≤ A := by
  have hb₀ : 1 < b := by
    have := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))
    omega
  filter_upwards [sourceFluxFourthMoment_eventually n b hb s hw] with p hp
  intro hB hb'
  obtain ⟨A,hA,h⟩ := hp
  refine ⟨A,hA,fun rate hrate rank hr a i => ⟨h rate hrate rank hr a i,?_⟩⟩
  rw [rootedArrivalFluxSlotMoment_lintegral_eq_departure (B := box p) (b := b)
    (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p) (expansionSliceQuota p)
    (s*p*(box p:ℝ)) rank hr hb₀ p rate hrate a i 4]
  exact h rate hrate rank hr a i

end LorentzMirror.Homogenization
