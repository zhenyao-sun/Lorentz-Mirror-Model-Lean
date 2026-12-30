import LorentzMirror.Homogenization.ZeroWalkMassTransport
import Mathlib.MeasureTheory.Function.L2Space

open Filter MeasureTheory
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Homogenization

variable {d B b : ℕ} [NeZero B] [NeZero b]

/-- Read the negative departure gradient at the other end of a named
incoming port. The value is zero when the named port has no arrival. -/
noncomputable def sourceIncomingGradient (L M K h : ℝ)
    (w : RootedZeroSignedSample b d → State d → ℝ) (a : State d)
    (z : RootedZeroSignedSample b d) : ℝ :=
  if zeroIncoming (B := B) L M K h a z then
    match observedZeroEndpoint (B := B) L M K h a z with
    | some (.inl t) => -w z t
    | _ => 0
  else 0

local instance sourceIncomingEndpointSpace : MeasurableSpace (Option (PhysicalDart d)) := ⊤
local instance sourceIncomingEndpointSingleton : MeasurableSingletonClass (Option (PhysicalDart d)) := ⟨fun _ => trivial⟩

theorem measurable_sourceIncomingGradient (L M K h : ℝ)
    (w : RootedZeroSignedSample b d → State d → ℝ) (hw : ∀ a, Measurable (fun z => w z a))
    (a : State d) : Measurable (sourceIncomingGradient (B := B) L M K h w a) := by
  let f (v : RootedZeroSignedSample b d × Option (PhysicalDart d)) :=
    match v.2 with | some (.inl t) => -w v.1 t | _ => (0:ℝ)
  have hf : Measurable f := by
    apply measurable_from_prod_countable_left
    rintro (_ | t | t)
    · exact measurable_const
    · exact (hw t).neg
    · exact measurable_const
  have hI : MeasurableSet {z : RootedZeroSignedSample b d | zeroIncoming (B := B) L M K h a z} :=
    (measurableSet_zeroStarMem (B := B) L M K h a).inter
      (measurableSet_eq_fun ((measurable_pi_apply a).comp measurable_snd) measurable_const)
  exact (hf.comp (measurable_id.prodMk (measurable_observedZeroEndpoint L M K h a))).ite hI measurable_const

/-- The actual labelled mass transport transfers square integrability
from departure ports to the corresponding arrival ports. -/
theorem sourceIncomingGradient_home_memLp (L M K h p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (w : RootedZeroSignedSample b d → State d → ℝ)
    (hw : ∀ a, Measurable (fun z => w z a))
    (hw₂ : ∀ a, MemLp (fun z => w z a) 2 (zeroObservedLaw b d p rank))
    (hcov : ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ q a,
      w z (shiftState (cellOffset B q) a) = w (shiftZeroObserved (B := B) q z) a)
    (t : WalkCellPort d B) :
    MemLp (sourceIncomingGradient (B := B) L M K h w (walkCellState 0 t)) 2
      (zeroObservedLaw b d p rank) := by
  let μ := zeroObservedLaw b d p rank
  let I := sourceIncomingGradient (B := B) L M K h w
  let test (q : ZeroWalkLabelledEdge b d B) :=
    ENNReal.ofReal ((w q.1.1 (walkCellState 0 (q.1.2,q.2.2.1)))^2)
  have ht : Measurable test := by
    let read (v : RootedZeroSignedSample b d × WalkCellPort d B) := w v.1 (walkCellState 0 v.2)
    have hm : Measurable read := measurable_from_prod_countable_left (fun a => hw (walkCellState 0 a))
    have he : Measurable (fun q : ZeroWalkLabelledEdge b d B => (q.1.1,(q.1.2,q.2.2.1))) := by fun_prop
    exact ((hm.comp he).pow_const 2).ennreal_ofReal
  have hpair := zeroWalk_labelled_forward_backward_pair (B := B) L M K h p rank hr hb hmiss test ht
  have hForward : (∫⁻ z, zeroWalkLabelledForwardTest L M K h test z ∂μ) < ⊤ := by
    have hle : (∫⁻ z, zeroWalkLabelledForwardTest L M K h test z ∂μ) ≤
        ∫⁻ z, ∑ a : WalkCellPort d B, ENNReal.ofReal ((w z (walkCellState 0 a))^2) ∂μ := by
      apply lintegral_mono
      intro z
      apply Finset.sum_le_sum
      intro a _
      by_cases ho : zeroOutgoing (B := B) L M K h (walkCellState 0 a) z
      · cases he : observedZeroEndpoint (B := B) L M K h (walkCellState 0 a) z with
        | none => simp [ho,he]
        | some e => cases e <;> simp [ho,he,test]
      · simp [ho]
    refine hle.trans_lt ?_
    rw [lintegral_finsetSum' _ (fun a _ => ((hw (walkCellState 0 a)).pow_const 2).ennreal_ofReal.aemeasurable)]
    exact ENNReal.sum_lt_top.mpr fun a _ =>
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun z => sq_nonneg (w z (walkCellState 0 a))))).mp
        ((hw₂ (walkCellState 0 a)).integrable_sq.hasFiniteIntegral)
  have hle : (∫⁻ z, ENNReal.ofReal ((I (walkCellState 0 t) z)^2) ∂μ) ≤
      ∫⁻ z, zeroWalkLabelledBackwardTest L M K h test z ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [hcov] with z hz
    unfold zeroWalkLabelledBackwardTest
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ t))
    by_cases hi : zeroIncoming (B := B) L M K h (walkCellState 0 t) z
    · cases he : observedZeroEndpoint (B := B) L M K h (walkCellState 0 t) z with
      | none => simp [I,sourceIncomingGradient,hi,he]
      | some e =>
        cases e with
        | inr e => simp [I,sourceIncomingGradient,hi,he]
        | inl a =>
          have hshift : w z a = w (shiftZeroObserved (B := B) (walkCellIndex B a.1) z)
              (walkCellState 0 (walkStateCellPort B a)) := by
            rw [← hz,walkCellState_shift,add_zero,walkCellState_reconstruct]
          simp only [I,sourceIncomingGradient,hi,ite_true,he,test,neg_sq]
          rw [hshift]
          rfl
    · simp [I,sourceIncomingGradient,hi]
  apply (memLp_two_iff_integrable_sq (measurable_sourceIncomingGradient (B := B) L M K h w hw _).aestronglyMeasurable).mpr
  refine ⟨(measurable_sourceIncomingGradient (B := B) L M K h w hw _).pow_const 2 |>.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun z => sq_nonneg (I (walkCellState 0 t) z)))).mpr ?_⟩
  exact hle.trans_lt (hpair ▸ hForward)

/-- The arrival readout commutes with recentering because the named
reverse join transports both ports, including parallel-route labels. -/
theorem ae_sourceIncomingGradient_covariant (L M K h p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (w : RootedZeroSignedSample b d → State d → ℝ)
    (hcov : ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ q a,
      w z (shiftState (cellOffset B q) a) = w (shiftZeroObserved (B := B) q z) a) :
    ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ q a,
      sourceIncomingGradient (B := B) L M K h w (shiftState (cellOffset B q) a) z =
        sourceIncomingGradient (B := B) L M K h w a (shiftZeroObserved (B := B) q z) := by
  let σ := shiftZeroObserved (B := B) (b := b) (d := d)
  have hrev := ae_zeroOrientedJoin_reverse (B := B) L M K h p rank hr hb hmiss
  have hrevShift : ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ (q : Site d) s t,
      zeroOrientedJoin (B := B) L M K h s t (σ q z) ↔
        zeroIncoming (B := B) L M K h t (σ q z) ∧
          observedZeroEndpoint (B := B) L M K h t (σ q z) = some (.inl s) := by
    exact ae_all_iff.mpr (fun q =>
      (shiftZeroObserved_preserves (B := B) p q rank hr).quasiMeasurePreserving.ae hrev)
  filter_upwards [hcov,hrev,hrevShift,ae_zeroOrientedJoin_cellTranslate (B := B) L M K h p rank hr hb]
    with z hz hR hRS hT
  intro q a
  let x := cellOffset B q
  have hI (s : State d) :
      (zeroIncoming (B := B) L M K h a (σ q z) ∧
        observedZeroEndpoint (B := B) L M K h a (σ q z) = some (.inl s)) ↔
      (zeroIncoming (B := B) L M K h (shiftState x a) z ∧
        observedZeroEndpoint (B := B) L M K h (shiftState x a) z = some (.inl (shiftState x s))) :=
    (hRS q s a).symm.trans ((hT q s a).trans (hR _ _))
  by_cases hside : ∃ s, zeroIncoming (B := B) L M K h a (σ q z) ∧
      observedZeroEndpoint (B := B) L M K h a (σ q z) = some (.inl s)
  · obtain ⟨s,hs,he⟩ := hside
    obtain ⟨hs',he'⟩ := (hI s).mp ⟨hs,he⟩
    change sourceIncomingGradient (B := B) L M K h w (shiftState x a) z =
      sourceIncomingGradient (B := B) L M K h w a (σ q z)
    simp only [sourceIncomingGradient,hs,hs',he,he',ite_true,hz q s,x]
    rfl
  · have hleft : ¬ ∃ s, zeroIncoming (B := B) L M K h (shiftState x a) z ∧
        observedZeroEndpoint (B := B) L M K h (shiftState x a) z = some (.inl s) := by
      rintro ⟨s,hs,he⟩
      have he' : shiftState x (shiftState (-x) s) = s := by
        simp [shiftState,add_assoc]
      apply hside
      exact ⟨shiftState (-x) s,(hI _).mpr ⟨hs,by rw [he']; exact he⟩⟩
    have hz₀ (y : RootedZeroSignedSample b d) (t : State d)
        (hn : ¬ ∃ s, zeroIncoming (B := B) L M K h t y ∧
          observedZeroEndpoint (B := B) L M K h t y = some (.inl s)) :
        sourceIncomingGradient (B := B) L M K h w t y = 0 := by
      by_cases hi : zeroIncoming (B := B) L M K h t y
      · rcases he : observedZeroEndpoint (B := B) L M K h t y with _ | (s|s)
        · simp [sourceIncomingGradient,hi,he]
        · exact False.elim (hn ⟨s,hi,he⟩)
        · simp [sourceIncomingGradient,hi,he]
      · simp [sourceIncomingGradient,hi]
    exact (hz₀ z _ hleft).trans (hz₀ (σ q z) _ hside).symm

/-- Translating the actual home-cell bound gives an `L²` arrival readout
at each named port of the original infinite graph. -/
theorem sourceIncomingGradient_memLp (L M K h p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (w : RootedZeroSignedSample b d → State d → ℝ)
    (hw : ∀ a, Measurable (fun z => w z a))
    (hw₂ : ∀ a, MemLp (fun z => w z a) 2 (zeroObservedLaw b d p rank))
    (hcov : ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ q a,
      w z (shiftState (cellOffset B q) a) = w (shiftZeroObserved (B := B) q z) a)
    (a : State d) : MemLp (sourceIncomingGradient (B := B) L M K h w a) 2
      (zeroObservedLaw b d p rank) := by
  let q := walkCellIndex B a.1
  let t := walkStateCellPort B a
  have ht := sourceIncomingGradient_home_memLp (B := B) L M K h p rank hr hb hmiss w hw hw₂ hcov t
  apply (ht.comp_measurePreserving (shiftZeroObserved_preserves (B := B) p q rank hr)).ae_eq
  filter_upwards [ae_sourceIncomingGradient_covariant (B := B) L M K h p rank hr hb hmiss w hcov] with z hz
  simpa only [Function.comp_apply,walkCellState_shift,add_zero,q,t,walkCellState_reconstruct] using
    (hz q (walkCellState 0 t)).symm

/-- Our weak field is given on departures. Reversal realizes the same
potential difference on every active port, with no regularity required
of inactive circuits. -/
theorem exists_sourceActiveGradient (L M K h p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (F : RootedZeroSignedSample b d → Site d → ℝ)
    (w : RootedZeroSignedSample b d → State d → ℝ)
    (hw : ∀ a, Measurable (fun z => w z a))
    (hw₂ : ∀ a, MemLp (fun z => w z a) 2 (zeroObservedLaw b d p rank))
    (hcov : ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ q a,
      w z (shiftState (cellOffset B q) a) = w (shiftZeroObserved (B := B) q z) a)
    (hF : ∀ᵐ z ∂zeroObservedLaw b d p rank,
      (∀ a, ¬ zeroOutgoing (B := B) L M K h a z → w z a = 0) ∧
      (∀ a t, zeroOrientedJoin (B := B) L M K h a t z → w z a = F z t.1-F z a.1)) :
    ∃ G : RootedZeroSignedSample b d → State d → ℝ,
      (∀ a, MemLp (fun z => G z a) 2 (zeroObservedLaw b d p rank)) ∧
      ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ a t,
        a.2 ∈ zeroCurrentPorts (fun y => (z.1.2 y).2) (zeroSampleCore (B := B) L M K h z.1) a.1 →
        observedZeroEndpoint (B := B) L M K h a z = some (.inl t) → G z a = F z t.1-F z a.1 := by
  let G z a := w z a + sourceIncomingGradient (B := B) L M K h w a z
  refine ⟨G,fun a => (hw₂ a).add (sourceIncomingGradient_memLp L M K h p rank hr hb hmiss w hw hw₂ hcov a),?_⟩
  filter_upwards [hF,ae_zeroOrientedJoin_reverse (B := B) L M K h p rank hr hb hmiss] with z hz hrev
  intro a t ha ht
  cases hs : z.2 a with
  | false =>
    have hi : zeroIncoming (B := B) L M K h a z := ⟨ha,hs⟩
    have ho : ¬ zeroOutgoing (B := B) L M K h a z := by simp [zeroOutgoing,hs]
    have hval := hz.2 t a ((hrev t a).mpr ⟨hi,ht⟩)
    simp only [G,sourceIncomingGradient,hi,ite_true,ht,hz.1 a ho,hval,zero_add]
    ring
  | true =>
    have ho : zeroOutgoing (B := B) L M K h a z := ⟨ha,hs⟩
    have hi : ¬ zeroIncoming (B := B) L M K h a z := by simp [zeroIncoming,hs]
    simp only [G,sourceIncomingGradient,hi,ite_false,add_zero,hz.2 a t ⟨ho,ht⟩]

end LorentzMirror.Homogenization
