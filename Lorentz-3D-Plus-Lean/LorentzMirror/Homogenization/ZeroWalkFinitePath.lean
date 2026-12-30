import LorentzMirror.Homogenization.ZeroWalkPortKernel
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

open Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b d B : ℕ} [NeZero b] [NeZero B]

local instance walkFinitePathEndpointMeasurable : MeasurableSpace (Option (PhysicalDart d)) := ⊤
local instance walkFinitePathEndpointSingleton : MeasurableSingletonClass (Option (PhysicalDart d)) := ⟨fun _ => trivial⟩

/-- A named route reads the other port directly from the original uncut
graph. Missing or non-site returns produce no move. -/
noncomputable def zeroWalkChosenEndpoint (L M K slope : ℝ)
    (v : ZeroWalkView b d B) (choice : Option (Port d)) : Option (PhysicalDart d) :=
  match choice with
  | none => none
  | some port => observedZeroEndpoint (B := B) L M K slope (walkCellState 0 (v.2,port)) v.1

theorem measurable_zeroWalkChosenEndpoint (L M K slope : ℝ) :
    Measurable (Function.uncurry (zeroWalkChosenEndpoint (B := B) (b := b) (d := d) L M K slope)) := by
  apply measurable_from_prod_countable_left
  intro choice
  cases choice with
  | none => exact measurable_const
  | some port =>
    apply measurable_from_prod_countable_left
    intro t
    exact measurable_observedZeroEndpoint (B := B) L M K slope (walkCellState 0 (t,port))

noncomputable def zeroWalkMove (L M K slope : ℝ)
    (v : ZeroWalkView b d B) (choice : Option (Port d)) : ZeroWalkView b d B :=
  match zeroWalkChosenEndpoint L M K slope v choice with
  | some (.inl a) => (shiftZeroObserved (B := B) (walkCellIndex B a.1) v.1, walkWithinCell B a.1)
  | _ => v

theorem measurable_zeroWalkMove (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) :
    Measurable (Function.uncurry (zeroWalkMove (B := B) (b := b) (d := d) L M K slope)) := by
  let recenter : ZeroWalkView b d B × Option (PhysicalDart d) → ZeroWalkView b d B :=
    fun e => match e.2 with
      | some (.inl a) => (shiftZeroObserved (B := B) (walkCellIndex B a.1) e.1.1,walkWithinCell B a.1)
      | _ => e.1
  have h : Measurable recenter := by
    apply measurable_from_prod_countable_left
    intro e
    rcases e with _ | (a | a)
    · exact measurable_id
    · exact ((shiftZeroObserved_preserves (B := B) p (walkCellIndex B a.1) rank hr).measurable.comp
        measurable_fst).prodMk measurable_const
    · exact measurable_id
  exact h.comp (measurable_fst.prodMk (measurable_zeroWalkChosenEndpoint L M K slope))

/-- A walk history records the initial view and the actual sampled
port at every step. From these data the successive physical
endpoints and recentered views are determined. -/
def ZeroWalkHistory (b d B : ℕ) : ℕ → Type
  | 0 => ZeroWalkView b d B
  | n+1 => ZeroWalkHistory b d B n × Option (Port d)

instance (n : ℕ) : MeasurableSpace (ZeroWalkHistory b d B n) := by
  induction n with
  | zero => exact inferInstanceAs (MeasurableSpace (ZeroWalkView b d B))
  | succ n ih =>
    letI : MeasurableSpace (ZeroWalkHistory b d B n) := ih
    exact inferInstanceAs (MeasurableSpace (ZeroWalkHistory b d B n × Option (Port d)))

noncomputable def zeroWalkHistoryView (L M K slope : ℝ) :
    (n : ℕ) → ZeroWalkHistory b d B n → ZeroWalkView b d B
  | 0, v => v
  | n+1, h => zeroWalkMove L M K slope (zeroWalkHistoryView L M K slope n h.1) h.2

theorem measurable_zeroWalkHistoryView (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (n : ℕ) :
    Measurable (zeroWalkHistoryView (B := B) (b := b) (d := d) L M K slope n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih =>
    exact (measurable_zeroWalkMove L M K slope p rank hr).comp ((ih.comp measurable_fst).prodMk measurable_snd)

noncomputable def zeroWalkHistoryKernel (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (forward : Bool) (n : ℕ) :
    Kernel (ZeroWalkHistory b d B n) (Option (Port d)) :=
  (zeroWalkPortKernel L M K slope forward).comap (zeroWalkHistoryView L M K slope n)
    (measurable_zeroWalkHistoryView L M K slope p rank hr n)

instance zeroWalkHistoryKernel_isMarkov (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (forward : Bool) (n : ℕ) :
    IsMarkovKernel (zeroWalkHistoryKernel (B := B) (b := b) L M K slope p rank hr forward n) := by
  unfold zeroWalkHistoryKernel
  infer_instance

noncomputable def zeroWalkFinitePathLaw (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (forward : Bool) : (n : ℕ) → Measure (ZeroWalkHistory b d B n)
  | 0 => zeroWalkPalmLaw L M K slope p rank
  | n+1 => (zeroWalkFinitePathLaw L M K slope p rank hr forward n) ⊗ₘ
    (zeroWalkHistoryKernel L M K slope p rank hr forward n)

theorem zeroWalkFinitePathLaw_isProbability (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (forward : Bool)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank) (n : ℕ) :
    IsProbabilityMeasure (zeroWalkFinitePathLaw (B := B) (b := b) L M K slope p rank hr forward n) := by
  induction n with
  | zero =>
    exact isProbabilityMeasure_zeroWalkPalmLaw L M K slope p rank hpos
      (zeroWalkRootMass_ne_top L M K slope p rank hr)
  | succ n ih =>
    letI := ih
    exact ⟨(Measure.compProd_apply_univ).trans measure_univ⟩

theorem lintegral_zeroWalkFinitePathLaw_succ (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (forward : Bool)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank) (n : ℕ)
    (test : ZeroWalkHistory b d B (n+1) → ℝ≥0∞) (htest : Measurable test) :
    (∫⁻ history, test history ∂zeroWalkFinitePathLaw L M K slope p rank hr forward (n+1)) =
      ∫⁻ past, ∑ port, zeroWalkPortWeight L M K slope forward
        (zeroWalkHistoryView L M K slope n past) port * test (past,port)
        ∂zeroWalkFinitePathLaw L M K slope p rank hr forward n := by
  letI := zeroWalkFinitePathLaw_isProbability L M K slope p rank hr forward hpos n
  change (∫⁻ history, test history ∂(_ ⊗ₘ zeroWalkHistoryKernel L M K slope p rank hr forward n)) = _
  rw [Measure.lintegral_compProd htest]
  exact lintegral_congr fun h => lintegral_zeroWalkPortKernel L M K slope forward
    (zeroWalkHistoryView L M K slope n h) (fun port => test (h,port))

/-- The same physical edge record is produced from either endpoint.
The incoming choice records the traversal in its original direction. -/
noncomputable def zeroWalkLabelledChoiceTest (L M K slope : ℝ) (forward : Bool)
    (test : ZeroWalkLabelledEdge b d B → ℝ≥0∞)
    (v : ZeroWalkView b d B) (choice : Option (Port d)) : ℝ≥0∞ :=
  match choice with
  | none => 0
  | some q =>
    match zeroWalkChosenEndpoint L M K slope v (some q) with
    | some (.inl a) =>
      let w := (shiftZeroObserved (B := B) (walkCellIndex B a.1) v.1, walkWithinCell B a.1)
      if forward then test (v,w,q,a.2,walkCellIndex B a.1)
      else test (w,v,a.2,q,-walkCellIndex B a.1)
    | _ => 0

theorem measurable_zeroWalkLabelledChoiceTest (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (forward : Bool)
    (test : ZeroWalkLabelledEdge b d B → ℝ≥0∞) (htest : Measurable test) :
    Measurable (Function.uncurry (zeroWalkLabelledChoiceTest L M K slope forward test)) := by
  apply measurable_from_prod_countable_left
  intro choice
  cases choice with
  | none => exact measurable_const
  | some q =>
    let g (e : ZeroWalkView b d B × Option (PhysicalDart d)) :=
      match e.2 with
      | some (.inl a) =>
        let w := (shiftZeroObserved (B := B) (walkCellIndex B a.1) e.1.1, walkWithinCell B a.1)
        if forward then test (e.1,w,q,a.2,walkCellIndex B a.1)
        else test (w,e.1,a.2,q,-walkCellIndex B a.1)
      | _ => 0
    have hg : Measurable g := by
      apply measurable_from_prod_countable_left
      intro e
      rcases e with _ | (a | a)
      · exact measurable_const
      · have hw : Measurable (fun v : ZeroWalkView b d B =>
            (shiftZeroObserved (B := B) (walkCellIndex B a.1) v.1,walkWithinCell B a.1)) :=
          ((shiftZeroObserved_preserves (B := B) p (walkCellIndex B a.1) rank hr).measurable.comp
          (measurable_fst (α := RootedZeroSignedSample b d) (β := AmbientCell d B))).prodMk
            (measurable_const (a := walkWithinCell B a.1))
        cases forward
        · exact htest.comp (hw.prodMk (measurable_id.prodMk measurable_const))
        · exact htest.comp (measurable_id.prodMk (hw.prodMk measurable_const))
      · exact measurable_const
    exact hg.comp (measurable_id.prodMk
      ((measurable_zeroWalkChosenEndpoint L M K slope).comp
        (measurable_id.prodMk (measurable_const (a := some q)))))

private theorem degree_mul_labelled_choice (L M K slope : ℝ) (forward : Bool)
    (test : ZeroWalkLabelledEdge b d B → ℝ≥0∞) (v : ZeroWalkView b d B) :
    ((zeroWalkPorts L M K slope forward v).card : ℝ≥0∞) *
      (∑ port : Option (Port d), zeroWalkPortWeight L M K slope forward v port *
        zeroWalkLabelledChoiceTest L M K slope forward test v port) =
      ∑ q : Port d, if q ∈ zeroWalkPorts L M K slope forward v
        then zeroWalkLabelledChoiceTest L M K slope forward test v (some q) else 0 := by
  let S := zeroWalkPorts L M K slope forward v
  rw [Fintype.sum_option]
  simp only [show zeroWalkLabelledChoiceTest L M K slope forward test v none = 0 from rfl, mul_zero,zero_add]
  change (S.card : ℝ≥0∞) * (∑ q : Port d, (if q ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) *
    zeroWalkLabelledChoiceTest L M K slope forward test v (some q)) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : q ∈ S
  · rw [if_pos (show q ∈ zeroWalkPorts L M K slope forward v from hq),if_pos hq,← mul_assoc,
      ENNReal.mul_inv_cancel (by exact_mod_cast (Finset.card_pos.mpr ⟨q,hq⟩).ne')
        (ENNReal.natCast_ne_top _),one_mul]
  · rw [if_neg (show q ∉ zeroWalkPorts L M K slope forward v from hq),if_neg hq,zero_mul,mul_zero]

/-- Exact equality of the two labelled-step distributions, now
normalized in the actual stationary Palm law. -/
theorem zeroWalkPalmLaw_labelled_reversal (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (test : ZeroWalkLabelledEdge b d B → ℝ≥0∞) (htest : Measurable test) :
    (∫⁻ v, ∫⁻ q, zeroWalkLabelledChoiceTest L M K slope true test v q
      ∂zeroWalkPortKernel L M K slope true v ∂zeroWalkPalmLaw L M K slope p rank) =
    ∫⁻ v, ∫⁻ q, zeroWalkLabelledChoiceTest L M K slope false test v q
      ∂zeroWalkPortKernel L M K slope false v ∂zeroWalkPalmLaw L M K slope p rank := by
  let T (forward : Bool) (v : ZeroWalkView b d B) := ∑ q : Option (Port d),
    zeroWalkPortWeight L M K slope forward v q * zeroWalkLabelledChoiceTest L M K slope forward test v q
  have hT forward : Measurable (T forward) := by
    apply Finset.measurable_sum
    intro q _
    exact ((measurable_zeroWalkPortWeight L M K slope forward).comp
      (measurable_id.prodMk measurable_const)).mul
      ((measurable_zeroWalkLabelledChoiceTest L M K slope p rank hr forward test htest).comp
        (measurable_id.prodMk measurable_const))
  simp_rw [lintegral_zeroWalkPortKernel]
  change (∫⁻ v, T true v ∂zeroWalkPalmLaw L M K slope p rank) =
    ∫⁻ v, T false v ∂zeroWalkPalmLaw L M K slope p rank
  rw [lintegral_zeroWalkPalmLaw L M K slope p rank (T true) (hT true),
    lintegral_zeroWalkPalmLaw L M K slope p rank (T false) (hT false)]
  congr 1
  have hf (z : RootedZeroSignedSample b d) (t : AmbientCell d B) :
      zeroWalkDegree L M K slope t z = (zeroWalkPorts L M K slope true (z,t)).card := rfl
  have hi := zeroWalkDegree_eq_in_ae (b := b) (B := B) L M K slope p rank hr
  calc
    _ = ∫⁻ z, zeroWalkLabelledForwardTest L M K slope test z ∂zeroObservedLaw b d p rank := by
      apply lintegral_congr
      intro z
      simp only [hf,T,degree_mul_labelled_choice,zeroWalkLabelledForwardTest,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro j _
      cases he : observedZeroEndpoint (B := B) L M K slope (walkCellState 0 (t,x,j)) z with
      | none => simp [zeroWalkPorts,zeroWalkLabelledChoiceTest,zeroWalkChosenEndpoint,he]
      | some r => cases r <;> simp [zeroWalkPorts,zeroWalkLabelledChoiceTest,zeroWalkChosenEndpoint,he]
    _ = ∫⁻ z, zeroWalkLabelledBackwardTest L M K slope test z ∂zeroObservedLaw b d p rank :=
      zeroWalk_labelled_forward_backward_pair L M K slope p rank hr hb hmiss test htest
    _ = _ := by
      symm
      apply lintegral_congr_ae
      filter_upwards [hi] with z hz
      simp only [hz,T,degree_mul_labelled_choice,zeroWalkLabelledBackwardTest,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro j _
      cases he : observedZeroEndpoint (B := B) L M K slope (walkCellState 0 (t,x,j)) z with
      | none => simp [zeroWalkPorts,zeroWalkLabelledChoiceTest,zeroWalkChosenEndpoint,he]
      | some r => cases r <;> simp [zeroWalkPorts,zeroWalkLabelledChoiceTest,zeroWalkChosenEndpoint,he]

end LorentzMirror.Homogenization
