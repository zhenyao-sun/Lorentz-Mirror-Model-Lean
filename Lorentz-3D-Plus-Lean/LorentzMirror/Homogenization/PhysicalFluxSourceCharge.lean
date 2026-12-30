import LorentzMirror.Homogenization.PhysicalFluxCurrentStationarity
import LorentzMirror.Homogenization.PhysicalFluxGradientReadout
import LorentzMirror.Homogenization.PositiveObservedTerminalCharge
import LorentzMirror.Homogenization.PhysicalFluxMomentBudget

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- The actual directed source half has the specified physical core
arrival label. Both parts are observable in the positive report. -/
def positiveObservedSourceJoin (L M K h : ℝ) (a t : State d) (z : RootedSignedSample b d) : Prop :=
  sampleCut z.1 (physicalBond a) = true ∧ z.2 a = false ∧
    reportedCurrentEndpoint (positiveObservedReport (B := B) L M K h z) (.inr a) = some (.inl t)

local instance fluxSourceEndpointMeasurableSpace : MeasurableSpace (Option (PhysicalDart d)) := ⊤
local instance fluxSourceEndpointSingletonClass : MeasurableSingletonClass (Option (PhysicalDart d)) := ⟨fun _ => trivial⟩

theorem measurableSet_positiveObservedSourceJoin (L M K h : ℝ) (a t : State d) :
    MeasurableSet {z : RootedSignedSample b d | positiveObservedSourceJoin (B := B) L M K h a t z} := by
  have hc : Measurable (fun z : RootedSignedSample b d => sampleCut z.1 (physicalBond a)) :=
    (measurable_pi_apply _).comp (measurable_sampleCut.comp measurable_fst)
  have hs : Measurable (fun z : RootedSignedSample b d => z.2 a) :=
    (measurable_pi_apply a).comp measurable_snd
  exact (hc (measurableSet_singleton true)).inter ((hs (measurableSet_singleton false)).inter
    (measurableSet_eq_fun ((measurable_reportedCurrentEndpoint (.inr a)).comp
      (measurable_positiveObservedReport (B := B) L M K h)) measurable_const))

theorem ae_positiveObservedSourceJoin_shift (L M K h p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b) (q : Site d) (ref : Port d) :
    ∀ᵐ z ∂positiveObservedLaw b d p rate rank, ∀ a t,
      positiveObservedSourceJoin (B := B) L M K h a t (shiftPositiveObserved (B := B) q z) ↔
      positiveObservedSourceJoin (B := B) L M K h (shiftState (cellOffset B q) a)
        (shiftState (cellOffset B q) t) z := by
  filter_upwards [ae_positiveObserved_currentEndpoint_shift (B := B) L M K h p rate hpos
    rank hr hb q ref] with z hz
  intro a t
  let x := cellOffset B q
  have he : reportedCurrentEndpoint (positiveObservedReport (B := B) L M K h z)
      (.inr (shiftState x a)) =
      (reportedCurrentEndpoint (positiveObservedReport (B := B) L M K h
        (shiftPositiveObserved (B := B) q z)) (.inr a)).map (shiftDart x) := hz (.inr a)
  unfold positiveObservedSourceJoin
  change (sampleCut z.1 (shiftBond x (physicalBond a)) = true ∧ z.2 (shiftState x a) = false ∧ _) ↔ _
  rw [← physicalBond_shiftState,he]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  let H := reportedCurrentEndpoint (positiveObservedReport (B := B) L M K h
    (shiftPositiveObserved (B := B) q z)) (.inr a)
  change H = some (.inl t) ↔ H.map (shiftDart x) = some (shiftDart x (.inl t))
  rw [← Option.map_some]
  exact (Option.map_injective (shiftDart_injective x)).eq_iff.symm

private theorem rootedOutgoingCutSource_of_observed (rank : State d → ℕ) (a : State d)
    (z : RootedSignedSample b d) (hcut : sampleCut z.1 (physicalBond a) = true)
    (hbit : (observePositiveSigns rank z).2 a = false) : rootedOutgoingCutSource rank a z := by
  have hh : positiveForward rank z a = false := hbit
  unfold positiveForward at hh
  rw [decide_eq_false_iff_not] at hh
  refine ⟨hcut,fun hout => hh ⟨?_,hout⟩⟩
  exact Or.inl ⟨0,by simp [stateAt_zero,physicalBond_mem_infiniteKept,hcut]⟩

/-- Two true cut sources cannot select the same incoming physical
core half-port. The uniqueness is that of the original paired
infinite graph, and holds simultaneously at every named slot. -/
theorem ae_positiveObservedSourceJoin_injective (L M K h p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b) :
    ∀ᵐ z ∂positiveObservedLaw b d p rate rank, ∀ a a' t : State d,
      positiveObservedSourceJoin (B := B) L M K h a t z →
      positiveObservedSourceJoin (B := B) L M K h a' t z → a = a' := by
  let obs := observePositiveSigns (b := b) rank
  let E := {z : RootedSignedSample b d | ∀ a a' t : State d,
    positiveObservedSourceJoin (B := B) L M K h a t z →
    positiveObservedSourceJoin (B := B) L M K h a' t z → a = a'}
  have hE : MeasurableSet E := by
    have he : E = ⋂ a : State d, ⋂ a' : State d, ⋂ t : State d, {z : RootedSignedSample b d |
        positiveObservedSourceJoin (B := B) L M K h a t z →
        positiveObservedSourceJoin (B := B) L M K h a' t z → a = a'} := by ext z; simp [E]
    rw [he]
    refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun a' => MeasurableSet.iInter fun t => ?_
    by_cases heq : a = a'
    · simp [heq]
    · simp only [heq,imp_false]
      rw [show {z : RootedSignedSample b d | positiveObservedSourceJoin (B := B) L M K h a t z →
          ¬ positiveObservedSourceJoin (B := B) L M K h a' t z} =
          ({z | positiveObservedSourceJoin (B := B) L M K h a t z} ∩
            {z | positiveObservedSourceJoin (B := B) L M K h a' t z})ᶜ from by ext z; simp only [Set.mem_setOf_eq,Set.mem_compl_iff,Set.mem_inter_iff]; tauto]
      exact ((measurableSet_positiveObservedSourceJoin L M K h a t).inter
        (measurableSet_positiveObservedSourceJoin L M K h a' t)).compl
  change ∀ᵐ z ∂(rootedSignedLaw b d p rate).map obs, z ∈ E
  apply (ae_map_iff (measurable_observePositiveSigns rank).aemeasurable hE).mpr
  filter_upwards [ae_rootedFluxPairing (B := B) L M K h rank hr hb p rate hpos] with z ⟨P⟩
  intro a a' t ha ha'
  have he (a : State d) (ha : positiveObservedSourceJoin (B := B) L M K h a t (obs z)) :
      ∃ e : RootedFluxArrow (B := B) L M K h rank z, e.val.val = .inr a ∧ P.inDart e = .inl t := by
    let e : RootedFluxArrow (B := B) L M K h rank z :=
      ⟨⟨.inr a,ha.1⟩,rootedOutgoingCutSource_of_observed rank a z ha.1 ha.2.1⟩
    refine ⟨e,rfl,?_⟩
    have hh := ha.2.2
    change reportedCurrentEndpoint (positiveObservedReport (B := B) L M K h (observePositiveSigns rank z))
      (.inr a) = _ at hh
    rw [positiveObservedReport_pullback] at hh
    unfold reportedCurrentEndpoint at hh
    rw [namedReturn_eq_report L M K h rank z a.2] at hh
    rw [P.inDart_eq_chartEnd]
    unfold rootedInfiniteArrowEnd rootedInfiniteNamedReturn
    change ((namedReturn (sampleMatching z.1) (sampleCut z.1) (rootedInfiniteCore (B := B) L M K h z)
      (.inr a)).map Prod.snd).getD (.inr a) = _
    rw [hh]
    rfl
  obtain ⟨e,he₁,ht⟩ := he a ha
  obtain ⟨e',he',ht'⟩ := he a' ha'
  exact Sum.inr.inj (he₁.symm.trans ((congrArg (fun e : RootedFluxArrow (B := B) L M K h rank z =>
    e.val.val) (P.inDart_injective (ht.trans ht'.symm))).trans he'))

/-- On the original signed sample a source join in the observed laws
is exactly the original directed arrow from that cut half to the
named physical core arrival, without changing endpoint labels. -/
theorem RootedFluxPairing.positiveObservedSourceJoin_at_terminal
    {L M K h : ℝ} {rank : State d → ℕ} {z : RootedSignedSample b d}
    (P : RootedFluxPairing (B := B) L M K h rank z) (e : RootedFluxArrow (B := B) L M K h rank z)
    (a t : State d) (ha : e.val.val = .inr a) (ht : P.inDart e = .inl t) :
    positiveObservedSourceJoin (B := B) L M K h a t (observePositiveSigns rank z) := by
  have hs := e.property
  rw [ha] at hs
  change rootedOutgoingCutSource rank a z at hs
  have hc : sampleCut z.1 (physicalBond a) = true := hs.1
  have he : (observePositiveSigns rank z).2 a = false := by
    change positiveForward rank z a = false
    unfold positiveForward
    rw [decide_eq_false_iff_not]
    exact fun hh => hs.2 hh.2
  refine ⟨hc,he,?_⟩
  rw [positiveObserved_currentEndpoint_eq (B := B) L M K h (observePositiveSigns rank z) a.2]
  have hu := P.ret e.val
  rw [ha] at hu
  change rootedInfiniteNamedReturn (B := B) L M K h (.inr a) z.1 = _
    at hu
  change (rootedInfiniteNamedReturn (B := B) L M K h (.inr a) z.1).map Prod.snd = some (.inl t)
  rw [hu]
  simpa only [Option.map_some,Prod.snd,RootedFluxPairing.inDart] using congrArg some ht

/-- The original source-to-core current charge between two physical
cells. A measurable weight follows its actual receiving label. -/
noncomputable def positiveObservedSourceTransport (L M K h : ℝ)
    (W : State d → RootedSignedSample b d → ℝ≥0∞) (q r : Site d)
    (z : RootedSignedSample b d) : ℝ≥0∞ :=
  ∑ a : WalkCellPort d B, ∑ t : WalkCellPort d B,
    if positiveObservedSourceJoin (B := B) L M K h (walkCellState q a) (walkCellState r t) z
    then W (walkCellState r t) z else 0

theorem positiveObservedSourceTransport_shift (L M K h p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (ref : Port d) (W : State d → RootedSignedSample b d → ℝ≥0∞)
    (hWcov : ∀ q a, ∀ᵐ z ∂positiveObservedLaw b d p rate rank,
      W a (shiftPositiveObserved (B := B) q z) = W (shiftState (cellOffset B q) a) z)
    (q r u : Site d) :
    ∀ᵐ z ∂positiveObservedLaw b d p rate rank,
      positiveObservedSourceTransport (B := B) L M K h W q r (shiftPositiveObserved (B := B) u z) =
        positiveObservedSourceTransport (B := B) L M K h W (q+u) (r+u) z := by
  let F := positiveObservedSourceTransport (B := B) L M K h W
  let sh := shiftPositiveObserved (B := B) (b := b) (d := d)
  change ∀ᵐ z ∂positiveObservedLaw b d p rate rank, F q r (sh u z) = F (q+u) (r+u) z
  filter_upwards [ae_positiveObservedSourceJoin_shift (B := B) L M K h p rate hpos rank hr hb u ref,
    ae_all_iff.mpr (hWcov u)] with z hz hw
  unfold F positiveObservedSourceTransport
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro t _
  have ha : shiftState (cellOffset B u) (walkCellState q a) = walkCellState (q+u) a := by
    rw [walkCellState_shift,add_comm u q]
  have ht : shiftState (cellOffset B u) (walkCellState r t) = walkCellState (r+u) t := by
    rw [walkCellState_shift,add_comm u r]
  change (if positiveObservedSourceJoin (B := B) L M K h (walkCellState q a)
    (walkCellState r t) (sh u z) then W (walkCellState r t) (sh u z) else 0) = _
  rw [if_congr ((hz _ _).trans (by rw [ha,ht])) (by rw [hw,ht]) rfl]

set_option maxHeartbeats 500000 in
/-- Transport the actual terminal-source weight to the core arrival
cell. The label uniqueness bounds the result by each core slot's one
original stationary weight. -/
theorem positiveObservedSourceTransport_lintegral_eq (L M K h p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (ref : Port d) (W : State d → RootedSignedSample b d → ℝ≥0∞)
    (hW : ∀ a, Measurable (W a))
    (hWcov : ∀ q a, ∀ᵐ z ∂positiveObservedLaw b d p rate rank,
      W a (shiftPositiveObserved (B := B) q z) = W (shiftState (cellOffset B q) a) z) :
    (∫⁻ z, ∑' r : Site d, positiveObservedSourceTransport (B := B) L M K h W 0 r z
      ∂positiveObservedLaw b d p rate rank) =
      ∫⁻ z, ∑ t : WalkCellPort d B,
        if ∃ a, positiveObservedSourceJoin (B := B) L M K h a (walkCellState 0 t) z
        then W (walkCellState 0 t) z else 0 ∂positiveObservedLaw b d p rate rank := by
  let μ := positiveObservedLaw b d p rate rank
  let F := positiveObservedSourceTransport (B := B) L M K h W
  let sh := shiftPositiveObserved (B := B) (b := b) (d := d)
  have hm (q r : Site d) : Measurable (F q r) :=
    Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun t _ =>
      (hW _).ite (measurableSet_positiveObservedSourceJoin (B := B) L M K h
        (walkCellState q a) (walkCellState r t)) measurable_const
  have hpres q : MeasurePreserving (sh q) μ μ :=
    shiftPositiveObserved_preserves (B := B) p rate hpos hb q rank hr
  have hcov := positiveObservedSourceTransport_shift (B := B) L M K h p rate hpos rank hr hb ref W hWcov
  change (∫⁻ z, ∑' r : Site d, F 0 r z ∂μ) = _
  rw [root_mass_transport_ae μ sh hpres F hm hcov]
  apply lintegral_congr_ae
  filter_upwards [ae_positiveObservedSourceJoin_injective (B := B) L M K h p rate hpos rank hr hb] with z hz
  have hswap (q : Site d) : F q 0 z = ∑ t : WalkCellPort d B, ∑ a : WalkCellPort d B,
      if positiveObservedSourceJoin (B := B) L M K h (walkCellState q a) (walkCellState 0 t) z
      then W (walkCellState 0 t) z else 0 := Finset.sum_comm
  simp_rw [hswap]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply Finset.sum_congr rfl
  intro t _
  let joins s := positiveObservedSourceJoin (B := B) L M K h s (walkCellState 0 t) z
  by_cases h : ∃ a, joins a
  · obtain ⟨a,ha⟩ := h
    have he (q : Site d) (s : WalkCellPort d B) : joins (walkCellState q s) ↔ walkCellState q s = a :=
      ⟨fun hs => hz _ _ _ hs ha,fun hs => hs.symm ▸ ha⟩
    change (∑' q : Site d, ∑ s : WalkCellPort d B, if joins (walkCellState q s)
      then W (walkCellState 0 t) z else 0) = if ∃ a, joins a then W (walkCellState 0 t) z else 0
    rw [if_pos ⟨a,ha⟩]
    simp_rw [he]
    exact tsum_walkCellState_indicator a (fun _ _ => W (walkCellState 0 t) z)
  · have hn (q : Site d) (s : WalkCellPort d B) : ¬ joins (walkCellState q s) := fun hs => h ⟨_,hs⟩
    change (∑' q : Site d, ∑ s : WalkCellPort d B, if joins (walkCellState q s)
      then W (walkCellState 0 t) z else 0) = if ∃ a, joins a then W (walkCellState 0 t) z else 0
    simp [hn,h]

/-- The source energy expectation is the same for every fixed
departure cell, with its physically translated receiving weights. -/
theorem positiveObservedSourceTransport_lintegral_eq_root
    (L M K h p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (ref : Port d) (W : State d → RootedSignedSample b d → ℝ≥0∞)
    (hW : ∀ a, Measurable (W a))
    (hWcov : ∀ q a, ∀ᵐ z ∂positiveObservedLaw b d p rate rank,
      W a (shiftPositiveObserved (B := B) q z) = W (shiftState (cellOffset B q) a) z) (q : Site d) :
    (∫⁻ z, ∑' r : Site d, positiveObservedSourceTransport (B := B) L M K h W q r z
      ∂positiveObservedLaw b d p rate rank) =
    ∫⁻ z, ∑' r : Site d, positiveObservedSourceTransport (B := B) L M K h W 0 r z
      ∂positiveObservedLaw b d p rate rank := by
  let μ := positiveObservedLaw b d p rate rank
  let F := positiveObservedSourceTransport (B := B) L M K h W
  let sh := shiftPositiveObserved (B := B) (b := b) (d := d) q
  have hm (r : Site d) : Measurable (F 0 r) :=
    Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun t _ =>
      (hW _).ite (measurableSet_positiveObservedSourceJoin (B := B) L M K h
        (walkCellState 0 a) (walkCellState r t)) measurable_const
  have hp : MeasurePreserving sh μ μ :=
    shiftPositiveObserved_preserves (B := B) p rate hpos hb q rank hr
  have hshift : ∀ᵐ z ∂μ, ∀ r : Site d, F 0 r (sh z) = F q (r+q) z := by
    rw [ae_all_iff]
    intro r
    simpa only [zero_add] using positiveObservedSourceTransport_shift (B := B)
      L M K h p rate hpos rank hr hb ref W hWcov 0 r q
  calc
    _ = ∫⁻ z, ∑' r : Site d, F 0 r (sh z) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hshift] with z hz
      simp_rw [hz]
      exact ((Equiv.addRight q).tsum_eq (fun r => F q r z)).symm
    _ = _ := hp.lintegral_comp (Measurable.tsum hm)

/-- The count transported to a given core cell has expectation at
most the genuine cut intensity times the number of named cell
ports. A source has at most its one labelled physical head. -/
theorem positiveObserved_incomingSource_count_lintegral_le
    (L M K h p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b) (ref : Port d) :
    (∫⁻ z, ∑ t : WalkCellPort d B,
      if ∃ a, positiveObservedSourceJoin (B := B) L M K h a (walkCellState 0 t) z
      then (1 : ℝ≥0∞) else 0 ∂positiveObservedLaw b d p rate rank) ≤
      (Fintype.card (WalkCellPort d B) : ℝ≥0∞) * ENNReal.ofReal (rate : ℝ) := by
  let μ := positiveObservedLaw b d p rate rank
  let F := positiveObservedSourceTransport (B := B) (b := b) (d := d) L M K h (fun _ _ => (1 : ℝ≥0∞))
  rw [← positiveObservedSourceTransport_lintegral_eq (B := B) L M K h p rate hpos rank hr hb ref
    (fun _ _ => 1) (fun _ => measurable_const) (fun _ _ => Eventually.of_forall fun _ => rfl)]
  have hcount z : (∑' r : Site d, F 0 r z) ≤
      ∑ a : WalkCellPort d B, if sampleCut z.1 (physicalBond (walkCellState 0 a)) = true
        then (1 : ℝ≥0∞) else 0 := by
    unfold F positiveObservedSourceTransport
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    apply Finset.sum_le_sum
    intro a _
    let s := walkCellState 0 a
    let joins t := positiveObservedSourceJoin (B := B) L M K h s t z
    change (∑' r : Site d, ∑ t : WalkCellPort d B, if joins (walkCellState r t) then 1 else 0) ≤ _
    by_cases hs : ∃ t, joins t
    · obtain ⟨t,ht⟩ := hs
      rw [if_pos ht.1]
      have he (u : State d) : joins u ↔ u = t :=
        ⟨fun hu => Sum.inl.inj (Option.some.inj (hu.2.2.symm.trans ht.2.2)),
          fun h => h.symm ▸ ht⟩
      simp_rw [he]
      exact (tsum_walkCellState_indicator t (fun _ _ => 1)).le
    · have hn (r : Site d) (b : WalkCellPort d B) : ¬ joins (walkCellState r b) :=
        fun hh => hs ⟨_,hh⟩
      simp [hn]
  refine (lintegral_mono hcount).trans_eq ?_
  let G (a : WalkCellPort d B) (z : RootedSignedSample b d) :=
    if sampleCut z.1 (physicalBond (walkCellState 0 a)) = true then (1 : ℝ≥0∞) else 0
  let E (a : WalkCellPort d B) := {z : RootedSignedSample b d |
    sampleCut z.1 (physicalBond (walkCellState 0 a)) = true}
  have hm (a : WalkCellPort d B) : MeasurableSet (E a) :=
    ((measurable_pi_apply _).comp (measurable_sampleCut.comp measurable_fst)) (measurableSet_singleton true)
  have hG (a : WalkCellPort d B) : Measurable (G a) := measurable_const.ite (hm a) measurable_const
  have hμ (a : WalkCellPort d B) : μ (E a) = ENNReal.ofReal (rate : ℝ) := by
    rw [← (observePositiveSigns_preserves (b := b) p rate rank).measure_preimage (hm a).nullMeasurableSet]
    exact rootedSignedLaw_namedTerminal_mass p rate (walkCellState 0 a)
  have hI (a : WalkCellPort d B) : (∫⁻ z, G a z ∂μ) = μ (E a) := by
    have he : G a = Set.indicator (E a) (fun _ => (1 : ℝ≥0∞)) := by
      funext z
      by_cases hz : sampleCut z.1 (physicalBond (walkCellState 0 a)) = true <;>
        simp [G,E,Set.indicator_apply,hz]
    rw [he]
    rw [lintegral_indicator (hm a),lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  change (∫⁻ z, ∑ a : WalkCellPort d B, G a z ∂μ) = _
  rw [lintegral_finsetSum _ (fun a _ => hG a)]
  simp [hI,hμ,nsmul_eq_mul]

end LorentzMirror.Homogenization
