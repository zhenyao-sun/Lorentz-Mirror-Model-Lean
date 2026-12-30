import LorentzMirror.Homogenization.ObservedSpatialWindows
import LorentzMirror.Homogenization.PhysicalPalm
import LorentzMirror.Homogenization.ZeroWalkMassTransport

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

private theorem namedReturn_terminal_cut (ω : Environment d) (cut : PhysicalBond d → Bool)
    (C : Set (Site d)) (a t : State d) (m : ℕ)
    (h : namedReturn ω cut C (.inl a) = some (m,.inr t)) : cut (physicalBond t) = true := by
  have hvalid (n : ℕ) : ∀ u, (namedStep ω cut C)^[n] (.inl a) = Sum.inr u →
      cut (physicalBond u) = true := by
    cases n with
    | zero => simp
    | succ n =>
      intro u hu
      rw [Function.iterate_succ_apply'] at hu
      change namedTurn ω C (namedCross cut ((namedStep ω cut C)^[n] (.inl a))) = .inr u at hu
      cases he : (namedStep ω cut C)^[n] (Sum.inl a) with
      | inr v => by_cases hv : v.1 ∈ C <;> simp [he,namedCross,namedTurn,hv] at hu
      | inl v =>
        by_cases hv : cut (physicalBond v) = true
        · have hvt : v = u := by simpa [he,namedCross,namedTurn,hv] using hu
          exact hvt ▸ hv
        · by_cases hs : (reverseState v).1 ∈ C <;>
            simp [he,namedCross,namedTurn,hv,hs] at hu
  unfold namedReturn at h
  split at h
  · rename_i hret
    exact hvalid (Nat.find hret) t (congrArg Prod.snd (Option.some.inj h))
  · contradiction

/-- A retained core departure has at most one matching terminal label,
and every terminal in its image is a physical cut. -/
theorem positiveChart_terminal_injective (ω : Environment d) (cut : PhysicalBond d → Bool)
    (C : Set (Site d)) (bit : State d → Bool) (a a' t : State d)
    (ha : a.2 ∈ (infinitePhysicalPortWalkChart ω cut C bit).outgoing a.1)
    (ha' : a'.2 ∈ (infinitePhysicalPortWalkChart ω cut C bit).outgoing a'.1)
    (ht : (infinitePhysicalPortWalkChart ω cut C bit).jumpEnd a = .inr t)
    (ht' : (infinitePhysicalPortWalkChart ω cut C bit).jumpEnd a' = .inr t) :
    cut (physicalBond t) = true ∧ a = a' := by
  have get (s : State d) (hs : (infinitePhysicalPortWalkChart ω cut C bit).jumpEnd s = .inr t) :
      ∃ m, namedReturn ω cut C (.inl s) = some (m,.inr t) := by
    change ((namedReturn ω cut C (.inl s)).map Prod.snd).getD (.inl s) = .inr t at hs
    cases he : namedReturn ω cut C (.inl s) with
    | none => simp [he] at hs
    | some u =>
      rcases u with ⟨m,e⟩
      have h : e = .inr t := by simpa [he] using hs
      exact ⟨m,by rw [h]⟩
  obtain ⟨m,hm⟩ := get a ht
  obtain ⟨n,hn⟩ := get a' ht'
  refine ⟨namedReturn_terminal_cut ω cut C a t m hm,?_⟩
  have hca := (mem_infinitePhysicalOutgoingPorts_iff ω cut C bit a.1 a.2).mp ha |>.1
  have hca' := (mem_infinitePhysicalOutgoingPorts_iff ω cut C bit a'.1 a'.2).mp ha' |>.1
  have hback := namedReturn_reverse ω cut C (.inl a) (.inr t) m (by simp)
    (by simp [namedTurn,hca]) hm
  have hback' := namedReturn_reverse ω cut C (.inl a') (.inr t) n (by simp)
    (by simp [namedTurn,hca']) hn
  exact Sum.inl.inj (congrArg Prod.snd (Option.some.inj (hback.symm.trans hback')))

/-- Every terminal collects at most its own physical cut flag, even
when possible departures are summed over all cells and all port labels. -/
theorem positiveChart_terminal_incomingCount_le (ω : Environment d)
    (cut : PhysicalBond d → Bool) (C : Set (Site d)) (bit : State d → Bool)
    (t : State d) :
    let A := infinitePhysicalPortWalkChart ω cut C bit
    (∑' q : Site d, ∑ a : WalkCellPort d B,
      if (walkCellState q a).2 ∈ A.outgoing (walkCellState q a).1 ∧
        A.jumpEnd (walkCellState q a) = .inr t then (1 : ℝ≥0∞) else 0) ≤
        if cut (physicalBond t) = true then 1 else 0 := by
  intro A
  let joins (a : State d) := a.2 ∈ A.outgoing a.1 ∧ A.jumpEnd a = .inr t
  change (∑' q : Site d, ∑ a : WalkCellPort d B,
      if joins (walkCellState q a) then (1 : ℝ≥0∞) else 0) ≤ _
  by_cases h : ∃ a, joins a
  · obtain ⟨a,ha⟩ := h
    have hcut := (positiveChart_terminal_injective ω cut C bit a a t ha.1 ha.1 ha.2 ha.2).1
    have he (q : Site d) (s : WalkCellPort d B) : joins (walkCellState q s) ↔ walkCellState q s = a :=
      ⟨fun hs => (positiveChart_terminal_injective ω cut C bit _ a t hs.1 ha.1 hs.2 ha.2).2,
        fun hs => hs.symm ▸ ha⟩
    simp_rw [he]
    rw [tsum_walkCellState_indicator a (fun _ _ => 1),if_pos hcut]
  · have hn (q : Site d) (s : WalkCellPort d B) : ¬ joins (walkCellState q s) :=
      fun hs => h ⟨_,hs⟩
    simp only [hn,ite_false,Finset.sum_const_zero,tsum_zero,zero_le]

local instance positiveTerminalDartSpace : MeasurableSpace (PhysicalDart d) := ⊤
local instance positiveTerminalDartSingleton : MeasurableSingletonClass (PhysicalDart d) :=
  ⟨fun _ => trivial⟩
local instance positiveTerminalReportSpace : MeasurableSpace (RootedGraphReadout d) := ⊤

noncomputable def positiveObservedSinkJoin (L M K slope : ℝ) (a t : State d)
    (z : RootedSignedSample b d) : Prop :=
  let A := reportedWalkChart (positiveObservedReport (B := B) L M K slope z)
  a.2 ∈ A.outgoing a.1 ∧ A.jumpEnd a = .inr t

theorem measurableSet_positiveObservedSinkJoin (L M K slope : ℝ) (a t : State d) :
    MeasurableSet {z : RootedSignedSample b d | positiveObservedSinkJoin (B := B) L M K slope a t z} := by
  unfold positiveObservedSinkJoin
  have hs :
      {z : RootedSignedSample b d |
        a.2 ∈ (reportedWalkChart (positiveObservedReport (B := B) L M K slope z)).outgoing a.1} =
      {z : RootedSignedSample b d |
        positiveObservedOutgoing (B := B) L M K slope a z = true} := by
    ext z
    simp [positiveObservedOutgoing_eq_chart]
  have hm : MeasurableSet {z : RootedSignedSample b d |
      a.2 ∈ (reportedWalkChart (positiveObservedReport (B := B) L M K slope z)).outgoing a.1} := by
    rw [hs]
    exact measurableSet_eq_fun (measurable_positiveObservedOutgoing (B := B) (b := b) L M K slope a)
      measurable_const
  exact hm.inter (measurableSet_eq_fun ((measurable_reportedChartJumpEnd a).comp
    (measurable_positiveObservedReport (B := B) (b := b) L M K slope)) measurable_const)

noncomputable def positiveObservedSinkCount (L M K slope : ℝ) (q r : Site d)
    (z : RootedSignedSample b d) : ℝ≥0∞ :=
  ∑ a : WalkCellPort d B, ∑ t : WalkCellPort d B,
    if positiveObservedSinkJoin (B := B) L M K slope (walkCellState q a) (walkCellState r t) z
    then 1 else 0

theorem positiveObservedSinkCount_shift_ae (L M K slope : ℝ) (p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (port : Port d) (q r u : Site d) :
    ∀ᵐ z ∂positiveObservedLaw b d p rate rank,
      positiveObservedSinkCount (B := B) L M K slope q r (shiftPositiveObserved (B := B) u z) =
        positiveObservedSinkCount (B := B) L M K slope (q+u) (r+u) z := by
  let F := positiveObservedSinkCount (B := B) (b := b) (d := d) L M K slope
  let sh := shiftPositiveObserved (B := B) (b := b) (d := d)
  change ∀ᵐ z ∂positiveObservedLaw b d p rate rank, F q r (sh u z) = F (q+u) (r+u) z
  have hreport := ae_positiveObservedReport_chart (B := B) L M K slope p rate hpos rank hb port
  have hpres u := shiftPositiveObserved_preserves (B := B) (b := b) p rate hpos hb u rank hr
  filter_upwards [hreport,(hpres u).quasiMeasurePreserving.ae hreport,
    ae_positiveObservedChart_shift (B := B) L M K slope p rate hb rank] with z hz hu hc
  let x := cellOffset B u
  let A := positiveObservedChart (B := B) L M K slope z
  let C := positiveObservedChart (B := B) L M K slope (sh u z)
  have hout : ∀ y, C.outgoing y = A.outgoing (x+y) := (hc u).1
  have hend : ∀ a, shiftDart x (C.jumpEnd a) = A.jumpEnd (shiftState x a) := (hc u).2
  unfold F positiveObservedSinkCount
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro t _
  apply if_congr _ rfl rfl
  change reportedWalkChart (positiveObservedReport (B := B) L M K slope (sh u z)) = C at hu
  change reportedWalkChart (positiveObservedReport (B := B) L M K slope z) = A at hz
  let s := walkCellState q a
  let v := walkCellState r t
  have ha : walkCellState (q+u) a = shiftState x s := by
    rw [walkCellState_shift,add_comm u q]
  have ht : walkCellState (r+u) t = shiftState x v := by
    rw [walkCellState_shift,add_comm u r]
  simp only [positiveObservedSinkJoin,hz,hu,ha,ht]
  change (s.2 ∈ C.outgoing s.1 ∧ C.jumpEnd s = .inr v) ↔
    (s.2 ∈ A.outgoing (x+s.1) ∧ A.jumpEnd (shiftState x s) = .inr (shiftState x v))
  rw [hout,← hend]
  apply and_congr Iff.rfl
  change C.jumpEnd s = .inr v ↔ shiftDart x (C.jumpEnd s) = shiftDart x (.inr v)
  have hi : Function.Injective (shiftDart x) :=
    Sum.map_injective.mpr ⟨shiftState_injective _,shiftState_injective _⟩
  exact ⟨congrArg (shiftDart x),fun h => hi h⟩

set_option maxHeartbeats 800000 in
/-- Original-law terminal charge in one physical cell. Mass transport
moves the outgoing core slots to their labeled cut heads. Each cut
head can receive at most one slot. -/
theorem positiveObservedSinkCount_lintegral_le (L M K slope : ℝ) (p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (port : Port d) :
    (∫⁻ z, ∑' r : Site d, positiveObservedSinkCount (B := B) L M K slope 0 r z
        ∂positiveObservedLaw b d p rate rank) ≤
      (Fintype.card (WalkCellPort d B) : ℝ≥0∞) * ENNReal.ofReal (rate : ℝ) := by
  let μ := positiveObservedLaw b d p rate rank
  let F := positiveObservedSinkCount (B := B) (b := b) (d := d) L M K slope
  let sh := shiftPositiveObserved (B := B) (b := b) (d := d)
  have hm (q r : Site d) : Measurable (F q r) :=
    Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun t _ =>
      measurable_const.ite (measurableSet_positiveObservedSinkJoin (B := B)
        L M K slope (walkCellState q a) (walkCellState r t)) measurable_const
  have hreport := ae_positiveObservedReport_chart (B := B) L M K slope p rate hpos rank hb port
  have hpres u := shiftPositiveObserved_preserves (B := B) (b := b) p rate hpos hb u rank hr
  have hc := positiveObservedSinkCount_shift_ae (B := B) L M K slope p rate hpos rank hr hb port
  rw [root_mass_transport_ae μ sh hpres F hm hc]
  have hin : ∀ᵐ z ∂μ, (∑' q : Site d, F q 0 z) ≤
      ∑ t : WalkCellPort d B, if sampleCut z.1 (physicalBond (walkCellState 0 t)) = true then 1 else 0 := by
    filter_upwards [hreport] with z hz
    unfold F positiveObservedSinkCount
    have hswap (q : Site d) :
        (∑ a : WalkCellPort d B, ∑ t : WalkCellPort d B,
          if positiveObservedSinkJoin (B := B) L M K slope (walkCellState q a) (walkCellState 0 t) z
          then (1 : ℝ≥0∞) else 0) =
        ∑ t : WalkCellPort d B, ∑ a : WalkCellPort d B,
          if positiveObservedSinkJoin (B := B) L M K slope (walkCellState q a) (walkCellState 0 t) z
          then (1 : ℝ≥0∞) else 0 := Finset.sum_comm
    simp_rw [hswap]
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    apply Finset.sum_le_sum
    intro t _
    simp only [positiveObservedSinkJoin,hz,positiveObservedChart]
    exact positiveChart_terminal_incomingCount_le (B := B) _ _ _ _ (walkCellState 0 t)
  refine (lintegral_mono_ae hin).trans_eq ?_
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  have hcut : MeasurePreserving (fun z : RootedSignedSample b d => sampleCut z.1) μ
      (latticeCutLaw d rate) := by
    have hm : MeasurePreserving (fun z : RootedSignedSample b d => sampleCut z.1)
        (rootedSignedLaw b d p rate) (latticeCutLaw d rate) :=
      (measurePreserving_snd (μ := markedEnvironmentLaw d p) (ν := latticeCutLaw d rate)).comp
        ((measurePreserving_snd (μ := gridDigitLaw b d) (ν := markedCutSampleLaw d p rate)).comp
          (measurePreserving_fst (μ := (gridDigitLaw b d).prod (markedCutSampleLaw d p rate))
            (ν := commonSignLaw d)))
    refine ⟨hm.measurable,?_⟩
    change Measure.map (fun z : RootedSignedSample b d => sampleCut z.1)
      ((rootedSignedLaw b d p rate).map (observePositiveSigns rank)) = latticeCutLaw d rate
    rw [Measure.map_map hm.measurable (measurable_observePositiveSigns rank)]
    exact hm.map_eq
  let E (t : WalkCellPort d B) := {c : PhysicalBond d → Bool |
    c (physicalBond (walkCellState 0 t)) = true}
  have hE (t : WalkCellPort d B) : MeasurableSet (E t) :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have hI (t : WalkCellPort d B) : Measurable ((E t).indicator (1 : (PhysicalBond d → Bool) → ℝ≥0∞)) :=
    measurable_const.indicator (hE t)
  have he : (fun z : RootedSignedSample b d =>
      ∑ t : WalkCellPort d B, if sampleCut z.1 (physicalBond (walkCellState 0 t)) = true then
        (1 : ℝ≥0∞) else 0) =
      fun z => ∑ t : WalkCellPort d B, (E t).indicator (1 : (PhysicalBond d → Bool) → ℝ≥0∞) (sampleCut z.1) := by
    funext z
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : sampleCut z.1 (physicalBond (walkCellState 0 t)) = true <;>
      simp [Set.indicator_apply,E,h]
  have hr' (t : WalkCellPort d B) :
      (∫⁻ z, (E t).indicator (1 : (PhysicalBond d → Bool) → ℝ≥0∞) (sampleCut z.1) ∂μ) = ENNReal.ofReal (rate : ℝ) := by
    rw [hcut.lintegral_comp (hI t),lintegral_indicator_one (hE t)]
    exact latticeCutLaw_root (walkCellState 0 t) rate
  rw [he]
  let G (t : WalkCellPort d B) (z : RootedSignedSample b d) :=
    (E t).indicator (1 : (PhysicalBond d → Bool) → ℝ≥0∞) (sampleCut z.1)
  calc
    (∫⁻ z, ∑ t, G t z ∂μ) = ∑ t, ∫⁻ z, G t z ∂μ :=
      lintegral_finsetSum (μ := μ) (f := G) Finset.univ
        (fun t _ => (hI t).comp hcut.measurable)
    _ = _ := by simp [G,hr',nsmul_eq_mul]

/-- The physical sink budget is the same in each fixed departure
cell by stationarity of the original observed law. -/
theorem positiveObservedSinkCount_lintegral_le_at (L M K slope : ℝ) (p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (port : Port d) (q : Site d) :
    (∫⁻ z, ∑' r : Site d, positiveObservedSinkCount (B := B) L M K slope q r z
        ∂positiveObservedLaw b d p rate rank) ≤
      (Fintype.card (WalkCellPort d B) : ℝ≥0∞) * ENNReal.ofReal (rate : ℝ) := by
  let μ := positiveObservedLaw b d p rate rank
  let F := positiveObservedSinkCount (B := B) (b := b) (d := d) L M K slope
  let sh := shiftPositiveObserved (B := B) (b := b) (d := d) q
  have hm (r : Site d) : Measurable (F 0 r) :=
    Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun t _ =>
      measurable_const.ite (measurableSet_positiveObservedSinkJoin (B := B)
        L M K slope (walkCellState 0 a) (walkCellState r t)) measurable_const
  have hp : MeasurePreserving sh μ μ :=
    shiftPositiveObserved_preserves (B := B) p rate hpos hb q rank hr
  have hshift : ∀ᵐ z ∂μ, ∀ r : Site d, F 0 r (sh z) = F q (r+q) z := by
    rw [ae_all_iff]
    intro r
    simpa only [zero_add] using
      positiveObservedSinkCount_shift_ae (B := B) L M K slope p rate hpos rank hr hb port 0 r q
  calc
    _ = ∫⁻ z, ∑' r : Site d, F 0 r (sh z) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hshift] with z hz
      simp_rw [hz]
      exact ((Equiv.addRight q).tsum_eq (fun r => F q r z)).symm
    _ = ∫⁻ z, ∑' r : Site d, F 0 r z ∂μ := hp.lintegral_comp (Measurable.tsum hm)
    _ ≤ _ := positiveObservedSinkCount_lintegral_le (B := B) L M K slope p rate hpos rank hr hb port

theorem positiveObservedSinkCount_eq_outgoing (L M K slope : ℝ) (z : RootedSignedSample b d) :
    let A := reportedWalkChart (positiveObservedReport (B := B) L M K slope z)
    (∑' r : Site d, positiveObservedSinkCount (B := B) L M K slope 0 r z) =
      ∑ a : WalkCellPort d B, if (walkCellState 0 a).2 ∈ A.outgoing (walkCellState 0 a).1 then
        (A.jumpEnd (walkCellState 0 a)).elim (fun _ => 0) (fun _ => 1) else 0 := by
  intro A
  unfold positiveObservedSinkCount
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply Finset.sum_congr rfl
  intro a _
  let s := walkCellState 0 a
  change (∑' r : Site d, ∑ t : WalkCellPort d B,
      @ite ℝ≥0∞ (s.2 ∈ A.outgoing s.1 ∧ A.jumpEnd s = .inr (walkCellState r t))
        (Classical.propDecidable _) 1 0) =
    if s.2 ∈ A.outgoing s.1 then (A.jumpEnd s).elim (fun _ => 0) (fun _ => 1) else 0
  by_cases hm : s.2 ∈ A.outgoing s.1
  · cases h : A.jumpEnd s with
    | inl u => simp [hm,h]
    | inr u =>
      simp only [hm,true_and,h,Sum.inl.injEq,Sum.inr.injEq,ite_true,Sum.elim_inr]
      simpa only [eq_comm] using (tsum_walkCellState_indicator (B := B) u
        (fun _ _ => 1))
  · simp [hm]

/-- The expected scaled grounded-star defect per cell is of order
`rate / ε`. The positive-cut terminal intensity is taken under
the same observed law as the scaled gradient. -/
theorem positiveObservedScaledStar_lintegral_le (L M K slope : ℝ) (p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (port : Port d) (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    (∫⁻ z, ∑ x : AmbientCell d B, ENNReal.ofReal ‖∑ q : Port d,
      positiveObservedGradient (B := B) L M K slope f (.inl (walkCellState 0 (x,q))) z /
        (ε : ℂ)‖ ∂positiveObservedLaw b d p rate rank) ≤
      (ENNReal.ofReal ε)⁻¹ * ((Fintype.card (WalkCellPort d B) : ℝ≥0∞) * ENNReal.ofReal (rate : ℝ)) := by
  let μ := positiveObservedLaw b d p rate rank
  let W (z : RootedSignedSample b d) := ∑' r : Site d,
    positiveObservedSinkCount (B := B) L M K slope 0 r z
  have hW : Measurable W := by
    apply Measurable.tsum
    intro r
    apply Finset.measurable_sum
    intro a _
    apply Finset.measurable_sum
    intro t _
    exact measurable_const.ite (measurableSet_positiveObservedSinkJoin (B := B)
      L M K slope (walkCellState 0 a) (walkCellState r t)) measurable_const
  refine (lintegral_mono (g := fun z => (ENNReal.ofReal ε)⁻¹ * W z) ?_).trans ?_
  · intro z
    let A := reportedWalkChart (positiveObservedReport (B := B) L M K slope z)
    have hs (x : AmbientCell d B) : ENNReal.ofReal ‖∑ q : Port d,
        positiveObservedGradient (B := B) L M K slope f (.inl (walkCellState 0 (x,q))) z /
          (ε : ℂ)‖ ≤ (ENNReal.ofReal ε)⁻¹ * ∑ q : Port d,
        if q ∈ A.outgoing (walkCellSite B 0 x) then
          (A.jumpEnd (walkCellState 0 (x,q))).elim (fun _ => 0) (fun _ => 1) else 0 := by
      let y := walkCellSite B 0 x
      change ENNReal.ofReal ‖∑ q : Port d, positiveObservedGradient (B := B)
        L M K slope f (.inl (y,q)) z / (ε : ℂ)‖ ≤ _
      rw [← Finset.sum_div,norm_div,Complex.norm_real,Real.norm_of_nonneg hε.le]
      have hstar := positiveObservedGradient_star (B := B) L M K slope f zero_le_one hf y z
      change (∑ q : Port d, positiveObservedGradient (B := B) L M K slope f (.inl (y,q)) z) =
        -∑ q ∈ A.outgoing y, (A.jumpEnd (y,q)).elim (fun _ => 0) f at hstar
      rw [hstar,norm_neg,ENNReal.ofReal_div_of_pos hε,div_eq_mul_inv,mul_comm]
      refine mul_le_mul' le_rfl ?_
      rw [← Finset.sum_filter]
      have he : Finset.univ.filter (fun q : Port d => q ∈ A.outgoing y) = A.outgoing y := by simp
      rw [he]
      refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
      apply Finset.sum_le_sum
      intro q _
      change ENNReal.ofReal ‖(A.jumpEnd (y,q)).elim (fun _ => 0) f‖ ≤
        (A.jumpEnd (y,q)).elim (fun _ => 0) (fun _ => 1)
      cases A.jumpEnd (y,q) with
      | inl _ => simp
      | inr t => simpa using ENNReal.ofReal_le_ofReal (hf t)
    refine (Finset.sum_le_sum fun x _ => hs x).trans_eq ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [show W z = _ from positiveObservedSinkCount_eq_outgoing (B := B) L M K slope z,
      Fintype.sum_prod_type]
    rfl
  · rw [lintegral_const_mul _ hW]
    exact mul_le_mul' le_rfl (positiveObservedSinkCount_lintegral_le (B := B) L M K slope
      p rate hpos rank hr hb port)

end LorentzMirror.Homogenization
