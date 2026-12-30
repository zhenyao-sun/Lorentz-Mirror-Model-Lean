import LorentzMirror.Homogenization.PhysicalFluxCompactSupport
import LorentzMirror.Homogenization.PhysicalFluxSinkBudget

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- An outgoing core label is charged precisely when it hits a sink
in the observed chart. An outgoing cut half can be charged to its
own original cut. -/
def fluxGroundingDeparture (L M K h : ℝ) (rank : State d → ℕ)
    (a : PhysicalDart d) (z : RootedSignedSample b d) : Prop :=
  a.elim (fun q => ∃ t : State d, positiveObservedSinkJoin (B := B) L M K h q t
    (observePositiveSigns rank z)) (fun q => sampleCut z.1 (physicalBond q) = true)

theorem measurableSet_fluxGroundingDeparture (L M K h : ℝ) (rank : State d → ℕ)
    (a : PhysicalDart d) :
    MeasurableSet {z : RootedSignedSample b d | fluxGroundingDeparture (B := B) L M K h rank a z} := by
  cases a with
  | inl q =>
    rw [show {z : RootedSignedSample b d | fluxGroundingDeparture (B := B) L M K h rank (.inl q) z} =
      ⋃ t : State d, observePositiveSigns rank ⁻¹'
        {z | positiveObservedSinkJoin (B := B) L M K h q t z} from by
      ext z; simp [fluxGroundingDeparture]]
    exact MeasurableSet.iUnion fun t => measurable_observePositiveSigns rank
      (measurableSet_positiveObservedSinkJoin L M K h q t)
  | inr q =>
    exact ((measurable_pi_apply (physicalBond q)).comp
      (measurable_sampleCut.comp measurable_fst)) (measurableSet_singleton true)

/-- The charge is bounded by a fixed cell multiplicity times the
original Bernoulli intensity, uniformly in the departure label. -/
theorem fluxGroundingDeparture_mass_le (L M K h p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (a : PhysicalDart d) :
    rootedSignedLaw b d p rate {z | fluxGroundingDeparture (B := B) L M K h rank a z} ≤
      (1 + Fintype.card (WalkCellPort d B) : ℝ≥0∞) * ENNReal.ofReal (rate : ℝ) := by
  cases a with
  | inr q =>
    change rootedSignedLaw b d p rate {z | sampleCut z.1 (physicalBond q) = true} ≤ _
    rw [rootedSignedLaw_namedTerminal_mass,mul_comm]
    exact le_mul_of_one_le_right' (by simp)
  | inl q =>
    let μ := positiveObservedLaw b d p rate rank
    let S := {z : RootedSignedSample b d | ∃ t : State d, positiveObservedSinkJoin (B := B) L M K h q t z}
    have hS : MeasurableSet S := by
      rw [show S = ⋃ t : State d, {z | positiveObservedSinkJoin (B := B) L M K h q t z} from by
        ext z; simp [S]]
      exact MeasurableSet.iUnion fun t => measurableSet_positiveObservedSinkJoin L M K h q t
    have hm := (observePositiveSigns_preserves (b := b) p rate rank).measure_preimage hS.nullMeasurableSet
    change rootedSignedLaw b d p rate (observePositiveSigns rank ⁻¹' S) ≤ _
    rw [hm]
    have hI : (∫⁻ z, S.indicator (fun _ => (1 : ℝ≥0∞)) z ∂μ) = μ S := by
      rw [lintegral_indicator hS,lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    change μ S ≤ _
    rw [← hI]
    let Q := walkCellIndex B q.1
    refine ((lintegral_mono fun z => ?_).trans
      (positiveObservedSinkCount_lintegral_le_at (B := B) L M K h p rate hpos rank hr hb q.2 Q)).trans ?_
    · by_cases hz : z ∈ S
      · rw [Set.indicator_of_mem hz]
        obtain ⟨t,ht⟩ := hz
        let R := walkCellIndex B t.1
        let g (v w : WalkCellPort d B) : ℝ≥0∞ :=
          if positiveObservedSinkJoin (B := B) L M K h (walkCellState Q v) (walkCellState R w) z
          then 1 else 0
        have hg : g (walkStateCellPort B q) (walkStateCellPort B t) = 1 := by
          simp [g,Q,R,ht]
        have hone : (1 : ℝ≥0∞) ≤ positiveObservedSinkCount (B := B) L M K h Q R z := by
          change 1 ≤ ∑ v, ∑ w, g v w
          rw [← hg]
          exact (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (walkStateCellPort B t))).trans
            (Finset.single_le_sum (f := fun v => ∑ w, g v w) (fun _ _ => zero_le)
              (Finset.mem_univ (walkStateCellPort B q)))
        exact hone.trans (ENNReal.le_tsum (f := fun r : Site d => positiveObservedSinkCount (B := B)
          L M K h Q r z) R)
      · rw [Set.indicator_of_notMem hz]
        exact zero_le
    · gcongr
      exact le_add_of_nonneg_left zero_le

/-- Every actual arrow with a terminal head is included in the
departure charge, simultaneously on the original signed law. -/
theorem ae_rootedFlux_terminalHead_departure (L M K h p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ) (hb : 1 < b) (ref : Port d) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      ∀ (P : RootedFluxPairing (B := B) L M K h rank z)
        (e : RootedFluxArrow (B := B) L M K h rank z) (t : State d),
        P.inDart e = .inr t → fluxGroundingDeparture (B := B) L M K h rank e.val.val z := by
  have ho := observePositiveSigns_preserves (b := b) p rate rank
  filter_upwards [ho.quasiMeasurePreserving.ae
    (ae_positiveObservedReport_chart (B := B) L M K h p rate hpos rank hb ref),
    ae_positiveObservedChart_eq_rooted (B := B) L M K h p rate hb hpos rank] with z hz hc P e t ht
  cases he : e.val.val with
  | inl a =>
    refine ⟨t,?_⟩
    unfold positiveObservedSinkJoin
    rw [hz,hc]
    have ha := e.property
    rw [he] at ha
    have Hend := (P.inDart_eq_chartEnd e).symm.trans ht
    rw [he] at Hend
    exact ⟨ha,Hend⟩
  | inr a =>
    have ha := e.val.property
    rwa [he] at ha

/-- A head charge on a fixed arrival label is supported on the
original paired cut flag. -/
def fluxGroundingArrival (a : PhysicalDart d) (z : RootedSignedSample b d) : Prop :=
  a.elim (fun _ => False) (fun q => sampleCut z.1 (physicalBond q) = true)

theorem measurableSet_fluxGroundingArrival (a : PhysicalDart d) :
    MeasurableSet {z : RootedSignedSample b d | fluxGroundingArrival a z} := by
  cases a with
  | inl _ => exact MeasurableSet.empty
  | inr q =>
    exact ((measurable_pi_apply (physicalBond q)).comp
      (measurable_sampleCut.comp measurable_fst)) (measurableSet_singleton true)

theorem fluxGroundingArrival_mass_le (p : ℝ) (rate : I) (a : PhysicalDart d) :
    rootedSignedLaw b d p rate {z | fluxGroundingArrival a z} ≤ ENNReal.ofReal (rate : ℝ) := by
  cases a with
  | inl _ => exact le_of_eq_of_le measure_empty zero_le
  | inr q => exact (rootedSignedLaw_namedTerminal_mass p rate q).le

/-- The measurable charge for the actual head grounding, split
between the endpoint fibres of a fixed deterministic window. -/
noncomputable def testedFluxGroundingBudget (L M K h : ℝ) (rank : State d → ℕ)
    (D : Finset (PhysicalDart d)) (i : Fin d) (z : RootedSignedSample b d) : ℝ≥0∞ :=
  (∑ a ∈ D, {w | fluxGroundingDeparture (B := B) L M K h rank a w}.indicator
    (fun w => ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 1 w)) z) +
  ∑ a ∈ D, {w | fluxGroundingArrival a w}.indicator
    (fun w => ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := B) L M K h rank a i 1 w)) z

namespace RootedFluxPairing

variable {L M K h : ℝ} {rank : State d → ℕ} {z : RootedSignedSample b d}
variable (P : RootedFluxPairing (B := B) L M K h rank z)

/-- Sum the first-order displacement only on terminal heads,
preserving the exact endpoint allocation on the actual graph. -/
theorem testedArrows_grounding_le (W : Finset (Site d)) (i : Fin d)
    (hcharge : ∀ (e : RootedFluxArrow (B := B) L M K h rank z) (t : State d),
      P.inDart e = .inr t → fluxGroundingDeparture (B := B) L M K h rank e.val.val z) :
    (∑ e ∈ P.network.testedArrows (fluxVertexWindow W),
      (P.inDart e).elim (fun _ => 0) (fun _ => ENNReal.ofReal |P.displacement i e|)) ≤
      testedFluxGroundingBudget (B := B) L M K h rank (fluxDartWindow W) i z := by
  classical
  let S := fluxVertexWindow W
  let D := fluxDartWindow W
  let G := P.network
  let A := G.testedArrows S
  let F (e : RootedFluxArrow (B := B) L M K h rank z) :=
    (P.inDart e).elim (fun _ => 0) (fun _ => ENNReal.ofReal |P.displacement i e|)
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := A) (p := fun e => G.tail e ∈ S) F
  change (∑ e ∈ A, F e) ≤ _
  rw [← hsplit]
  unfold testedFluxGroundingBudget
  apply add_le_add
  · refine Finset.sum_le_sum_of_injOn (fun e => e.val.val)
      (Subtype.val_injective.comp Subtype.val_injective).injOn ?_ ?_ (fun _ _ _ => zero_le)
    · intro a ha
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
      exact mem_fluxDartWindow_of_vertex W _ (Finset.mem_filter.mp he).2
    · intro e _
      cases he : P.inDart e with
      | inl _ => simp [F,he]
      | inr t =>
        have hz : z ∈ {w | fluxGroundingDeparture (B := B) L M K h rank e.val.val w} := hcharge e t he
        rw [Set.indicator_of_mem hz,P.departureFluxSlotMoment_at_tail,pow_one]
        simp [F,he]
  · refine Finset.sum_le_sum_of_injOn P.inDart P.inDart_injective.injOn ?_ ?_ (fun _ _ _ => zero_le)
    · intro a ha
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
      have hmem := (G.mem_testedArrows S e).mp (Finset.mem_filter.mp he).1
      exact mem_fluxDartWindow_of_vertex W _ (hmem.resolve_right (Finset.mem_filter.mp he).2)
    · intro e _
      cases he : P.inDart e with
      | inl _ => simp [F,he]
      | inr t =>
        have hcut : sampleCut z.1 (physicalBond t) = true := by
          have hc := (P.pair e.val).property
          change rootedFluxDart (B := B) L M K h z (P.inDart e) at hc
          rwa [he] at hc
        have ht : z ∈ {w | fluxGroundingArrival (.inr t) w} := by
          simp [fluxGroundingArrival,he,hcut]
        have he' := rootedArrivalFluxSlotMoment_at_head P e i 1
        rw [he,pow_one] at he'
        rw [Set.indicator_of_mem ht,he']
        simp [F,he]

end RootedFluxPairing

/-- Annealed grounding loss at the actual original cut rate. The
quarter-power displacement and the three-quarter cut intensity
are kept throughout the compact sum. -/
theorem testedFluxGroundingBudget_lintegral_le (L M K h p : ℝ) (rank : State d → ℕ)
    (rate : I) (hpos : 0 < (rate : ℝ)) (hr : Function.Injective rank) (hb : 1 < b)
    (D : Finset (PhysicalDart d)) (i : Fin d) (A : ℝ≥0∞)
    (hA : ∀ a ∈ D,
      (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 4 z)
        ∂rootedSignedLaw b d p rate) ≤ A ∧
      (∫⁻ z, ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := B) L M K h rank a i 4 z)
        ∂rootedSignedLaw b d p rate) ≤ A) :
    (∫⁻ z, testedFluxGroundingBudget (B := B) L M K h rank D i z
      ∂rootedSignedLaw b d p rate) ≤
    2 * D.card * (A ^ (1/4 : ℝ) *
      (((1 + Fintype.card (WalkCellPort d B)) : ℝ≥0∞) * ENNReal.ofReal (rate : ℝ)) ^ (3/4 : ℝ)) := by
  classical
  let μ := rootedSignedLaw b d p rate
  let C := 1 + (Fintype.card (WalkCellPort d B) : ℝ≥0∞)
  let S a := {w : RootedSignedSample b d | fluxGroundingDeparture (B := B) L M K h rank a w}
  let T a := {w : RootedSignedSample b d | fluxGroundingArrival a w}
  let F a r := fun w : RootedSignedSample b d => ENNReal.ofReal (rootedInfiniteFluxSlotMoment
    (B := B) L M K h rank a i r w)
  let G a r := fun w : RootedSignedSample b d => ENNReal.ofReal (rootedArrivalFluxSlotMoment
    (B := B) L M K h rank a i r w)
  have hF a r : Measurable (F a r) :=
    (measurable_rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i r).ennreal_ofReal
  have hG a r : Measurable (G a r) :=
    (measurable_rootedArrivalFluxSlotMoment (B := B) L M K h rank a i r).ennreal_ofReal
  have hS a : MeasurableSet (S a) := measurableSet_fluxGroundingDeparture L M K h rank a
  have hT a : MeasurableSet (T a) := measurableSet_fluxGroundingArrival a
  have hFp a w : F a 1 w ^ (4 : ℕ) = F a 4 w := by
    unfold F rootedInfiniteFluxSlotMoment
    split
    · rw [pow_one,ENNReal.ofReal_pow (abs_nonneg _)]
    · simp
  have hGp a w : G a 1 w ^ (4 : ℕ) = G a 4 w := by
    unfold G rootedArrivalFluxSlotMoment
    split
    · rw [pow_one,ENNReal.ofReal_pow (abs_nonneg _)]
    · simp
  have hdom a : μ (T a) ≤ C * ENNReal.ofReal (rate : ℝ) :=
    (fluxGroundingArrival_mass_le p rate a).trans (by simp [C,add_mul])
  let K₀ := A ^ (1/4 : ℝ) * (C * ENNReal.ofReal (rate : ℝ)) ^ (3/4 : ℝ)
  have hdep (a : PhysicalDart d) (ha : a ∈ D) :
      (∫⁻ z, (S a).indicator (F a 1) z ∂μ) ≤ K₀ := by
    rw [lintegral_indicator (hS a)]
    refine (flux_restricted_displacement_lintegral_le μ (S a) (hS a) (F a 1) (hF a 1).aemeasurable).trans ?_
    simp only [hFp,K₀]
    exact mul_le_mul' (ENNReal.rpow_le_rpow (hA a ha).1 (by norm_num))
      (ENNReal.rpow_le_rpow (fluxGroundingDeparture_mass_le L M K h p rate hpos rank hr hb a)
        (by norm_num))
  have harr (a : PhysicalDart d) (ha : a ∈ D) :
      (∫⁻ z, (T a).indicator (G a 1) z ∂μ) ≤ K₀ := by
    rw [lintegral_indicator (hT a)]
    refine (flux_restricted_displacement_lintegral_le μ (T a) (hT a) (G a 1) (hG a 1).aemeasurable).trans ?_
    simp only [hGp,K₀]
    exact mul_le_mul' (ENNReal.rpow_le_rpow (hA a ha).2 (by norm_num))
      (ENNReal.rpow_le_rpow (hdom a) (by norm_num))
  have hSF a : Measurable ((S a).indicator (F a 1)) := (hF a 1).indicator (hS a)
  have hTG a : Measurable ((T a).indicator (G a 1)) := (hG a 1).indicator (hT a)
  change (∫⁻ z, (∑ a ∈ D, (S a).indicator (F a 1) z) + ∑ a ∈ D, (T a).indicator (G a 1) z ∂μ) ≤
    2 * D.card * K₀
  rw [lintegral_add_left (Finset.measurable_sum _ fun a _ => hSF a),
    lintegral_finsetSum _ (fun a _ => hSF a),lintegral_finsetSum _ (fun a _ => hTG a)]
  exact (add_le_add (Finset.sum_le_sum hdep) (Finset.sum_le_sum harr)).trans_eq (by
    simp only [Finset.sum_const,nsmul_eq_mul,two_mul,add_mul])

/-- The true terminal grounding loss vanishes at order √ε after
the first-order Taylor and tested-flux normalization. -/
theorem scaledFluxCompactGroundingBudget (L M K h p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (rate : I) {ε : ℝ} (hε : 0 < ε)
    (hrate : (rate : ℝ) = ε^2) (hd : 2 ≤ d)
    (W : Finset (Site d)) (V : ℝ≥0∞)
    (hW : ((fluxDartWindow W).card : ℝ≥0∞) * (ENNReal.ofReal ε)^d ≤ V)
    (i : Fin d) (A : ℝ≥0∞)
    (hA : ∀ a : PhysicalDart d,
      (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 4 z)
        ∂rootedSignedLaw b d p rate) ≤ A ∧
      (∫⁻ z, ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := B) L M K h rank a i 4 z)
        ∂rootedSignedLaw b d p rate) ≤ A) :
    ENNReal.ofReal (ε^(d-2)*ε) *
      (∫⁻ z, testedFluxGroundingBudget (B := B) L M K h rank (fluxDartWindow W) i z
        ∂rootedSignedLaw b d p rate) ≤
    (ENNReal.ofReal ε) ^ (1/2 : ℝ) * (2 * V * (A ^ (1/4 : ℝ) *
      (1 + Fintype.card (WalkCellPort d B) : ℝ≥0∞) ^ (3/4 : ℝ))) := by
  let δ := ENNReal.ofReal ε
  let C := 1 + (Fintype.card (WalkCellPort d B) : ℝ≥0∞)
  have hpos : 0 < (rate : ℝ) := by rw [hrate]; positivity
  have he : δ^(d-2) * δ * δ = δ^d := by
    rw [← pow_succ,← pow_succ,show d-2+1+1 = d by omega]
  have hp : (δ^(2 : ℕ)) ^ (3/4 : ℝ) = δ * δ ^ (1/2 : ℝ) := by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num,
      ENNReal.rpow_add_of_nonneg 1 (1/2) (by norm_num) (by norm_num),ENNReal.rpow_one]
  calc
    _ ≤ ENNReal.ofReal (ε^(d-2)*ε) * (2 * (fluxDartWindow W).card *
        (A ^ (1/4 : ℝ) * (C * ENNReal.ofReal (rate : ℝ)) ^ (3/4 : ℝ))) := by
      gcongr
      exact testedFluxGroundingBudget_lintegral_le L M K h p rank rate hpos hr hb
        (fluxDartWindow W) i A (fun a _ => hA a)
    _ = δ^(1/2 : ℝ) * (2 * ((fluxDartWindow W).card * δ^d) *
        (A ^ (1/4 : ℝ) * C ^ (3/4 : ℝ))) := by
      rw [hrate,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow hε.le,
        ENNReal.ofReal_pow hε.le,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      change (δ^(d-2) * δ) * (2 * (fluxDartWindow W).card *
        (A ^ (1/4 : ℝ) * (C ^ (3/4 : ℝ) * (δ^2) ^ (3/4 : ℝ)))) = _
      rw [hp,← he]
      ac_rfl
    _ ≤ _ := by gcongr

end LorentzMirror.Homogenization
