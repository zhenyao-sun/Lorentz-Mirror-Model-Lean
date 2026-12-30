import LorentzMirror.Homogenization.ZeroWalkCellCoordinates
import LorentzMirror.Homogenization.ZeroObservedBalance
import LorentzMirror.Homogenization.ZeroCurrentTranslation
import LorentzMirror.Homogenization.MassTransport

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

abbrev WalkCellPort (d B : ℕ) := AmbientCell d B × Port d

def walkCellState (q : Site d) (a : WalkCellPort d B) : State d :=
  (walkCellSite B q a.1,a.2)

theorem walkCellState_shift (q r : Site d) (a : WalkCellPort d B) :
    shiftState (cellOffset B q) (walkCellState r a) = walkCellState (q+r) a := by
  exact Prod.ext (walkCellSite_translate q r a.1) rfl

def walkStateCellPort (B : ℕ) [NeZero B] (a : State d) : WalkCellPort d B :=
  (walkWithinCell B a.1,a.2)

@[simp] theorem walkStateCellPort_cellState (q : Site d) (a : WalkCellPort d B) :
    walkStateCellPort B (walkCellState q a) = a := by
  cases a
  simp [walkStateCellPort,walkCellState]

@[simp] theorem walkCellState_reconstruct (a : State d) :
    walkCellState (walkCellIndex B a.1) (walkStateCellPort B a) = a := by
  cases a
  simp [walkCellState,walkStateCellPort]

/-- Actual port is a departure in the realized orientation. -/
def zeroOutgoing (L M K slope : ℝ) (a : State d) (z : RootedZeroSignedSample b d) : Prop :=
  a.2 ∈ zeroCurrentPorts (fun y => (z.1.2 y).2) (zeroSampleCore (B := B) L M K slope z.1) a.1 ∧
    z.2 a = true

/-- Actual port is an arrival in the realized orientation. -/
def zeroIncoming (L M K slope : ℝ) (a : State d) (z : RootedZeroSignedSample b d) : Prop :=
  a.2 ∈ zeroCurrentPorts (fun y => (z.1.2 y).2) (zeroSampleCore (B := B) L M K slope z.1) a.1 ∧
    z.2 a = false

def zeroOrientedJoin (L M K slope : ℝ) (a t : State d) (z : RootedZeroSignedSample b d) : Prop :=
  zeroOutgoing (B := B) L M K slope a z ∧
    observedZeroEndpoint (B := B) L M K slope a z = some (.inl t)

local instance walkTransportDartMeasurable : MeasurableSpace (Option (PhysicalDart d)) := ⊤
local instance walkTransportDartSingleton : MeasurableSingletonClass (Option (PhysicalDart d)) := ⟨fun _ => trivial⟩

theorem measurableSet_zeroOrientedJoin (L M K slope : ℝ) (a t : State d) :
    MeasurableSet {z : RootedZeroSignedSample b d | zeroOrientedJoin (B := B) L M K slope a t z} :=
  ((measurableSet_zeroStarMem (B := B) L M K slope a).inter
      (measurableSet_eq_fun ((measurable_pi_apply a).comp measurable_snd) measurable_const)).inter
    (measurableSet_eq_fun (measurable_observedZeroEndpoint (B := B) L M K slope a) measurable_const)

theorem zeroObservedLaw_geometry_preserves (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) :
    MeasurePreserving (Prod.fst : RootedZeroSignedSample b d → RootedZeroCutSample b d)
      (zeroObservedLaw b d p rank) ((gridDigitLaw b d).prod (markedEnvironmentLaw d p)) := by
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  refine ⟨measurable_fst,?_⟩
  rw [zeroObservedLaw,Measure.map_map measurable_fst (measurable_observeZeroSigns rank hr)]
  exact (measurePreserving_fst (μ := (gridDigitLaw b d).prod (markedEnvironmentLaw d p))
    (ν := commonSignLaw d)).map_eq

theorem ae_zeroOrientedJoin_cellTranslate (L M K slope : ℝ)
    (p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b) :
    ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ q a t,
      zeroOrientedJoin (B := B) L M K slope a t (shiftZeroObserved (B := B) q z) ↔
        zeroOrientedJoin (B := B) L M K slope (shiftState (cellOffset B q) a)
          (shiftState (cellOffset B q) t) z := by
  filter_upwards [(zeroObservedLaw_geometry_preserves (b := b) p rank hr).quasiMeasurePreserving.ae
    (ae_zeroSampleCore_translate (B := B) L M K slope p hb)] with z hz
  intro q a t
  let x := cellOffset B q
  let ω : Environment d := fun y => (z.1.2 y).2
  let K₀ := zeroSampleCore (B := B) L M K slope z.1
  have hcore : zeroSampleCore (B := B) L M K slope (translateZeroGeometry (B := B) q z.1) =
      (x + ·) ⁻¹' K₀ := Set.ext (hz q)
  have hp : zeroCurrentPorts (translate x ω)
      (zeroSampleCore (B := B) L M K slope (translateZeroGeometry (B := B) q z.1)) a.1 =
      zeroCurrentPorts ω K₀ (x+a.1) := by
    rw [hcore,zeroCurrentPorts_cellTranslate]
  have he : observedZeroEndpoint (B := B) L M K slope (shiftState x a) z =
      (observedZeroEndpoint (B := B) L M K slope a (shiftZeroObserved (B := B) q z)).map
        (shiftDart x) := by
    unfold observedZeroEndpoint
    change zeroCurrentEndpoint ω K₀ (shiftState x a) =
      (zeroCurrentEndpoint (translate x ω)
        (zeroSampleCore (B := B) L M K slope (translateZeroGeometry (B := B) q z.1)) a).map
        (shiftDart x)
    rw [hcore,zeroCurrentEndpoint_cellTranslate]
  change (a.2 ∈ zeroCurrentPorts (translate x ω) _ a.1 ∧ z.2 (shiftState x a) = true) ∧ _ ↔ _
  unfold zeroOrientedJoin zeroOutgoing
  change (a.2 ∈ zeroCurrentPorts (translate x ω)
      (zeroSampleCore (B := B) L M K slope (translateZeroGeometry (B := B) q z.1)) a.1 ∧
        z.2 (shiftState x a) = true) ∧
      observedZeroEndpoint (B := B) L M K slope a (shiftZeroObserved (B := B) q z) = some (.inl t) ↔
    (a.2 ∈ zeroCurrentPorts ω K₀ (x+a.1) ∧ z.2 (shiftState x a) = true) ∧
      observedZeroEndpoint (B := B) L M K slope (shiftState x a) z = some (.inl (shiftState x t))
  rw [hp,he]
  apply and_congr_right fun _ => ?_
  cases h : observedZeroEndpoint (B := B) L M K slope a (shiftZeroObserved (B := B) q z) with
  | none => simp
  | some e =>
    have heq : shiftDart x e = shiftDart x (.inl t) ↔ e = .inl t :=
      (shiftDart_injective x).eq_iff
    simp only [Option.map_some,Option.some.injEq]
    change (e = .inl t) ↔ shiftDart x e = shiftDart x (.inl t)
    exact heq.symm

theorem ae_zeroOrientedJoin_reverse (L M K slope : ℝ)
    (p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0) :
    ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ a t,
      zeroOrientedJoin (B := B) L M K slope a t z ↔
        zeroIncoming (B := B) L M K slope t z ∧
          observedZeroEndpoint (B := B) L M K slope t z = some (.inl a) := by
  filter_upwards [ae_zeroObservedEnd_reciprocal (B := B) L M K slope rank hr p hb hmiss] with z hz
  intro a t
  constructor
  · rintro ⟨⟨ha,hs⟩,he⟩
    obtain ⟨u,hu,hU,hback,hd⟩ := hz a ha
    have hEq : u = t := Sum.inl.inj (Option.some.inj (hU.symm.trans he))
    subst u
    exact ⟨⟨hu,by simp [hd,hs]⟩,hback⟩
  · rintro ⟨⟨ht,hs⟩,he⟩
    obtain ⟨u,hu,hU,hback,hd⟩ := hz t ht
    have hEq : u = a := Sum.inl.inj (Option.some.inj (hU.symm.trans he))
    subst u
    exact ⟨⟨hu,by simp [hd,hs]⟩,hback⟩

/-- Annealed mass carried by actual oriented arrows from one
physical cell to another, tested at the recentered head site. -/
noncomputable def zeroWalkCellTransport (L M K slope : ℝ)
    (test : RootedZeroSignedSample b d → AmbientCell d B → ℝ≥0∞)
    (q r : Site d) (z : RootedZeroSignedSample b d) : ℝ≥0∞ :=
  ∑ a : WalkCellPort d B, ∑ t : WalkCellPort d B,
    if zeroOrientedJoin (B := B) L M K slope (walkCellState q a) (walkCellState r t) z
    then test (shiftZeroObserved (B := B) r z) t.1 else 0

/-- The per-cell expected arrow mass is independent of whether the
actual arrows are allocated to their tail or their head. Tests may
depend on the entire recentered signed network and head location. -/
theorem zeroWalkCellTransport_mass (L M K slope : ℝ)
    (p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (test : RootedZeroSignedSample b d → AmbientCell d B → ℝ≥0∞)
    (htest : ∀ t, Measurable (fun z => test z t)) :
    (∫⁻ z, ∑' r : Site d, zeroWalkCellTransport L M K slope test 0 r z
        ∂zeroObservedLaw b d p rank) =
      ∫⁻ z, ∑' q : Site d, zeroWalkCellTransport L M K slope test q 0 z
        ∂zeroObservedLaw b d p rank := by
  let F := zeroWalkCellTransport L M K slope test
  let ν := zeroObservedLaw b d p rank
  have hm q r : Measurable (F q r) := by
    exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun t _ =>
      ((htest t.1).comp (shiftZeroObserved_preserves p r rank hr).measurable).ite
        (measurableSet_zeroOrientedJoin _ _ _ _ _ _) measurable_const
  have hcov (q r s : Site d) : ∀ᵐ z ∂ν, F q r (shiftZeroObserved (B := B) s z) = F (s+q) (s+r) z := by
    filter_upwards [ae_zeroOrientedJoin_cellTranslate (B := B) L M K slope p rank hr hb] with z hz
    unfold F zeroWalkCellTransport
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro t _
    rw [shiftZeroObserved_add]
    have he := hz s (walkCellState q a) (walkCellState r t)
    rw [walkCellState_shift,walkCellState_shift] at he
    simp only [he]
  change (∫⁻ z, ∑' r : Site d, F 0 r z ∂ν) = ∫⁻ z, ∑' q : Site d, F q 0 z ∂ν
  rw [lintegral_tsum (fun r => (hm 0 r).aemeasurable),lintegral_tsum (fun q => (hm q 0).aemeasurable)]
  calc
    _ = ∑' r : Site d, ∫⁻ z, F (-r) 0 z ∂ν := by
      congr 1
      funext r
      rw [← (shiftZeroObserved_preserves (B := B) p (-r) rank hr).lintegral_comp (hm 0 r)]
      apply lintegral_congr_ae
      change ∀ᵐ z ∂ν, F 0 r (shiftZeroObserved (B := B) (-r) z) = F (-r) 0 z
      simpa only [add_zero,neg_add_cancel] using hcov 0 r (-r)
    _ = _ := (Equiv.neg (Site d)).tsum_eq (fun q => ∫⁻ z, F q 0 z ∂ν)


private theorem walkCellState_eq_indexes (q : Site d) (a : WalkCellPort d B) (t : State d)
    (h : walkCellState q a = t) :
    q = walkCellIndex B t.1 ∧ a = walkStateCellPort B t := by
  constructor
  · simpa only [walkCellState,walkCellIndex_site] using
      congrArg (fun s : State d => walkCellIndex B s.1) h
  · simpa only [walkStateCellPort_cellState] using congrArg (walkStateCellPort B) h

theorem tsum_walkCellState_indicator (t : State d)
    (f : Site d → WalkCellPort d B → ℝ≥0∞) :
    (∑' q : Site d, ∑ a : WalkCellPort d B,
        if walkCellState q a = t then f q a else 0) =
      f (walkCellIndex B t.1) (walkStateCellPort B t) := by
  classical
  rw [tsum_eq_single (walkCellIndex B t.1)]
  · rw [Finset.sum_eq_single (walkStateCellPort B t)]
    · rw [if_pos (walkCellState_reconstruct t)]
    · intro a _ ha
      exact ite_eq_right (fun h => ha (walkCellState_eq_indexes _ _ _ h).2)
    · simp
  · intro q hq
    apply Finset.sum_eq_zero
    intro a _
    exact ite_eq_right (fun h => hq (walkCellState_eq_indexes _ _ _ h).1)

noncomputable def zeroWalkHeadSum (L M K slope : ℝ)
    (test : RootedZeroSignedSample b d → AmbientCell d B → ℝ≥0∞)
    (z : RootedZeroSignedSample b d) : ℝ≥0∞ :=
  ∑ a : WalkCellPort d B,
    if zeroOutgoing (B := B) L M K slope (walkCellState 0 a) z then
      match observedZeroEndpoint (B := B) L M K slope (walkCellState 0 a) z with
      | some (.inl t) => test (shiftZeroObserved (B := B) (walkCellIndex B t.1) z)
          (walkWithinCell B t.1)
      | _ => 0
    else 0

noncomputable def zeroWalkDegree (L M K slope : ℝ) (t : AmbientCell d B)
    (z : RootedZeroSignedSample b d) : ℕ :=
  (Finset.univ.filter fun q : Port d =>
    zeroOutgoing (B := B) L M K slope (walkCellState 0 (t,q)) z).card

/-- The degree-weighted original observed law is invariant for one
actual outgoing step followed by recentering at the head cell. This
is the unnormalized identity, so empty cells require no division. -/
theorem zeroWalk_degree_stationary (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (test : RootedZeroSignedSample b d → AmbientCell d B → ℝ≥0∞)
    (htest : ∀ t, Measurable (fun z => test z t)) :
    (∫⁻ z, zeroWalkHeadSum L M K slope test z ∂zeroObservedLaw b d p rank) =
      ∫⁻ z, ∑ t : AmbientCell d B, (zeroWalkDegree L M K slope t z : ℝ≥0∞) * test z t
        ∂zeroObservedLaw b d p rank := by
  let ν := zeroObservedLaw b d p rank
  let F := zeroWalkCellTransport L M K slope test
  have hEnd := ae_zeroObservedEnd_reciprocal (B := B) L M K slope rank hr p hb hmiss
  have hRev := ae_zeroOrientedJoin_reverse (B := B) L M K slope p rank hr hb hmiss
  have hOut : ∀ᵐ z ∂ν, (∑' r : Site d, F 0 r z) = zeroWalkHeadSum L M K slope test z := by
    filter_upwards [hEnd] with z hEnds
    unfold F zeroWalkCellTransport zeroWalkHeadSum
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    apply Finset.sum_congr rfl
    intro a _
    let a₀ := walkCellState 0 a
    by_cases ha : zeroOutgoing (B := B) L M K slope a₀ z
    · obtain ⟨u,_,he,_,_⟩ := hEnds a₀ ha.1
      dsimp only [a₀] at ha he
      simp only [zeroOrientedJoin,ha,true_and,he,Option.some.injEq,Sum.inl.injEq,ite_true]
      have heq : (fun r : Site d => ∑ t : WalkCellPort d B,
          if u = walkCellState r t then test (shiftZeroObserved (B := B) r z) t.1 else 0) =
          fun r => ∑ t : WalkCellPort d B,
            if walkCellState r t = u then test (shiftZeroObserved (B := B) r z) t.1 else 0 := by
        funext r
        simp only [eq_comm]
      rw [heq,tsum_walkCellState_indicator]
      rfl
    · simp [zeroOrientedJoin,show ¬zeroOutgoing (B := B) L M K slope (walkCellState 0 a) z from ha]
  have hIn : ∀ᵐ z ∂ν, (∑' q : Site d, F q 0 z) =
      ∑ a : WalkCellPort d B, if zeroIncoming (B := B) L M K slope (walkCellState 0 a) z
        then test z a.1 else 0 := by
    filter_upwards [hEnd,hRev] with z hEnds hR
    unfold F zeroWalkCellTransport
    simp only [shiftZeroObserved_zero]
    have hswap (q : Site d) :
        (∑ a : WalkCellPort d B, ∑ t : WalkCellPort d B,
          if zeroOrientedJoin (B := B) L M K slope (walkCellState q a) (walkCellState 0 t) z
          then test z t.1 else 0) =
        ∑ t : WalkCellPort d B, ∑ a : WalkCellPort d B,
          if zeroOrientedJoin (B := B) L M K slope (walkCellState q a) (walkCellState 0 t) z
          then test z t.1 else 0 := Finset.sum_comm
    simp_rw [hswap]
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    apply Finset.sum_congr rfl
    intro t _
    let t₀ := walkCellState 0 t
    by_cases ht : zeroIncoming (B := B) L M K slope t₀ z
    · obtain ⟨u,_,he,_,_⟩ := hEnds t₀ ht.1
      dsimp only [t₀] at ht he
      simp only [hR,ht,true_and,he,Option.some.injEq,Sum.inl.injEq,ite_true]
      have heq : (fun q : Site d => ∑ a : WalkCellPort d B,
          if u = walkCellState q a then test z t.1 else 0) =
          fun q => ∑ a : WalkCellPort d B, if walkCellState q a = u then test z t.1 else 0 := by
        funext q
        simp only [eq_comm]
      rw [heq,tsum_walkCellState_indicator]
    · simp [hR,show ¬zeroIncoming (B := B) L M K slope (walkCellState 0 t) z from ht]
  calc
    _ = ∫⁻ z, ∑' r : Site d, F 0 r z ∂ν := (lintegral_congr_ae hOut).symm
    _ = ∫⁻ z, ∑' q : Site d, F q 0 z ∂ν :=
      zeroWalkCellTransport_mass L M K slope p rank hr hb test htest
    _ = ∫⁻ z, ∑ t : AmbientCell d B, (zeroWalkDegree L M K slope t z : ℝ≥0∞) * test z t ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hIn,ae_zeroObservedStar_balance (B := B) L M K slope rank hr p] with z hz hbal
      rw [hz,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.sum_filter]
      change (∑ _ ∈ Finset.univ.filter (fun a : Port d =>
        zeroIncoming (B := B) L M K slope (walkCellState 0 (t,a)) z), test z t) = _
      rw [Finset.sum_const,nsmul_eq_mul]
      have hc : ((Finset.univ.filter fun q : Port d =>
            zeroIncoming (B := B) L M K slope (walkCellState 0 (t,q)) z).card : ℕ) =
              zeroWalkDegree L M K slope t z := by
        let x := walkCellSite B 0 t
        let star := zeroCurrentPorts (fun y => (z.1.2 y).2)
          (zeroSampleCore (B := B) L M K slope z.1) x
        have hp (q : Port d) : q ∈ star ↔ x ∈ zeroSampleCore (B := B) L M K slope z.1 ∧
            Nonreturning (fun y => (z.1.2 y).2) (x,q) := by
          change q ∈ (Finset.univ : Finset (Port d)).filter _ ↔ _
          exact ⟨fun h => (Finset.mem_filter.mp h).2,
            fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
        calc
          _ = (star.filter (fun q => z.2 (x,q) = false)).card := by
            apply congrArg Finset.card
            unfold star zeroCurrentPorts
            rw [Finset.filter_filter]
            exact Finset.filter_congr (fun q _ => and_congr (hp q) Iff.rfl)
          _ = (star.filter (fun q => z.2 (x,q) = true)).card := (hbal x).symm
          _ = _ := by
            apply congrArg Finset.card
            unfold star zeroCurrentPorts
            rw [Finset.filter_filter]
            exact Finset.filter_congr (fun q _ => and_congr (hp q).symm Iff.rfl)
      rw [hc]


abbrev ZeroWalkView (b d B : ℕ) := RootedZeroSignedSample b d × AmbientCell d B

/-- The two recentered physical views, both named ports, and the
head cell minus the tail cell. Parallel routes retain distinct labels. -/
abbrev ZeroWalkLabelledEdge (b d B : ℕ) :=
  ZeroWalkView b d B × ZeroWalkView b d B × Port d × Port d × Site d

noncomputable def zeroWalkLabelledForwardTest (L M K slope : ℝ)
    (test : ZeroWalkLabelledEdge b d B → ℝ≥0∞)
    (z : RootedZeroSignedSample b d) : ℝ≥0∞ :=
  ∑ a : WalkCellPort d B,
    if zeroOutgoing (B := B) L M K slope (walkCellState 0 a) z then
      match observedZeroEndpoint (B := B) L M K slope (walkCellState 0 a) z with
      | some (.inl t) => test ((z,a.1),(shiftZeroObserved (B := B) (walkCellIndex B t.1) z,
          walkWithinCell B t.1),a.2,t.2,walkCellIndex B t.1)
      | _ => 0
    else 0

noncomputable def zeroWalkLabelledBackwardTest (L M K slope : ℝ)
    (test : ZeroWalkLabelledEdge b d B → ℝ≥0∞)
    (z : RootedZeroSignedSample b d) : ℝ≥0∞ :=
  ∑ t : WalkCellPort d B,
    if zeroIncoming (B := B) L M K slope (walkCellState 0 t) z then
      match observedZeroEndpoint (B := B) L M K slope (walkCellState 0 t) z with
      | some (.inl a) => test ((shiftZeroObserved (B := B) (walkCellIndex B a.1) z,
          walkWithinCell B a.1),(z,t.1),a.2,t.2,-walkCellIndex B a.1)
      | _ => 0
    else 0

/-- Exact annealed two-root reversal of the uncut auxiliary walk.
The unnormalized tail sum gives uniform outgoing port weights after
division by the local degree. The same ordered pair of recentered
views on the head side gives uniform incoming port weights. -/
theorem zeroWalk_labelled_forward_backward_pair (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (test : ZeroWalkLabelledEdge b d B → ℝ≥0∞)
    (htest : Measurable test) :
    (∫⁻ z, zeroWalkLabelledForwardTest L M K slope test z ∂zeroObservedLaw b d p rank) =
      ∫⁻ z, zeroWalkLabelledBackwardTest L M K slope test z ∂zeroObservedLaw b d p rank := by
  let ν := zeroObservedLaw b d p rank
  let sh := shiftZeroObserved (B := B) (b := b) (d := d)
  let F (q r : Site d) (z : RootedZeroSignedSample b d) :=
    ∑ a : WalkCellPort d B, ∑ t : WalkCellPort d B,
      if zeroOrientedJoin (B := B) L M K slope (walkCellState q a) (walkCellState r t) z
      then test ((sh q z,a.1),(sh r z,t.1),a.2,t.2,r - q) else 0
  have hm q r : Measurable (F q r) := by
    apply Finset.measurable_sum
    intro a _
    apply Finset.measurable_sum
    intro t _
    apply Measurable.ite (measurableSet_zeroOrientedJoin L M K slope _ _) _ measurable_const
    exact htest.comp (((shiftZeroObserved_preserves p q rank hr).measurable.prodMk measurable_const).prodMk
      (((shiftZeroObserved_preserves p r rank hr).measurable.prodMk measurable_const).prodMk
        measurable_const))
  have hcov (q r s : Site d) : ∀ᵐ z ∂ν, F q r (sh s z) = F (s+q) (s+r) z := by
    filter_upwards [ae_zeroOrientedJoin_cellTranslate (B := B) L M K slope p rank hr hb] with z hz
    unfold F
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro t _
    have he := hz s (walkCellState q a) (walkCellState r t)
    rw [walkCellState_shift,walkCellState_shift] at he
    simp only [sh,he,shiftZeroObserved_add,add_sub_add_left_eq_sub]
  have htransport : (∫⁻ z, ∑' r : Site d, F 0 r z ∂ν) =
      ∫⁻ z, ∑' q : Site d, F q 0 z ∂ν := by
    rw [lintegral_tsum (fun r => (hm 0 r).aemeasurable),lintegral_tsum (fun q => (hm q 0).aemeasurable)]
    calc
      _ = ∑' r : Site d, ∫⁻ z, F (-r) 0 z ∂ν := by
        congr 1
        funext r
        rw [← (shiftZeroObserved_preserves (B := B) p (-r) rank hr).lintegral_comp (hm 0 r)]
        apply lintegral_congr_ae
        change ∀ᵐ z ∂ν, F 0 r (sh (-r) z) = F (-r) 0 z
        simpa only [add_zero,neg_add_cancel] using hcov 0 r (-r)
      _ = _ := (Equiv.neg (Site d)).tsum_eq (fun q => ∫⁻ z, F q 0 z ∂ν)
  have hEnd := ae_zeroObservedEnd_reciprocal (B := B) L M K slope rank hr p hb hmiss
  have hRev := ae_zeroOrientedJoin_reverse (B := B) L M K slope p rank hr hb hmiss
  have hOut : ∀ᵐ z ∂ν, (∑' r : Site d, F 0 r z) = zeroWalkLabelledForwardTest L M K slope test z := by
    filter_upwards [hEnd] with z hEnds
    unfold F zeroWalkLabelledForwardTest
    simp only [sh,shiftZeroObserved_zero,sub_zero]
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : zeroOutgoing (B := B) L M K slope (walkCellState 0 a) z
    · obtain ⟨u,_,he,_,_⟩ := hEnds (walkCellState 0 a) ha.1
      simp only [zeroOrientedJoin,ha,true_and,he,Option.some.injEq,Sum.inl.injEq,ite_true]
      have heq : (fun r : Site d => ∑ t : WalkCellPort d B,
          if u = walkCellState r t then test ((z,a.1),(sh r z,t.1),a.2,t.2,r) else 0) =
          fun r => ∑ t : WalkCellPort d B,
            if walkCellState r t = u then test ((z,a.1),(sh r z,t.1),a.2,t.2,r) else 0 := by
        funext r
        simp only [eq_comm]
      rw [heq,tsum_walkCellState_indicator]
      rfl
    · simp [zeroOrientedJoin,ha]
  have hIn : ∀ᵐ z ∂ν, (∑' q : Site d, F q 0 z) = zeroWalkLabelledBackwardTest L M K slope test z := by
    filter_upwards [hEnd,hRev] with z hEnds hR
    unfold F zeroWalkLabelledBackwardTest
    have hsh0 : sh 0 z = z := shiftZeroObserved_zero z
    simp only [hsh0,zero_sub]
    have hswap (q : Site d) :
        (∑ a : WalkCellPort d B, ∑ t : WalkCellPort d B,
          if zeroOrientedJoin (B := B) L M K slope (walkCellState q a) (walkCellState 0 t) z
          then test ((sh q z,a.1),(z,t.1),a.2,t.2,-q) else 0) =
        ∑ t : WalkCellPort d B, ∑ a : WalkCellPort d B,
          if zeroOrientedJoin (B := B) L M K slope (walkCellState q a) (walkCellState 0 t) z
          then test ((sh q z,a.1),(z,t.1),a.2,t.2,-q) else 0 := Finset.sum_comm
    simp_rw [hswap]
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : zeroIncoming (B := B) L M K slope (walkCellState 0 t) z
    · obtain ⟨u,_,he,_,_⟩ := hEnds (walkCellState 0 t) ht.1
      simp only [hR,ht,true_and,he,Option.some.injEq,Sum.inl.injEq,ite_true]
      have heq : (fun q : Site d => ∑ a : WalkCellPort d B,
          if u = walkCellState q a then test ((sh q z,a.1),(z,t.1),a.2,t.2,-q) else 0) =
          fun q => ∑ a : WalkCellPort d B,
            if walkCellState q a = u then test ((sh q z,a.1),(z,t.1),a.2,t.2,-q) else 0 := by
        funext q
        simp only [eq_comm]
      rw [heq,tsum_walkCellState_indicator]
      rfl
    · simp [hR,ht]
  exact (lintegral_congr_ae hOut).symm.trans (htransport.trans (lintegral_congr_ae hIn))


noncomputable def zeroWalkForwardTest (L M K slope : ℝ)
    (test : ZeroWalkView b d B → ZeroWalkView b d B → ℝ≥0∞)
    (z : RootedZeroSignedSample b d) : ℝ≥0∞ :=
  zeroWalkLabelledForwardTest L M K slope (fun edge => test edge.1 edge.2.1) z

noncomputable def zeroWalkBackwardTest (L M K slope : ℝ)
    (test : ZeroWalkView b d B → ZeroWalkView b d B → ℝ≥0∞)
    (z : RootedZeroSignedSample b d) : ℝ≥0∞ :=
  zeroWalkLabelledBackwardTest L M K slope (fun edge => test edge.1 edge.2.1) z

/-- Exact annealed two-root reversal of the uncut auxiliary walk.
The unnormalized tail sum gives uniform outgoing port weights after
division by the local degree. The same ordered pair of recentered
views on the head side gives uniform incoming port weights. -/
theorem zeroWalk_forward_backward_pair (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (test : ZeroWalkView b d B → ZeroWalkView b d B → ℝ≥0∞)
    (htest : Measurable (Function.uncurry test)) :
    (∫⁻ z, zeroWalkForwardTest L M K slope test z ∂zeroObservedLaw b d p rank) =
      ∫⁻ z, zeroWalkBackwardTest L M K slope test z ∂zeroObservedLaw b d p rank := by
  let labelled : ZeroWalkLabelledEdge b d B → ℝ≥0∞ := fun edge => test edge.1 edge.2.1
  have hm : Measurable labelled :=
    htest.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact zeroWalk_labelled_forward_backward_pair L M K slope p rank hr hb hmiss labelled hm

/-- The conditional expectation of an observable after one actual
uniform outgoing choice and recentering. A zero-degree slot keeps
its view, which has zero weight under the walk's root measure. -/
noncomputable def zeroWalkStepExpectation (L M K slope : ℝ)
    (test : ZeroWalkView b d B → ℝ≥0∞) (view : ZeroWalkView b d B) : ℝ≥0∞ :=
  let degree := zeroWalkDegree L M K slope view.2 view.1
  if degree = 0 then test view
  else
    (∑ q : Port d,
      let a := walkCellState 0 (view.2,q)
      if zeroOutgoing (B := B) L M K slope a view.1 then
        match observedZeroEndpoint (B := B) L M K slope a view.1 with
        | some (.inl t) => test (shiftZeroObserved (B := B) (walkCellIndex B t.1) view.1,
            walkWithinCell B t.1)
        | _ => 0
      else 0) / degree

private theorem degree_mul_stepExpectation (L M K slope : ℝ)
    (test : ZeroWalkView b d B → ℝ≥0∞) (z : RootedZeroSignedSample b d) (t : AmbientCell d B) :
    (zeroWalkDegree L M K slope t z : ℝ≥0∞) * zeroWalkStepExpectation L M K slope test (z,t) =
      ∑ q : Port d,
        if zeroOutgoing (B := B) L M K slope (walkCellState 0 (t,q)) z then
          match observedZeroEndpoint (B := B) L M K slope (walkCellState 0 (t,q)) z with
          | some (.inl a) => test (shiftZeroObserved (B := B) (walkCellIndex B a.1) z,
              walkWithinCell B a.1)
          | _ => 0
        else 0 := by
  let k := zeroWalkDegree L M K slope t z
  by_cases hk : k = 0
  · change (k : ℝ≥0∞) * _ = _
    rw [hk,Nat.cast_zero,zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro q _
    apply ite_eq_right
    intro hq
    have hp : 0 < k := Finset.card_pos.mpr ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩⟩
    exact hp.ne' hk
  · change (k : ℝ≥0∞) * (if k = 0 then test (z,t) else _) = _
    rw [ite_eq_right hk,mul_comm]
    exact ENNReal.div_mul_cancel (by exact_mod_cast hk) (by simp)

theorem zeroWalk_uniform_step_stationary (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (test : ZeroWalkView b d B → ℝ≥0∞) (htest : Measurable test) :
    (∫⁻ z, ∑ t : AmbientCell d B, (zeroWalkDegree L M K slope t z : ℝ≥0∞) *
          zeroWalkStepExpectation L M K slope test (z,t) ∂zeroObservedLaw b d p rank) =
      ∫⁻ z, ∑ t : AmbientCell d B, (zeroWalkDegree L M K slope t z : ℝ≥0∞) * test (z,t)
        ∂zeroObservedLaw b d p rank := by
  calc
    _ = ∫⁻ z, zeroWalkHeadSum L M K slope (fun z t => test (z,t)) z ∂zeroObservedLaw b d p rank := by
      apply lintegral_congr
      intro z
      simp only [degree_mul_stepExpectation,zeroWalkHeadSum,Fintype.sum_prod_type]
    _ = _ := zeroWalk_degree_stationary L M K slope p rank hr hb hmiss
      (fun z t => test (z,t)) (fun t => htest.comp (measurable_id.prodMk measurable_const))

end LorentzMirror.Homogenization
