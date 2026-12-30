import LorentzMirror.Homogenization.RareRoot.RootedNamedReturnConvergence
import LorentzMirror.Homogenization.RareRoot.RootedGroundedChargeAverage
import LorentzMirror.Homogenization.RareRoot.SelectedRouteLoadMoment
import LorentzMirror.Homogenization.RareRoot.GraphSources

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory Filter
open scoped Classical Topology ENNReal unitInterval

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The positive cut slots within the physical coordinate window. -/
def physicalRootWindow (root : Site d) (R : ℕ) : Finset (PositiveRootSlot d) :=
  originalPortWindow (fun i => root i - (R : ℤ)) (2*R+1)

theorem mem_physicalRootWindow (root : Site d) (R : ℕ) (a : PositiveRootSlot d) :
    a ∈ physicalRootWindow root R ↔ cellWithin R a.1 root := by
  change a ∈ (CutVolume.cellSites (fun i => root i - (R : ℤ)) (2*R+1)).product
    (Finset.univ : Finset (Fin d)) ↔ cellWithin R a.1 root
  have hp : a ∈ (CutVolume.cellSites (fun i => root i - (R : ℤ)) (2*R+1)).product
      (Finset.univ : Finset (Fin d)) ↔
      a.1 ∈ CutVolume.cellSites (fun i => root i - (R : ℤ)) (2*R+1) ∧
      a.2 ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_product
  rw [hp,mem_cellSites_iff_coordinates]
  simp only [Finset.mem_univ,and_true]
  constructor
  · intro h i
    have hi := h i
    push_cast at hi
    change |a.1 i-root i| ≤ (R : ℤ)
    rw [abs_le]
    omega
  · intro h i
    have hi := abs_le.mp (h i)
    push_cast
    omega

/-- The original physical flags in the whole window are eventually
present in the actual finite volume. Their cap therefore stabilizes
without an exceptional cut event. -/
theorem finiteRootCutCount_eventually_eq (cut : PhysicalBond d → Bool)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (root : Site d) (R : ℕ) :
    ∀ᶠ n in atTop,
      ((positiveRootSlots ⟨boxes n,cut⟩).filter (fun a => cut a.bond = true ∧ cellWithin R a.1 root)).card =
        ((physicalRootWindow root R).filter fun a => cut a.bond = true).card := by
  have he : ∀ᶠ n in atTop, ∀ a ∈ physicalRootWindow root R, a.1 ∈ boxes n :=
    (eventually_all_finite (physicalRootWindow root R).finite_toSet).mpr fun a _ => hex a.1
  filter_upwards [he] with n hn
  congr 1
  ext a
  simp only [Finset.mem_filter,positiveRootSlots,Finset.mem_product,Finset.mem_univ,and_true]
  constructor
  · rintro ⟨_,hc,hw⟩
    exact ⟨(mem_physicalRootWindow root R a).mpr hw,hc⟩
  · rintro ⟨hw,hc⟩
    exact ⟨Finset.mem_product.mpr ⟨hn a hw,Finset.mem_univ _⟩,hc,(mem_physicalRootWindow root R a).mp hw⟩

/-- Each genuine outgoing terminal and each retained outward
physical port represents one oriented jump. -/
def rootedInfiniteArrowName (L M K h : ℝ) (rank : State d → ℕ) (z : RootedSignedSample b d) :
    PhysicalDart d → Prop
  | .inl a => a.2 ∈ (rootedInfiniteChart (B := B) L M K h rank z).outgoing a.1
  | .inr a => rootedOutgoingCutSource rank a z

/-- Physical arrival name at any actual outgoing dart. -/
noncomputable def rootedInfiniteArrowEnd (L M K h : ℝ) (z : RootedSignedSample b d)
    (a : PhysicalDart d) : PhysicalDart d :=
  ((rootedInfiniteNamedReturn (B := B) L M K h a z.1).map Prod.snd).getD a

/-- The two incidences of a grounded jump are charged at their
physical endpoint slots, retaining the terminal labels. -/
noncomputable def namedGroundedCost (A : PortWalkChart d) (f : State d → ℂ)
    (root : Site d) (R : ℕ) (a b : PhysicalDart d) : ℝ :=
  let E := Complex.normSq (groundedChartValue A f b - groundedChartValue A f a)
  (if cellWithin R (namedChargeSite a) root then E else 0) +
    (if cellWithin R (namedChargeSite b) root then E else 0)

theorem namedGroundedCost_nonneg (A : PortWalkChart d) (f : State d → ℂ)
    (root : Site d) (R : ℕ) (a b : PhysicalDart d) : 0 ≤ namedGroundedCost A f root R a b := by
  unfold namedGroundedCost
  exact add_nonneg (by split <;> first | exact le_rfl | exact Complex.normSq_nonneg _)
    (by split <;> first | exact le_rfl | exact Complex.normSq_nonneg _)

/-- Actual stationary rooted charge in the physical named graph at the
specified positive-rate root. -/
noncomputable def rootedInfiniteGroundedChargeAt (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (r : PositiveRootSlot d) (R H : ℕ)
    (z : RootedSignedSample b d) : ℝ≥0∞ :=
  let A := rootedInfiniteChart (B := B) L M K h rank z
  if rootedOutgoingCutSource rank r.state z ∧ rootedOutgoingCutSource rank (reverseState r.state) z ∧
      ((physicalRootWindow r.1 (R+R)).filter fun a => sampleCut z.1 a.bond = true).card ≤ H then
    ∑' a : PhysicalDart d, if rootedInfiniteArrowName (B := B) L M K h rank z a then
      ENNReal.ofReal (namedGroundedCost A f r.1 R a (rootedInfiniteArrowEnd (B := B) L M K h z a)) else 0
  else 0

theorem finiteGroundedWindow_eq_namedCosts (V : CutVolume d) (ω : Environment d)
    (C : Finset (Site d)) (s : V.PathSigns ω) (f : State d → ℂ)
    (hf : ∀ a, ‖f a‖ ≤ 1) (root : Site d) (R : ℕ) :
    let O := V.orientationFromSigns ω C s
    let A := physicalPortWalkChart V ω C O
    finiteGroundedWindow V ω C s f root R =
      ∑ e : V.Arrow ω C O,
        namedGroundedCost A f root R (physicalArrowName V ω C O e) (physicalArrowEnd V ω C O e) := by
  intro O A
  unfold finiteGroundedWindow namedGroundedCost
  apply Finset.sum_congr rfl
  intro e _
  obtain ⟨hh,ht⟩ := groundedPhysicalHarmonicWalk_named_endpoints V ω C s f hf e
  simp only [hh,ht]
  rfl

private theorem finiteGroundedWindow_ge_namedSubset (V : CutVolume d) (ω : Environment d)
    (C : Finset (Site d)) (s : V.PathSigns ω) (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (root : Site d) (R : ℕ) (S : Finset (PhysicalDart d)) (endAt : PhysicalDart d → PhysicalDart d)
    (hS : ∀ a ∈ S, ∃ e : V.Arrow ω C (V.orientationFromSigns ω C s),
      physicalArrowName V ω C (V.orientationFromSigns ω C s) e = a ∧
      physicalArrowEnd V ω C (V.orientationFromSigns ω C s) e = endAt a) :
    (∑ a ∈ S, namedGroundedCost (physicalPortWalkChart V ω C (V.orientationFromSigns ω C s))
      f root R a (endAt a)) ≤ finiteGroundedWindow V ω C s f root R := by
  let O := V.orientationFromSigns ω C s
  let A := physicalPortWalkChart V ω C O
  let choose (a : S) := (hS a.val a.property).choose
  have hn (a : S) : physicalArrowName V ω C O (choose a) = a.val := (hS a.val a.property).choose_spec.1
  have he (a : S) : physicalArrowEnd V ω C O (choose a) = endAt a.val := (hS a.val a.property).choose_spec.2
  have hi : Function.Injective choose := by
    intro a b h
    apply Subtype.ext
    rw [← hn a,← hn b,h]
  let cost (e : V.Arrow ω C O) := namedGroundedCost A f root R
    (physicalArrowName V ω C O e) (physicalArrowEnd V ω C O e)
  rw [finiteGroundedWindow_eq_namedCosts V ω C s f hf root R]
  calc
    _ = ∑ a : S, cost (choose a) := by
      calc
        _ = ∑ a : S, namedGroundedCost A f root R a.val (endAt a.val) :=
          (Finset.sum_coe_sort S (fun a => namedGroundedCost A f root R a (endAt a))).symm
        _ = _ := Finset.sum_congr rfl fun a _ => by dsimp only [cost]; rw [hn,he]
    _ = ∑ e ∈ Finset.univ.image choose, cost e :=
      (Finset.sum_image fun a _ b _ h => hi h).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      namedGroundedCost_nonneg _ _ _ _ _ _

set_option maxHeartbeats 900000 in
/-- Every actual outgoing name and its arrival name eventually occur
as a real finite arrow on the same signed physical samples. -/
theorem ae_rootedInfiniteArrow_eventually_finite (L M K h : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      ∀ a, rootedInfiniteArrowName (B := B) L M K h rank z a →
        ∀ᶠ n in atTop,
          let V := rootedCurrentVolume (B := B) n z
          let C := rootedCurrentCore (B := B) L M K h n z
          let O := V.orientationFromSigns (sampleMatching z.1) C (rootedCurrentSigns (B := B) rank hr n z)
          ∃ e : V.Arrow (sampleMatching z.1) C O,
            physicalArrowName V (sampleMatching z.1) C O e = a ∧
              physicalArrowEnd V (sampleMatching z.1) C O e =
                rootedInfiniteArrowEnd (B := B) L M K h z a := by
  let γ := gridDigitLaw b d
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have hproj : MeasurePreserving (Prod.fst : RootedSignedSample b d → RootedGridSample b d)
      (rootedSignedLaw b d p rate) (γ.prod (markedCutSampleLaw d p rate)) := measurePreserving_fst
  filter_upwards [hproj.quasiMeasurePreserving.ae (rootedNamedReturn_eventually_joint_ae
    (B := B) L M K h hb p rate hpos),ae_rootedOutgoingCutSource_eventually_finiteArrow
    (B := B) L M K h rank hr hb p rate hpos,ae_rootedGroundedFiniteChart_stabilizes
      (B := B) L M K h rank hr hb p rate hpos] with z hret hsrc hstable
  intro a ha
  let V (n : ℕ) := rootedCurrentVolume (B := B) n z
  let ω := sampleMatching z.1
  let C (n : ℕ) := rootedCurrentCore (B := B) L M K h n z
  let O (n : ℕ) := (V n).orientationFromSigns ω (C n) (rootedCurrentSigns (B := B) rank hr n z)
  have hgate : NamedPathActive ω (sampleCut z.1) a ∧
      namedTurn ω (rootedInfiniteCore (B := B) L M K h z) a = a := by
    cases a with
    | inr t => exact ⟨ha.1,rfl⟩
    | inl a =>
      change a.2 ∈ (rootedInfiniteChart (B := B) L M K h rank z).outgoing a.1 at ha
      have hh := (mem_infinitePhysicalOutgoingPorts_iff ω (sampleCut z.1)
        (rootedInfiniteCore (B := B) L M K h z) _ a.1 a.2).mp ha
      exact ⟨hh.2.1,by simp [namedTurn,hh.1]⟩
  have he : ∀ᶠ n in atTop, ∃ e : (V n).Arrow ω (C n) (O n),
      physicalArrowName (V n) ω (C n) (O n) e = a := by
    cases a with
    | inr t => exact hsrc t ha
    | inl a =>
      filter_upwards [hstable.1 a.1] with n hn
      have hfin : a.2 ∈ (rootedGroundedFiniteChart (B := B) L M K h rank hr n z).outgoing a.1 :=
        hn.symm ▸ ha
      exact (mem_physicalOutgoingPorts_iff (V n) ω (C n) (O n) a.1 a.2).mp hfin
  filter_upwards [he,hret a hgate.1 hgate.2] with n ⟨e,he⟩ hhret
  refine ⟨e,he,?_⟩
  have hrtn := namedReturn_finiteBoxCut (V n) ω (C n) e.val
  change rootedFiniteNamedReturn (B := B) L M K h n (physicalArrowName (V n) ω (C n) (O n) e) z.1 =
    some (_,physicalArrowEnd (V n) ω (C n) (O n) e) at hrtn
  rw [he,hhret] at hrtn
  unfold rootedInfiniteArrowEnd
  simp [hrtn]
  rfl

set_option maxHeartbeats 900000 in
/-- The actual finite capped charges dominate the limiting named
charge, by retaining any finite subcollection of limiting arrows
and comparing their two true grounded endpoint values. -/
theorem ae_rootedInfiniteGroundedChargeAt_le_liminf (L M K h : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (r : PositiveRootSlot d) (R H : ℕ) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      rootedInfiniteGroundedChargeAt (B := B) L M K h rank f r R H z ≤
      liminf (fun n => ENNReal.ofReal
        (rootedFiniteGroundedChargeAt (B := B) L M K h rank hr n f r R H z)) atTop := by
  let γ := gridDigitLaw b d
  let _ : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  have hD : MeasurePreserving (fun z : RootedSignedSample b d => z.1.1)
      (rootedSignedLaw b d p rate) γ := measurePreserving_fst.comp measurePreserving_fst
  have hproj : MeasurePreserving (Prod.fst : RootedSignedSample b d → RootedGridSample b d)
      (rootedSignedLaw b d p rate) (γ.prod (markedCutSampleLaw d p rate)) := measurePreserving_fst
  filter_upwards [hD.quasiMeasurePreserving.ae (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B)),
    hproj.quasiMeasurePreserving.ae (markedGridCore_eventually_joint_ae (B := B) L M K h hb p rate hpos),
    ae_rootedInfiniteArrow_eventually_finite (B := B) L M K h rank hr hb p rate hpos,
    ae_rootedGroundedFiniteValue_tendsto (B := B) L M K h rank hr hb p rate hpos f hf,
    ae_rootedOutgoingCutSource_eventually_finiteArrow (B := B) L M K h rank hr hb p rate hpos]
    with z hex hcore he hv hsrc
  let A := rootedInfiniteChart (B := B) L M K h rank z
  let Aₙ := fun n => rootedGroundedFiniteChart (B := B) L M K h rank hr n z
  let V := fun n => rootedCurrentVolume (B := B) n z
  let C := fun n => rootedCurrentCore (B := B) L M K h n z
  let ω := sampleMatching z.1
  let s := fun n => rootedCurrentSigns (B := B) rank hr n z
  let O := fun n => (V n).orientationFromSigns ω (C n) (s n)
  let D (a : PhysicalDart d) := rootedInfiniteArrowEnd (B := B) L M K h z a
  let good (a : PhysicalDart d) := rootedInfiniteArrowName (B := B) L M K h rank z a
  let cap := ((physicalRootWindow r.1 (R+R)).filter fun a => sampleCut z.1 a.bond = true).card
  unfold rootedInfiniteGroundedChargeAt
  change (if rootedOutgoingCutSource rank r.state z ∧
    rootedOutgoingCutSource rank (reverseState r.state) z ∧ cap ≤ H then
      ∑' a, if good a then ENNReal.ofReal (namedGroundedCost A f r.1 R a (D a)) else 0 else 0) ≤ _
  split_ifs with hG
  · have hc : ∀ᶠ n in atTop, (((positiveRootSlots (V n)).filter
        (fun a => (V n).cut a.bond = true ∧ cellWithin (R+R) a.1 r.1)).card ≤ H) :=
      (finiteRootCutCount_eventually_eq (sampleCut z.1) (digitRootBox B (sampleDigits z.1))
        hex r.1 (R+R)).mono (fun n hn => hn ▸ hG.2.2)
    have hroot : ∀ᶠ n in atTop, finiteDoubleSource (V n) ω (C n) (s n) r := by
      filter_upwards [hsrc r.state hG.1,hsrc (reverseState r.state) hG.2.1] with n h₁ h₂
      exact (finiteDoubleSource_iff_named_arrows (V n) ω (C n) (s n) r).mpr ⟨hG.1.1,h₁,h₂⟩
    have hstart (a : PhysicalDart d) (ha : good a) (q : State d) (hq : a = .inl q) :
        q.1 ∈ rootedInfiniteCore (B := B) L M K h z := by
      rw [hq] at ha
      exact ((mem_infinitePhysicalOutgoingPorts_iff _ _ _ _ _ _).mp ha).1
    have hend (a : PhysicalDart d) (ha : good a) (q : State d) (hq : D a = .inl q) :
        q.1 ∈ rootedInfiniteCore (B := B) L M K h z := by
      have hi : ∀ᶠ n : ℕ in atTop, q.1 ∈ rootedInfiniteCore (B := B) L M K h z := by
        filter_upwards [he a ha,hcore q.1] with n ⟨e,hn,he'⟩ hcn
        have hh : finiteDartName (V n) ((V n).reverseJump ω (C n) e.val).val.val = .inl q := he'.trans hq
        exact hcn.mp (jump_name_site_facts (V n) ω (C n) _ q hh).1
      exact hi.exists.choose_spec
    rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro S
    rw [← Finset.sum_filter]
    let T := S.filter good
    let g (n : ℕ) := ∑ a ∈ T, namedGroundedCost (Aₙ n) f r.1 R a (D a)
    let glimit := ∑ a ∈ T, namedGroundedCost A f r.1 R a (D a)
    have hg : Tendsto g atTop (𝓝 glimit) := by
      apply tendsto_finsetSum
      intro a ha
      have ht := (Finset.mem_filter.mp ha).2
      have h₁ := hv a (hstart a ht)
      have h₂ := hv (D a) (hend a ht)
      have hu := Complex.continuous_normSq.continuousAt.tendsto.comp (h₂.sub h₁)
      unfold namedGroundedCost
      split_ifs
      · exact hu.add hu
      · simp only [add_zero]; exact hu
      · simp only [zero_add]; exact hu
      · simpa only [add_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    have hup : ∀ᶠ n in atTop, ENNReal.ofReal (g n) ≤ ENNReal.ofReal
        (rootedFiniteGroundedChargeAt (B := B) L M K h rank hr n f r R H z) := by
      have hT := (eventually_all_finite T.finite_toSet).mpr (fun a ha => he a (Finset.mem_filter.mp ha).2)
      filter_upwards [hT,hroot,hc] with n hwin hn hcap
      apply ENNReal.ofReal_le_ofReal
      change _ ≤ finiteGroundedChargeAt (V n) ω (C n) (s n) f r R H
      unfold finiteGroundedChargeAt
      rw [ite_eq_left ⟨hn,hcap⟩]
      exact finiteGroundedWindow_ge_namedSubset (V n) ω (C n) (s n) f hf r.1 R T D hwin
    change (∑ a ∈ T, ENNReal.ofReal (namedGroundedCost A f r.1 R a (D a))) ≤ _
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => namedGroundedCost_nonneg _ _ _ _ _ _)]
    change ENNReal.ofReal glimit ≤ _
    rw [← (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hg).liminf_eq]
    exact liminf_le_liminf hup
  · exact bot_le

/-- Original-law stationary grounded energy charge, before the
escaping two-source normalization. The finite exterior contribution
is removed at the fixed positive cut rate. -/
theorem rootedInfiniteGroundedChargeAt_lintegral_le (L M K h : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (k : Fin d → ℝ) (ε : ℝ) (r : PositiveRootSlot d)
    (hrCell : r.1 ∈ CutVolume.cellSites 0 B) (R H : ℕ) :
    (∫⁻ z, rootedInfiniteGroundedChargeAt (B := B) (b := b) L M K h rank
      (groundedFourierPayoff k ε) r R H z ∂rootedSignedLaw b d p rate) ≤
      ENNReal.ofReal ((6*d*H : ℝ) * (B : ℝ)^d * (rate : ℝ)) := by
  let f := groundedFourierPayoff k ε
  have hf (a : State d) : ‖f a‖ ≤ 1 := (groundedFourierPayoff_norm k ε a).le
  let μ := rootedSignedLaw b d p rate
  let F (n : ℕ) (z : RootedSignedSample b d) := ENNReal.ofReal
    (rootedFiniteGroundedChargeAt (B := B) L M K h rank hr n f r R H z)
  have hF (n : ℕ) : Measurable (F n) := ENNReal.measurable_ofReal.comp
    (measurable_rootedFiniteGroundedChargeAt (B := B) L M K h rank hr n f hf r R H)
  calc
    _ ≤ ∫⁻ z, liminf (fun n => F n z) atTop ∂μ := lintegral_mono_ae
      (ae_rootedInfiniteGroundedChargeAt_le_liminf (B := B) L M K h rank hr hb p rate hpos f hf r R H)
    _ ≤ liminf (fun n => ∫⁻ z, F n z ∂μ) atTop := lintegral_liminf_le hF
    _ ≤ _ := rootedFiniteGroundedChargeAt_liminf_le L M K h rank hr hb k ε p rate r hrCell R H

/-- The first stationary charge bound under the true escaping
two-source Palm law. The explicit denominator is the exact
escaping cut and two-sign mass at this physical root. -/
theorem escapingSignedPalm_groundedChargeAt_lintegral_le (L M K h : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (k : Fin d → ℝ) (ε : ℝ) (r : PositiveRootSlot d)
    (hrCell : r.1 ∈ CutVolume.cellSites 0 B) (R H : ℕ) :
    (∫⁻ z, rootedInfiniteGroundedChargeAt (B := B) L M K h rank
      (groundedFourierPayoff k ε) r R H z ∂escapingSignedPalm (b := b) p rate r.state rank) ≤
      ENNReal.ofReal ((6*d*H : ℝ) * (B : ℝ)^d * (rate : ℝ)) /
        (((2 : ℝ≥0∞)⁻¹)^2 * (environmentLaw d p {ω | Nonreturning ω r.state}) *
          ENNReal.ofReal (rate : ℝ)) := by
  let μ := rootedSignedLaw b d p rate
  let E := rootedDoubleSourceProjection (b := b) ⁻¹' escapingDoubleSource r.state rank
  let F := rootedInfiniteGroundedChargeAt (B := B) (b := b) L M K h rank (groundedFourierPayoff k ε) r R H
  have hmass : μ E = ((2 : ℝ≥0∞)⁻¹)^2 * (environmentLaw d p {ω | Nonreturning ω r.state}) *
    ENNReal.ofReal (rate : ℝ) := by
    change (rootedSignedLaw b d p rate)
      (rootedDoubleSourceProjection ⁻¹' escapingDoubleSource r.state rank) = _
    rw [(rootedDoubleSourceProjection_preserves (b := b) p rate).measure_preimage
      (measurableSet_escapingDoubleSource r.state rank).nullMeasurableSet,
      escapingDoubleSource_mass p r.state rate hpos rank]
  change (∫⁻ z, F z ∂ProbabilityTheory.cond μ E) ≤ _
  rw [ProbabilityTheory.cond,lintegral_smul_measure,smul_eq_mul,← hmass,ENNReal.div_eq_inv_mul]
  exact mul_le_mul_right ((lintegral_mono' Measure.restrict_le_self le_rfl).trans
    (rootedInfiniteGroundedChargeAt_lintegral_le L M K h rank hr hb p rate hpos k ε r hrCell R H)) _

/-- Under the exact escaping Palm event both root halves are actual
outgoing sources of the infinite named chart. -/
theorem escapingSignedPalm_ae_graphSources {B : ℕ} [NeZero B] (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ) (rate : I)
    (a : State d) :
    ∀ᵐ z ∂escapingSignedPalm (b := b) p rate a rank,
      rootedOutgoingCutSource rank a z ∧ rootedOutgoingCutSource rank (reverseState a) z := by
  let γ := gridDigitLaw b d
  let _ : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  have hD : MeasurePreserving (fun z : RootedSignedSample b d => z.1.1)
      (rootedSignedLaw b d p rate) γ := measurePreserving_fst.comp measurePreserving_fst
  have hx : ∀ᵐ z : RootedSignedSample b d ∂escapingSignedPalm p rate a rank,
      ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (sampleDigits z.1) n :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le
      (hD.quasiMeasurePreserving.ae (digitRootBox_exhausts_ae hb (NeZero.pos B)))
  let E := rootedDoubleSourceProjection (b := b) ⁻¹' escapingDoubleSource a rank
  have hE : MeasurableSet E := (rootedDoubleSourceProjection_preserves p rate).measurable
    (measurableSet_escapingDoubleSource a rank)
  have hmem : ∀ᵐ z ∂escapingSignedPalm p rate a rank, z ∈ E :=
    ProbabilityTheory.ae_cond_mem hE
  filter_upwards [hmem,hx] with z hz hbox
  have hd : rootedDoubleSourceProjection z ∈ doubleSourceEvent a rank := hz.1
  have hrtn := hd
  obtain ⟨_,n,m,c,e,hc,he,_,_⟩ := hrtn
  exact (rootedDoubleSource_iff_graphSources rank hr z (digitRootBox B (sampleDigits z.1))
    hbox hc he).mp hd

/-- The stationary charged energy on the true escaping-source slice
has a bound uniform in the cut rate. -/
theorem escapingSignedPalm_groundedChargeAt_le_uniform (L M K h : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (k : Fin d → ℝ) (ε : ℝ) (r : PositiveRootSlot d)
    (hrCell : r.1 ∈ CutVolume.cellSites 0 B) (R H : ℕ) :
    (∫⁻ z, rootedInfiniteGroundedChargeAt (B := B) L M K h rank
      (groundedFourierPayoff k ε) r R H z ∂escapingSignedPalm (b := b) p rate r.state rank) ≤
      ENNReal.ofReal ((24*d*H : ℝ) * (B : ℝ)^d) /
        (environmentLaw d p {ω | Nonreturning ω r.state}) := by
  let θ := environmentLaw d p {ω | Nonreturning ω r.state}
  let qrate := ENNReal.ofReal (rate : ℝ)
  let C : ℝ := (6*d*H : ℝ) * (B : ℝ)^d
  have hqrate : qrate ≠ 0 := by simp [qrate,ENNReal.ofReal_eq_zero,not_le.mpr hpos]
  have hqfinite : qrate ≠ ⊤ := ENNReal.ofReal_ne_top
  refine (escapingSignedPalm_groundedChargeAt_lintegral_le L M K h rank hr hb p rate hpos
    k ε r hrCell R H).trans_eq ?_
  have hC : (24*d*H : ℝ) * (B : ℝ)^d = 4*C := by dsimp [C]; ring
  rw [hC]
  change ENNReal.ofReal (C * (rate : ℝ)) / ((((2 : ℝ≥0∞)⁻¹)^2) * θ * qrate) =
    ENNReal.ofReal (4*C) / θ
  rw [ENNReal.ofReal_mul (show 0 ≤ C by dsimp [C]; positivity)]
  simp only [ENNReal.div_eq_inv_mul]
  rw [ENNReal.mul_inv (Or.inr hqfinite) (Or.inr hqrate)]
  calc
    _ = ((((2 : ℝ≥0∞)⁻¹)^2 * θ)⁻¹ * ENNReal.ofReal C) * (qrate⁻¹ * qrate) := by
      change _ * _ * (ENNReal.ofReal C * qrate) = _
      ac_rfl
    _ = θ⁻¹ * ENNReal.ofReal (4*C) := by
      rw [ENNReal.inv_mul_cancel hqrate hqfinite,mul_one,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have hfour : (((2 : ℝ≥0∞)⁻¹)^2)⁻¹ = ENNReal.ofReal 4 := by
        rw [← ENNReal.inv_pow, inv_inv]
        norm_num
      rw [hfour]
      ac_rfl

end LorentzMirror.Homogenization
