import LorentzMirror.Homogenization.PhysicalFluxCompactSupport
import LorentzMirror.Homogenization.PhysicalFluxCurrentDivergence
import LorentzMirror.Homogenization.SpatialHarmonicSlots

open Filter MeasureTheory
open scoped Classical BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- Read the displacement and the actual current of an outgoing
physical label. The current is a core port readout, with the
opposite sign when it is read at the head of a cut-source jump. -/
noncomputable def rootedFluxDepartureCoefficient (L M K h : ℝ) (J : State d → ℝ)
    (i : Fin d) (z : RootedSignedSample b d) (a : PhysicalDart d) : ℝ :=
  let t := rootedInfiniteArrowEnd (B := B) L M K h z a
  rootedDartPosition t i - rootedDartPosition a i +
    a.elim J (fun _ => t.elim (fun q => -J q) (fun _ => 0))

namespace RootedFluxPairing

variable {L M K h : ℝ} {rank : State d → ℕ} {z : RootedSignedSample b d}
variable (P : RootedFluxPairing (B := B) L M K h rank z)

theorem groundedValue_at_head (f : State d → ℂ) (ref : Port d) (hf : ∀ a, ‖f a‖ ≤ 1)
    (hcore : ∀ x, (P.network.inArrows (.inl x)).Nonempty →
      ((rootedInfiniteChart (B := B) L M K h rank z).outgoing x).Nonempty)
    (e : RootedFluxArrow (B := B) L M K h rank z) :
    P.groundedValue f ref (P.network.head e) =
      chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z) f (P.inDart e) := by
  have hh := P.harmonicValue_at_head f ref hf hcore e
  change P.harmonicValue f ref (namedCurrentVertex (P.inDart e)) =
    chartWalkMean (rootedInfiniteChart (B := B) L M K h rank z) (P.inDart e) f at hh
  change P.groundedValue f ref (namedCurrentVertex (P.inDart e)) = _
  cases he : P.inDart e with
  | inl a =>
    rw [he] at hh
    exact hh
  | inr a => rfl

theorem groundedValue_at_tail (f : State d → ℂ) (ref : Port d) (hf : ∀ a, ‖f a‖ ≤ 1)
    (e : RootedFluxArrow (B := B) L M K h rank z) :
    P.groundedValue f ref (P.network.tail e) =
      chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z) f e.val.val := by
  change P.groundedValue f ref (namedCurrentVertex e.val.val) = _
  cases he : e.val.val with
  | inl a =>
    have hact := e.property
    rw [he] at hact
    have hne : ((rootedInfiniteChart (B := B) L M K h rank z).outgoing a.1).Nonempty :=
      ⟨a.2,hact⟩
    exact chartWalkMean_congr_incoming _ a.1 ref a.2 f zero_le_one hf hne
  | inr a => rfl

/-- The edge gradient in tested flux (32) is exactly the slot
observable already used in the common weak extraction. This includes
the actual first return from a genuine terminal source. -/
theorem rootedGroundedWalkGradient_at_tail (f : State d → ℂ) (ref : Port d) (hf : ∀ a, ‖f a‖ ≤ 1)
    (hpair : ∀ a : State d, let b := (a.1,sampleMatching z.1 a.1 a.2)
      rootedFluxDart (B := B) L M K h z (.inl a) →
      rootedFluxDart (B := B) L M K h z (.inl b) ∧
        (rootedInfiniteArrowName (B := B) L M K h rank z (.inl b) ↔
        ¬ rootedInfiniteArrowName (B := B) L M K h rank z (.inl a)))
    (e : RootedFluxArrow (B := B) L M K h rank z) :
    rootedGroundedWalkGradient (B := B) L M K h rank f e.val.val z =
      P.groundedValue f ref (P.network.head e) - P.groundedValue f ref (P.network.tail e) := by
  have hcore (x : Site d) (hx : (P.network.inArrows (.inl x)).Nonempty) :
      ((rootedInfiniteChart (B := B) L M K h rank z).outgoing x).Nonempty := by
    rw [← Finset.card_pos,← P.outArrow_count_eq_inArrow_count hpair x] at hx
    obtain ⟨g,hg⟩ := Finset.card_pos.mp hx
    exact ⟨(P.outPortEquiv x ⟨g,hg⟩).val,(P.outPortEquiv x ⟨g,hg⟩).property⟩
  rw [P.groundedValue_at_head f ref hf hcore,P.groundedValue_at_tail f ref hf,P.inDart_eq_chartEnd]
  unfold rootedGroundedWalkGradient
  cases he : e.val.val with
  | inl a =>
    dsimp only
    rw [reportedWalkChart_eq_rootedInfiniteChart L M K h rank z ref]
    have ha := e.property
    rw [he] at ha
    change a.2 ∈ (rootedInfiniteChart (B := B) L M K h rank z).outgoing a.1 at ha
    rw [if_pos ha]
    rfl
  | inr a =>
    dsimp only
    rw [reportedWalkChart_eq_rootedInfiniteChart L M K h rank z ref]
    have ha := e.property
    rw [he] at ha
    change rootedOutgoingCutSource rank a z at ha
    rw [if_pos ha,reportedSourceHead_eq_rootedSourceHead L M K h rank z a]
    simp only [chartGroundedWalkMean,sub_zero]
    rfl

theorem departureCoefficient_at_tail (J : State d → ℝ) (i : Fin d)
    (e : RootedFluxArrow (B := B) L M K h rank z) :
    rootedFluxDepartureCoefficient (B := B) L M K h J i z e.val.val =
      P.displacement i e + P.edgeCurrent J e := by
  unfold rootedFluxDepartureCoefficient
  rw [← P.inDart_eq_chartEnd]
  unfold displacement edgeCurrent
  change _ = (vertexPosition (namedCurrentVertex (P.inDart e)) i -
    vertexPosition (namedCurrentVertex e.val.val) i) + _
  rw [vertexPosition_namedCurrentVertex,vertexPosition_namedCurrentVertex]
  cases e.val.val <;> rfl

/-- Exact summation of a physical tested gradient over the original
departure dart fibres. Every eligible dart occurs exactly once. -/
theorem testedArrows_groundedGradient_sum_eq (f : State d → ℂ) (ref : Port d)
    (hf : ∀ a, ‖f a‖ ≤ 1)
    (hpair : ∀ a : State d, let b := (a.1,sampleMatching z.1 a.1 a.2)
      rootedFluxDart (B := B) L M K h z (.inl a) →
      rootedFluxDart (B := B) L M K h z (.inl b) ∧
        (rootedInfiniteArrowName (B := B) L M K h rank z (.inl b) ↔
        ¬ rootedInfiniteArrowName (B := B) L M K h rank z (.inl a)))
    (W : Finset (Site d)) (w : PhysicalDart d → ℂ)
    (hw : ∀ a, namedCurrentVertex a ∉ fluxVertexWindow W → w a = 0) :
    (∑ e ∈ P.network.testedArrows (fluxVertexWindow W), w e.val.val *
      (P.groundedValue f ref (P.network.head e) - P.groundedValue f ref (P.network.tail e))) =
    ∑ a ∈ fluxDartWindow W, w a * rootedGroundedWalkGradient (B := B) L M K h rank f a z := by
  classical
  let S := fluxVertexWindow W
  let D := fluxDartWindow W
  let G := P.network
  let A := G.testedArrows S
  let reads (a : PhysicalDart d) := w a * rootedGroundedWalkGradient (B := B) L M K h rank f a z
  have hm (a : PhysicalDart d) : a ∈ D ↔ namedCurrentVertex a ∈ S := by
    cases a <;> simp [D,S,fluxVertexWindow,fluxDartWindow,namedCurrentVertex]
  have hcov (a : PhysicalDart d)
      (ha : rootedInfiniteArrowName (B := B) L M K h rank z a) : rootedFluxDart (B := B) L M K h z a := by
    cases a with
    | inl a =>
      have hl := (mem_infinitePhysicalOutgoingPorts_iff (sampleMatching z.1) (sampleCut z.1)
        (rootedInfiniteCore (B := B) L M K h z) _ a.1 a.2).mp ha
      exact ⟨hl.1,hl.2.1⟩
    | inr a => exact ha.1
  have hzero (a : PhysicalDart d)
      (ha : ¬ rootedInfiniteArrowName (B := B) L M K h rank z a) : reads a = 0 := by
    unfold reads rootedGroundedWalkGradient
    cases a with
    | inl a =>
      dsimp only
      change ¬ a.2 ∈ (rootedInfiniteChart (B := B) L M K h rank z).outgoing a.1 at ha
      rw [reportedWalkChart_eq_rootedInfiniteChart L M K h rank z ref,if_neg ha,mul_zero]
    | inr a =>
      dsimp only
      change ¬ rootedOutgoingCutSource rank a z at ha
      rw [if_neg ha,mul_zero]
  let tail (e : RootedFluxArrow (B := B) L M K h rank z) := e.val.val
  let F := A.filter (fun e => G.tail e ∈ S)
  have htail : Function.Injective tail := Subtype.val_injective.comp Subtype.val_injective
  have hI : F.image tail = D.filter (rootedInfiniteArrowName (B := B) L M K h rank z) := by
    ext a
    constructor
    · intro ha
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨(hm _).mpr (Finset.mem_filter.mp he).2,e.property⟩
    · intro ha
      obtain ⟨ha,hout⟩ := Finset.mem_filter.mp ha
      let e : RootedFluxArrow (B := B) L M K h rank z := ⟨⟨a,hcov a hout⟩,hout⟩
      have he : G.tail e ∈ S := (hm a).mp ha
      exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr
        ⟨(G.mem_testedArrows _ _).mpr (Or.inr he),he⟩,rfl⟩
  calc
    _ = ∑ e ∈ A, reads (tail e) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← P.rootedGroundedWalkGradient_at_tail f ref hf hpair e]
    _ = ∑ e ∈ F, reads (tail e) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro e _ he
      have hn : G.tail e ∉ S := fun hh => he (Finset.mem_filter.mpr ⟨‹e ∈ A›,hh⟩)
      exact mul_eq_zero.mpr (Or.inl (hw _ hn))
    _ = ∑ a ∈ F.image tail, reads a := (Finset.sum_image htail.injOn).symm
    _ = ∑ a ∈ D, reads a := by
      rw [hI]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a ha hn
      exact hzero a fun hout => hn (Finset.mem_filter.mpr ⟨ha,hout⟩)

/-- The leading physical term of (32) is exactly the departure-slot
sum for the common weak field, with its original displacement and
current coefficient and the same physical harmonic gradient. -/
theorem testedArrows_fluxLeading_eq (f : State d → ℂ) (ref : Port d) (hf : ∀ a, ‖f a‖ ≤ 1)
    (hpair : ∀ a : State d, let b := (a.1,sampleMatching z.1 a.1 a.2)
      rootedFluxDart (B := B) L M K h z (.inl a) →
      rootedFluxDart (B := B) L M K h z (.inl b) ∧
        (rootedInfiniteArrowName (B := B) L M K h rank z (.inl b) ↔
        ¬ rootedInfiniteArrowName (B := B) L M K h rank z (.inl a)))
    (W : Finset (Site d)) (i : Fin d) (J : State d → ℝ) (ψ : NamedCurrentVertex d → ℂ)
    (hψ : ∀ v, v ∉ fluxVertexWindow W → ψ v = 0) :
    (∑ e ∈ P.network.testedArrows (fluxVertexWindow W),
      (ψ (P.network.tail e) * ((P.displacement i e + P.edgeCurrent J e : ℝ) : ℂ)) *
      (P.groundedValue f ref (P.network.head e) - P.groundedValue f ref (P.network.tail e))) =
    ∑ a ∈ fluxDartWindow W, (ψ (namedCurrentVertex a) *
      (rootedFluxDepartureCoefficient (B := B) L M K h J i z a : ℂ)) *
      rootedGroundedWalkGradient (B := B) L M K h rank f a z := by
  let w (a : PhysicalDart d) := ψ (namedCurrentVertex a) *
    (rootedFluxDepartureCoefficient (B := B) L M K h J i z a : ℂ)
  have hw (a : PhysicalDart d) (ha : namedCurrentVertex a ∉ fluxVertexWindow W) : w a = 0 := by
    simp [w,hψ _ ha]
  rw [← P.testedArrows_groundedGradient_sum_eq f ref hf hpair W w hw]
  apply Finset.sum_congr rfl
  intro e _
  dsimp only [w]
  rw [P.departureCoefficient_at_tail]
  rfl

end RootedFluxPairing

end LorentzMirror.Homogenization
