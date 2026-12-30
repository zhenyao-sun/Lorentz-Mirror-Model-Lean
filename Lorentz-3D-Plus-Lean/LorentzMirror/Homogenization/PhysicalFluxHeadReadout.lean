import LorentzMirror.Homogenization.PhysicalFluxFullHeadReplacement
import LorentzMirror.Homogenization.PhysicalFluxTerminalSum

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- Reindex a supported arrow observable by its actual departure.
The same support convention works for a grounded head product. -/
theorem RootedFluxPairing.testedArrows_tailReadout_sum_eq
    {L M K h : ℝ} {rank : State d → ℕ} {z : RootedSignedSample b d}
    (P : RootedFluxPairing (B := B) L M K h rank z) {E : Type*} [AddCommMonoid E]
    (W : Finset (Site d)) (F : PhysicalDart d → E)
    (hW : ∀ a, namedCurrentVertex a ∉ fluxVertexWindow W → F a = 0)
    (hF : ∀ a, ¬ rootedInfiniteArrowName (B := B) L M K h rank z a → F a = 0) :
    ∑ e ∈ P.network.testedArrows (fluxVertexWindow W), F e.val.val =
      ∑ a ∈ fluxDartWindow W, F a := by
  let S := fluxVertexWindow W
  let D := fluxDartWindow W
  let A := P.network.testedArrows S
  let G := A.filter (fun e => P.network.tail e ∈ S)
  let tail (e : RootedFluxArrow (B := B) L M K h rank z) := e.val.val
  have ht : Function.Injective tail := Subtype.val_injective.comp Subtype.val_injective
  have hmem (a : PhysicalDart d) : a ∈ D ↔ namedCurrentVertex a ∈ S := by
    cases a <;> simp [D,S,fluxDartWindow,fluxVertexWindow,namedCurrentVertex]
  have hcov (a : PhysicalDart d) (ha : rootedInfiniteArrowName (B := B) L M K h rank z a) :
      rootedFluxDart (B := B) L M K h z a := by
    cases a with
    | inl a =>
      have hx := (mem_infinitePhysicalOutgoingPorts_iff (sampleMatching z.1) (sampleCut z.1)
        (rootedInfiniteCore (B := B) L M K h z) _ a.1 a.2).mp ha
      exact ⟨hx.1,hx.2.1⟩
    | inr a => exact ha.1
  have hImg : G.image tail = D.filter (rootedInfiniteArrowName (B := B) L M K h rank z) := by
    ext a
    constructor
    · rintro ha
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨(hmem _).mpr (Finset.mem_filter.mp he).2,e.property⟩
    · intro ha
      obtain ⟨ha,hout⟩ := Finset.mem_filter.mp ha
      let e : RootedFluxArrow (B := B) L M K h rank z := ⟨⟨a,hcov a hout⟩,hout⟩
      have he : P.network.tail e ∈ S := (hmem a).mp ha
      exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr
        ⟨(P.network.mem_testedArrows _ _).mpr (Or.inr he),he⟩,rfl⟩
  calc
    _ = ∑ e ∈ G, F (tail e) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro e he hne
      exact hW (tail e) (fun hx => hne (Finset.mem_filter.mpr ⟨he,hx⟩))
    _ = ∑ a ∈ G.image tail, F a := (Finset.sum_image ht.injOn).symm
    _ = _ := by
      rw [hImg]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a ha hn
      exact hF a fun hx => hn (Finset.mem_filter.mpr ⟨ha,hx⟩)

/-- Physical head-value term after the Hessian replacement, indexed
by genuine source labels. Inactive core and terminal labels contribute zero. -/
noncomputable def rootedHeadProduct (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (J : State d → RootedSignedSample b d → ℝ)
    (i : Fin d) (a : PhysicalDart d) (z : RootedSignedSample b d) : ℂ :=
  if rootedInfiniteArrowName (B := B) L M K h rank z a then
    let t := rootedInfiniteArrowEnd (B := B) L M K h z a
    let j := a.elim (fun s => J s (observePositiveSigns rank z))
      (fun _ => t.elim (fun s => -J s (observePositiveSigns rank z)) (fun _ => 0))
    ((j * (rootedDartPosition t i - rootedDartPosition a i) : ℝ) : ℂ) *
      chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z) f t
  else 0

theorem RootedFluxPairing.rootedHeadProduct_at_tail
    {L M K h : ℝ} {rank : State d → ℕ} {z : RootedSignedSample b d}
    (P : RootedFluxPairing (B := B) L M K h rank z)
    (f : State d → ℂ) (ref : Port d) (hf : ∀ a, ‖f a‖ ≤ 1)
    (hpair : ∀ a : State d, let b := (a.1,sampleMatching z.1 a.1 a.2)
      rootedFluxDart (B := B) L M K h z (.inl a) →
      rootedFluxDart (B := B) L M K h z (.inl b) ∧
        (rootedInfiniteArrowName (B := B) L M K h rank z (.inl b) ↔
        ¬ rootedInfiniteArrowName (B := B) L M K h rank z (.inl a)))
    (J : State d → RootedSignedSample b d → ℝ)
    (i : Fin d) (e : RootedFluxArrow (B := B) L M K h rank z) :
    rootedHeadProduct (B := B) L M K h rank f J i e.val.val z =
      ((P.edgeCurrent (fun t => J t (observePositiveSigns rank z)) e * P.displacement i e : ℝ) : ℂ) *
        P.groundedValue f ref (P.network.head e) := by
  have hcore (x : Site d) (hx : (P.network.inArrows (.inl x)).Nonempty) :
      ((rootedInfiniteChart (B := B) L M K h rank z).outgoing x).Nonempty := by
    rw [← Finset.card_pos,← P.outArrow_count_eq_inArrow_count hpair x] at hx
    obtain ⟨g,hg⟩ := Finset.card_pos.mp hx
    exact ⟨(P.outPortEquiv x ⟨g,hg⟩).val,(P.outPortEquiv x ⟨g,hg⟩).property⟩
  rw [rootedHeadProduct,if_pos e.property,← P.inDart_eq_chartEnd,
    P.groundedValue_at_head f ref hf hcore e]
  unfold edgeCurrent displacement
  change _ = (↑(_ * (vertexPosition (namedCurrentVertex (P.inDart e)) i -
    vertexPosition (namedCurrentVertex e.val.val) i)) : ℂ) * _
  rw [vertexPosition_namedCurrentVertex,vertexPosition_namedCurrentVertex]
  cases e.val.val <;> rfl

theorem rootedHeadProduct_core_eq (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (J : State d → RootedSignedSample b d → ℝ)
    (i : Fin d) (a : State d) (z : RootedSignedSample b d) :
    rootedHeadProduct (B := B) L M K h rank f J i (.inl a) z =
      ((J a (observePositiveSigns rank z) *
        rootedCoreDepartureDisplacement (B := B) L M K h rank a i z : ℝ) : ℂ) *
        rootedFluxCoreHeadValue (B := B) L M K h rank f a z := by
  by_cases ha : rootedInfiniteArrowName (B := B) L M K h rank z (.inl a)
  · simp only [rootedHeadProduct,rootedFluxCoreHeadValue,rootedCoreDepartureDisplacement,if_pos ha,Sum.elim_inl]
    rfl
  · simp only [rootedHeadProduct,rootedCoreDepartureDisplacement,if_neg ha,mul_zero,Complex.ofReal_zero,zero_mul]

local instance fluxHeadReadoutDartSpace : MeasurableSpace (PhysicalDart d) := ⊤
local instance fluxHeadReadoutDartSingleton : MeasurableSingletonClass (PhysicalDart d) := ⟨fun _ => trivial⟩
local instance fluxHeadReadoutReturnSpace : MeasurableSpace (Option (ℕ × PhysicalDart d)) := ⊤

theorem measurable_rootedHeadProduct (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (ref : Port d) (J : State d → RootedSignedSample b d → ℝ)
    (hJ : ∀ a, Measurable (J a)) (i : Fin d) (a : PhysicalDart d) :
    Measurable (rootedHeadProduct (B := B) L M K h rank f J i a) := by
  let X (z : RootedSignedSample b d) := rootedInfiniteArrowEnd (B := B) L M K h z a
  let H (t : PhysicalDart d) (z : RootedSignedSample b d) :=
    a.elim (fun s => J s (observePositiveSigns rank z))
      (fun _ => t.elim (fun s => -J s (observePositiveSigns rank z)) (fun _ => 0))
  have hX : Measurable X := (measurable_of_countable
    (fun o : Option (ℕ × PhysicalDart d) => (o.map Prod.snd).getD a)).comp
      ((measurable_rootedInfiniteNamedReturn (B := B) L M K h a).comp measurable_fst)
  have hH (t : PhysicalDart d) : Measurable (H t) := by
    cases a with
    | inl a => exact (hJ a).comp (measurable_observePositiveSigns rank)
    | inr a =>
      cases t with
      | inl t => exact (hJ t).neg.comp (measurable_observePositiveSigns rank)
      | inr _ => exact measurable_const
  have hM : Measurable (fun z => H (X z) z) := (measurable_from_prod_countable_right
    (f := Function.uncurry H) hH).comp (hX.prodMk measurable_id)
  have hY : Measurable (fun z => chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z) f (X z)) := by
    have hf := (measurable_reportedGroundedWalkMean_joint f).comp
      ((measurable_rootedGraphReport (B := B) (b := b) L M K h rank).prodMk hX)
    convert hf using 1
    funext z
    change chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z) f (X z) =
      chartGroundedWalkMean (reportedWalkChart (rootedGraphReport (B := B) L M K h rank z)) f (X z)
    rw [reportedWalkChart_eq_rootedInfiniteChart L M K h rank z ref]
  have hD : Measurable (fun z => rootedDartPosition (X z) i - rootedDartPosition a i) :=
    ((measurable_of_countable (fun t : PhysicalDart d => rootedDartPosition t i)).comp hX).sub_const _
  exact ((Complex.continuous_ofReal.measurable.comp (hM.mul hD)).mul hY).ite
    (measurableSet_rootedFluxArrowName (B := B) L M K h rank a) measurable_const

/-- A terminal departure in the Hessian term costs only its
physical jump square and the square transported from the receiving core.
Both charges vanish in the zero-cut limit on the original law. -/
theorem ae_rootedHeadProduct_terminal_le (L M K h p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (rate : I) (hp : 0 < (rate : ℝ))
    (f : State d → ℂ) (ref : Port d) (hf : ∀ a, ‖f a‖ ≤ 1)
    (J : State d → RootedSignedSample b d → ℝ) (i : Fin d) (a : State d) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      ENNReal.ofReal ‖rootedHeadProduct (B := B) L M K h rank f J i (.inr a) z‖ ≤
        positiveObservedTerminalCurrentSq (B := B) L M K h J a (observePositiveSigns rank z) +
        ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inr a) i 2 z) := by
  filter_upwards [ae_rootedFluxPairing (B := B) L M K h rank hr hb p rate hp,
    ae_rootedFlux_corePartner (B := B) L M K h rank hr hb p rate hp] with z ⟨P⟩ hpair
  by_cases ha : rootedOutgoingCutSource rank a z
  · let e : RootedFluxArrow (B := B) L M K h rank z := ⟨⟨.inr a,ha.1⟩,ha⟩
    have he : e.val.val = .inr a := rfl
    have hE := P.rootedHeadProduct_at_tail f ref hf hpair J i e
    rw [he] at hE
    rw [hE]
    let x := P.edgeCurrent (fun t => J t (observePositiveSigns rank z)) e
    let y := P.displacement i e
    have hx := P.edgeCurrent_sq_eq_positiveObservedTerminalCurrentSq e a he J
    have hy := P.departureFluxSlotMoment_at_tail e i 2
    rw [he,sq_abs] at hy
    rw [← hx,hy,← ENNReal.ofReal_add (sq_nonneg x) (sq_nonneg y)]
    apply ENNReal.ofReal_le_ofReal
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hU : ‖P.groundedValue f ref (P.network.head e)‖ ≤ 1 := by
      unfold RootedFluxPairing.groundedValue
      split
      · exact P.norm_harmonicValue_le f ref hf _
      · simp
    exact (mul_le_of_le_one_right (abs_nonneg _) hU).trans (by
      rw [abs_mul]
      nlinarith only [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y,
        mul_nonneg (abs_nonneg x) (abs_nonneg y)])
  · have hn : ¬ rootedInfiniteArrowName (B := B) L M K h rank z (.inr a) := ha
    simp only [rootedHeadProduct,if_neg hn,norm_zero,ENNReal.ofReal_zero,zero_le]

end LorentzMirror.Homogenization
