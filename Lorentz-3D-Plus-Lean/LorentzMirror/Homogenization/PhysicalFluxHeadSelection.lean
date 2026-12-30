import LorentzMirror.Homogenization.PhysicalFluxHeadTail

open MeasureTheory Filter Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

local instance fluxHeadSelectionDartSpace : MeasurableSpace (PhysicalDart d) := ⊤
local instance fluxHeadSelectionReturnSpace : MeasurableSpace (Option (ℕ × PhysicalDart d)) := ⊤

/-- Grounded readout of the true physical arrival at the specified
original outgoing core slot. Terminal arrivals have value zero. -/
noncomputable def rootedFluxCoreHeadValue (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (a : State d) (z : RootedSignedSample b d) : ℂ :=
  chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z) f
    (rootedInfiniteArrowEnd (B := B) L M K h z (.inl a))

theorem measurable_rootedFluxCoreHeadValue (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (a : State d) (ref : Port d) :
    Measurable (rootedFluxCoreHeadValue (B := B) (b := b) L M K h rank f a) := by
  let X (z : RootedSignedSample b d) := rootedInfiniteArrowEnd (B := B) L M K h z (.inl a)
  have hX : Measurable X := (measurable_of_countable
    (fun o : Option (ℕ × PhysicalDart d) => (o.map Prod.snd).getD (.inl a))).comp
      ((measurable_rootedInfiniteNamedReturn (B := B) L M K h (.inl a)).comp measurable_fst)
  have hf := (measurable_reportedGroundedWalkMean_joint f).comp
    ((measurable_rootedGraphReport (B := B) (b := b) L M K h rank).prodMk hX)
  convert hf using 1
  funext z
  change chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z) f (X z) =
    chartGroundedWalkMean (reportedWalkChart (rootedGraphReport (B := B) L M K h rank z)) f (X z)
  rw [reportedWalkChart_eq_rootedInfiniteChart L M K h rank z ref]

/-- The cutoff coefficient vanishes unless the actual graph
contains a core-to-core departure whose true displacement lies
within the fixed head radius. -/
def rootedFluxShortCoreHead (L M K h : ℝ) (rank : State d → ℕ)
    (a : State d) (R : ℝ) (z : RootedSignedSample b d) : Prop :=
  rootedInfiniteArrowName (B := B) L M K h rank z (.inl a) ∧
    (∃ t : State d, rootedInfiniteArrowEnd (B := B) L M K h z (.inl a) = .inl t) ∧
    ‖rootedCoreDepartureVector (B := B) L M K h rank a z‖ ≤ R

theorem measurableSet_rootedFluxShortCoreHead (L M K h : ℝ) (rank : State d → ℕ)
    (a : State d) (R : ℝ) :
    MeasurableSet {z : RootedSignedSample b d | rootedFluxShortCoreHead (B := B) L M K h rank a R z} := by
  let X (z : RootedSignedSample b d) := rootedInfiniteArrowEnd (B := B) L M K h z (.inl a)
  have hX : Measurable X := (measurable_of_countable
    (fun o : Option (ℕ × PhysicalDart d) => (o.map Prod.snd).getD (.inl a))).comp
      ((measurable_rootedInfiniteNamedReturn (B := B) L M K h (.inl a)).comp measurable_fst)
  have hS : MeasurableSet {z : RootedSignedSample b d | ∃ t : State d, X z = .inl t} := by
    rw [show {z : RootedSignedSample b d | ∃ t : State d, X z = .inl t} =
        ⋃ t : State d, X ⁻¹' {Sum.inl t} by ext z; simp]
    exact MeasurableSet.iUnion fun t => hX (measurableSet_singleton (Sum.inl t : PhysicalDart d))
  exact (measurableSet_rootedFluxArrowName L M K h rank (.inl a)).inter
    (hS.inter (measurableSet_le (measurable_rootedCoreDepartureVector (B := B) L M K h rank a).norm
      measurable_const))

/-- Instantiate the fixed-window head comparison with the actual
physical first-return endpoint at every occupied outgoing slot. -/
theorem physicalFlux_actualShortHead_replacement_tendsto {n : ℕ}
    (L K M : ℕ) (h p : ℝ) (rank : State (n+3) → ℕ)
    (hi : Function.Injective rank) (hb : 3 ≤ b)
    (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (hw : ∀ (a : Site (n+3)) (m : ℕ), FullBoxWitnessBound a B b m p L K M h r)
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hrate : ∀ j, (rates j : ℝ) = (ε j)^2)
    (hlim : Tendsto ε atTop (𝓝 0)) (k : Space (n+3)) (ref : Port (n+3))
    (a : State (n+3)) (R : ℝ) (hR : 0 ≤ R)
    (T : ℕ → Finset (Site (n+3))) (C : ℝ) (hC : 0 ≤ C) (V : ℝ≥0∞) (hV : V ≠ ∞)
    (hT : ∀ j, (ENNReal.ofReal (ε j))^(n+3) * ((T j).card : ℝ≥0∞) ≤ V)
    (F : ℕ → Site (n+3) → RootedSignedSample b (n+3) → ℂ)
    (hF : ∀ j q z, ‖F j q z‖ ≤ C) (hmF : ∀ j q, Measurable (F j q)) :
    let U j := spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k (ε j)) ref
    let a' q := shiftState (cellOffset B q) a
    let G (j : ℕ) (q : Site (n+3)) (z : RootedSignedSample b (n+3)) :=
      if rootedFluxShortCoreHead (B := B) L M K h rank (a' q) R z then F j q z else 0
    let Y j q := rootedFluxCoreHeadValue (B := B) L M K h rank (midpointFourierPayoff k (ε j)) (a' q)
    Tendsto (fun j => ∫⁻ z, (ENNReal.ofReal (ε j))^(n+3) *
      ∑ q ∈ T j, ENNReal.ofReal ‖G j q z * (Y j q z-U j q z)‖
      ∂rootedSignedLaw b (n+3) p (rates j)) atTop (𝓝 0) := by
  intro U a' G Y
  obtain ⟨S,hS⟩ := exists_physicalCoreHeadWindow (B := B) (b := b) a R hR
  apply rootedSelectedHeadAnchor_normalized_tendsto_zero (B := B) L K M h p rank hi hb hcap hsize hpos
    r hr hw rates ε hε hrate hlim k ref S T C V hV hT G Y
  · intro j q z
    change ‖if rootedFluxShortCoreHead (B := B) L M K h rank (a' q) R z then F j q z else 0‖ ≤ C
    split
    · exact hF j q z
    · simpa only [norm_zero] using hC
  · exact fun j q => (hmF j q).ite (measurableSet_rootedFluxShortCoreHead L M K h rank (a' q) R) measurable_const
  · exact fun j q => measurable_rootedFluxCoreHeadValue L M K h rank (midpointFourierPayoff k (ε j)) (a' q) ref
  · intro j q
    have hp : 0 < (rates j : ℝ) := by rw [hrate]; exact pow_pos (hε j) 2
    filter_upwards [ae_rootedFluxPairing (B := B) L M K h rank hi (by omega) p (rates j) hp] with z hz
    intro hzG
    have hgate : rootedFluxShortCoreHead (B := B) L M K h rank (a' q) R z := by
      by_contra hn
      exact hzG (if_neg hn)
    obtain ⟨P⟩ := hz
    have hd : rootedFluxDart (B := B) L M K h z (.inl (a' q)) := by
      exact ((coreFluxArrow_iff (B := B) L M K h rank z (a' q)).mp hgate.1).1
    let e : RootedFluxArrow (B := B) L M K h rank z := ⟨⟨.inl (a' q),hd⟩,hgate.1⟩
    obtain ⟨t,ht⟩ := hgate.2.1
    have ha : P.inDart e = .inl t := (P.inDart_eq_chartEnd e).trans ht
    obtain ⟨x,hx,hy,hcore⟩ := hS q L M K h rank z P e t rfl ha hgate.2.2
    refine ⟨x,hx,hy ▸ hcore,?_⟩
    unfold Y rootedFluxCoreHeadValue
    rw [ht,← hy]
    exact chartGroundedWalkMean_eq_of_vertex _ _ zero_le_one (fun a => (norm_midpointFourierPayoff k (ε j) a).le) rfl

end LorentzMirror.Homogenization
