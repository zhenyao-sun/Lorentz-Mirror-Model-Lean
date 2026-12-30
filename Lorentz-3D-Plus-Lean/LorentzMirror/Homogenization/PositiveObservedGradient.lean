import LorentzMirror.Homogenization.PositiveObservedChartShift
import LorentzMirror.Homogenization.SpatialScaledSlotEnergy
import LorentzMirror.Homogenization.SpatialCycleTest

open Filter MeasureTheory Set
open scoped Classical BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b d B : ℕ} [NeZero b] [NeZero B]

local instance positiveGraphReadoutSpace : MeasurableSpace (RootedGraphReadout d) := ⊤
local instance positiveDartSpace : MeasurableSpace (PhysicalDart d) := ⊤
local instance positiveDartSingleton : MeasurableSingletonClass (PhysicalDart d) := ⟨fun _ => trivial⟩

/-- The physical report constructed from the realized cut directions,
with the same hidden core as the actual rooted report. -/
noncomputable def positiveObservedReport (L M K slope : ℝ) (z : RootedSignedSample b d) :
    RootedGraphReport d :=
  fun a =>
    let g := rootedGraphAt (B := B) L M K slope (fun _ => 0) z a
    (g.1,g.2.1,g.2.2.1,z.2 a,g.2.2.2.2)

theorem measurable_positiveObservedReport (L M K slope : ℝ) :
    Measurable (positiveObservedReport (B := B) (b := b) (d := d) L M K slope) := by
  apply measurable_pi_iff.mpr
  intro a
  let hg := measurable_rootedGraphAt (B := B) (b := b) L M K slope (fun _ => 0) a
  let hbit := (measurable_pi_apply a).comp (measurable_snd :
    Measurable (Prod.snd : RootedSignedSample b d → State d → Bool))
  exact (measurable_of_countable
    (fun u : RootedGraphReadout d × Bool => (u.1.1,u.1.2.1,u.1.2.2.1,u.2,u.1.2.2.2.2) :
      RootedGraphReadout d × Bool → RootedGraphReadout d)).comp (hg.prodMk hbit)

theorem positiveObservedReport_pullback (L M K slope : ℝ) (rank : State d → ℕ)
    (z : RootedSignedSample b d) :
    positiveObservedReport (B := B) L M K slope (observePositiveSigns rank z) =
      rootedGraphReport (B := B) L M K slope rank z := by
  funext a
  rfl

/-- Observed version of the gradient at a named physical departure.
Cut source labels are represented by their grounded first-return heads. -/
noncomputable def positiveObservedGradient (L M K slope : ℝ) (f : State d → ℂ)
    (slot : PhysicalDart d) (z : RootedSignedSample b d) : ℂ :=
  let g := positiveObservedReport (B := B) L M K slope z
  let A := reportedWalkChart g
  let u := chartGroundedWalkMean A f
  match slot with
  | .inl a => if a.2 ∈ A.outgoing a.1 then u (A.jumpEnd a) - u (.inl a) else 0
  | .inr a => if sampleCut z.1 (physicalBond a) = true ∧ z.2 a = false then
      u (reportedSourceHead g a) else 0

theorem positiveObservedGradient_pullback (L M K slope : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (slot : PhysicalDart d) (z : RootedSignedSample b d) :
    positiveObservedGradient (B := B) L M K slope f slot (observePositiveSigns rank z) =
      rootedGroundedWalkGradient (B := B) L M K slope rank f slot z := by
  unfold positiveObservedGradient rootedGroundedWalkGradient
  rw [positiveObservedReport_pullback]
  cases slot with
  | inl _ => rfl
  | inr a =>
    dsimp only
    have he : (sampleCut (observePositiveSigns rank z).1 (physicalBond a) = true ∧
        (observePositiveSigns rank z).2 a = false) ↔ rootedOutgoingCutSource rank a z := by
      change (sampleCut z.1 (physicalBond a) = true ∧ positiveForward rank z a = false) ↔ _
      unfold rootedOutgoingCutSource positiveForward
      rw [decide_eq_false_iff_not]
      refine ⟨fun ⟨hcut,hf⟩ => ⟨hcut,fun hout => hf ⟨?_,hout⟩⟩,
        fun ⟨hcut,hout⟩ => ⟨hcut,fun h => hout h.2⟩⟩
      exact Or.inl ⟨0,by simp [stateAt_zero,physicalBond_mem_infiniteKept,hcut]⟩
    by_cases hs : rootedOutgoingCutSource rank a z
    · rw [if_pos (he.mpr hs),if_pos hs]
    · rw [if_neg (fun hh => hs (he.mp hh)),if_neg hs]

theorem measurable_positiveObservedGradient (L M K slope : ℝ) (f : State d → ℂ)
    (slot : PhysicalDart d) :
    Measurable (positiveObservedGradient (B := B) (b := b) L M K slope f slot) := by
  let g := positiveObservedReport (B := B) (b := b) (d := d) L M K slope
  have hg := measurable_positiveObservedReport (B := B) (b := b) (d := d) L M K slope
  have hmean {H : RootedGraphReport d → PhysicalDart d} (hH : Measurable H) :
      Measurable (fun z => chartGroundedWalkMean (reportedWalkChart (g z)) f (H (g z))) :=
    (measurable_reportedGroundedWalkMean_joint f).comp (hg.prodMk (hH.comp hg))
  cases slot with
  | inl a =>
    have hread := (measurable_pi_apply a).comp hg
    have hactive := ((measurable_of_countable (fun r : RootedGraphReadout d => r.2.2.1)).comp hread)
      (measurableSet_singleton true)
    have hdir := ((measurable_of_countable (fun r : RootedGraphReadout d => r.2.2.2.1)).comp hread)
      (measurableSet_singleton true)
    have hcore := hg (measurableSet_reportedCore a.1)
    have hmem : MeasurableSet {z | a.2 ∈ (reportedWalkChart (g z)).outgoing a.1} := by
      simp only [reportedWalkChart,Finset.mem_filter,Finset.mem_univ,true_and]
      exact hcore.inter (hactive.inter hdir)
    exact ((hmean (measurable_reportedChartJumpEnd a)).sub
      ((measurable_reportedGroundedWalkMean f (.inl a)).comp hg)).ite hmem measurable_const
  | inr a =>
    have hc : Measurable (fun z : RootedSignedSample b d => sampleCut z.1 (physicalBond a)) :=
      (measurable_pi_apply (physicalBond a)).comp (measurable_sampleCut.comp measurable_fst)
    have hs : Measurable (fun z : RootedSignedSample b d => z.2 a) :=
      (measurable_pi_apply a).comp measurable_snd
    exact (hmean (measurable_reportedSourceHead a)).ite
      ((hc (measurableSet_singleton true)).inter (hs (measurableSet_singleton false))) measurable_const

/-- At a physical core star, the only defect of the actual observed
gradient sum is the payoff at its outgoing terminal heads. -/
theorem positiveObservedGradient_star (L M K slope : ℝ) (f : State d → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ a, ‖f a‖ ≤ R)
    (x : Site d) (z : RootedSignedSample b d) :
    let A := reportedWalkChart (positiveObservedReport (B := B) L M K slope z)
    (∑ p : Port d, positiveObservedGradient (B := B) L M K slope f (.inl (x,p)) z) =
      -∑ p ∈ A.outgoing x, (A.jumpEnd (x,p)).elim (fun _ => 0) f := by
  intro A
  classical
  have he :
      (∑ p : Port d, positiveObservedGradient (B := B) L M K slope f (.inl (x,p)) z) =
        ∑ p ∈ A.outgoing x, (chartGroundedWalkMean A f (A.jumpEnd (x,p)) -
          chartGroundedWalkMean A f (.inl (x,p))) := by
    have hs : Finset.univ.filter (fun p : Port d => p ∈ A.outgoing x) = A.outgoing x := by simp
    rw [← hs,Finset.sum_filter]
    rfl
  rw [he]
  by_cases h : (A.outgoing x).Nonempty
  · obtain ⟨p,hp⟩ := h
    refine (Finset.sum_congr rfl fun q _ => ?_).trans
      (chartGroundedWalkMean_star A f hR hf x p ⟨p,hp⟩)
    rw [chartGroundedWalkMean_congr_incoming A f hR hf x q p]
  · have hE := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hE]
    simp

/-- The exact 02u scaled energy passes to the observed law itself;
it uses the same sample map as the common signed local tests. -/
theorem positiveObservedScaledGradient_lintegral_le (L M K slope : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ) (rate : I)
    (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2) (k : Space d) (a : PhysicalDart d) :
    (∫⁻ z, ENNReal.ofReal (Complex.normSq
      (positiveObservedGradient (B := B) L M K slope (midpointFourierPayoff k ε) a z / (ε : ℂ)))
      ∂positiveObservedLaw b d p rate rank) ≤ ENNReal.ofReal ((B : ℝ)^d * (4 * (d : ℝ)) + 1) := by
  have hF : Measurable (fun z : RootedSignedSample b d =>
    ENNReal.ofReal (Complex.normSq
      (positiveObservedGradient (B := B) L M K slope (midpointFourierPayoff k ε) a z / (ε : ℂ)))) :=
    (Complex.continuous_normSq.measurable.comp
      ((measurable_positiveObservedGradient (B := B) L M K slope _ a).div_const _)).ennreal_ofReal
  rw [positiveObservedLaw,lintegral_map hF (measurable_observePositiveSigns rank)]
  simp_rw [positiveObservedGradient_pullback]
  exact rootedGroundedFourierScaledSlot_lintegral_le (B := B) L M K slope rank hr hb p rate ε hε hrate k a

end LorentzMirror.Homogenization
