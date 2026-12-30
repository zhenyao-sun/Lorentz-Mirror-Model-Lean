import LorentzMirror.Homogenization.PhysicalWalkHarmonic
import LorentzMirror.Homogenization.RootedScoreProjection

open MeasureTheory Set
open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

/-- Interior harmonic values in the named dart frame. Both terminal
types carry zero in the spatial energy gradient. -/
noncomputable def chartGroundedWalkMean (A : PortWalkChart d) (f : State d → ℂ) :
    PhysicalDart d → ℂ
  | .inl a => chartWalkMean A (.inl a) f
  | .inr _ => 0

/-- The exact defect of the grounded harmonic star is the outgoing sink
payoff lost by grounding. Parallel arrows are counted at their ports. -/
theorem chartGroundedWalkMean_star (A : PortWalkChart d) (f : State d → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ a, ‖f a‖ ≤ R)
    (x : Site d) (p : Port d) (hx : (A.outgoing x).Nonempty) :
    (∑ q ∈ A.outgoing x,
      (chartGroundedWalkMean A f (A.jumpEnd (x,q)) - chartGroundedWalkMean A f (.inl (x,p)))) =
      -∑ q ∈ A.outgoing x, (A.jumpEnd (x,q)).elim (fun _ => 0) f := by
  have hpos : ((A.outgoing x).card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hx).ne'
  have hu := (eq_div_iff hpos).mp (chartWalkMean_uniform_ports A x p f hR hf hx)
  have he (q : Port d) :
      chartGroundedWalkMean A f (A.jumpEnd (x,q)) =
        chartWalkMean A (A.jumpEnd (x,q)) f -
          (A.jumpEnd (x,q)).elim (fun _ => 0) f := by
    cases h : A.jumpEnd (x,q) <;> simp [chartGroundedWalkMean]
  simp_rw [he]
  simp only [chartGroundedWalkMean, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linear_combination -hu

/-- Quantitative star defect charged only to outgoing terminal incidences. -/
theorem norm_chartGroundedWalkMean_star_le (A : PortWalkChart d) (f : State d → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ a, ‖f a‖ ≤ R)
    (x : Site d) (p : Port d) (hx : (A.outgoing x).Nonempty) :
    ‖∑ q ∈ A.outgoing x,
      (chartGroundedWalkMean A f (A.jumpEnd (x,q)) - chartGroundedWalkMean A f (.inl (x,p)))‖ ≤
    ∑ q ∈ A.outgoing x, (A.jumpEnd (x,q)).elim (fun _ => 0) (fun _ => R) := by
  rw [chartGroundedWalkMean_star A f hR hf x p hx, norm_neg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  cases h : A.jumpEnd (x,q) with
  | inl a => simp
  | inr a => exact hf a

local instance spatialSlotDartSpace : MeasurableSpace (PhysicalDart d) := ⊤
local instance spatialSlotDartSingleton : MeasurableSingletonClass (PhysicalDart d) := ⟨fun _ => trivial⟩
local instance spatialSlotReadoutSpace : MeasurableSpace (RootedGraphReadout d) := ⊤

theorem measurable_reportedGroundedWalkMean (f : State d → ℂ) (a : PhysicalDart d) :
    Measurable (fun g : RootedGraphReport d => chartGroundedWalkMean (reportedWalkChart g) f a) := by
  cases a with
  | inl a => exact measurable_reportedWalkMean_from (fun _ => .inl a) measurable_const f
  | inr a => exact measurable_const

theorem measurable_reportedGroundedWalkMean_joint (f : State d → ℂ) :
    Measurable (fun v : RootedGraphReport d × PhysicalDart d =>
      chartGroundedWalkMean (reportedWalkChart v.1) f v.2) :=
  measurable_from_prod_countable_left (measurable_reportedGroundedWalkMean f)

variable {b B : ℕ} [NeZero b] [NeZero B]

/-- The positive-rate gradient is carried by actual outgoing physical
tail slots, including the labelled first-return head at a cut source. -/
noncomputable def rootedGroundedWalkGradient (L M K slope : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (slot : PhysicalDart d) (z : RootedSignedSample b d) : ℂ :=
  let g := rootedGraphReport (B := B) L M K slope rank z
  let A := reportedWalkChart g
  let u := chartGroundedWalkMean A f
  match slot with
  | .inl a => if a.2 ∈ A.outgoing a.1 then u (A.jumpEnd a) - u (.inl a) else 0
  | .inr a => if rootedOutgoingCutSource rank a z then u (reportedSourceHead g a) else 0

theorem measurable_rootedGroundedWalkGradient (L M K slope : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (slot : PhysicalDart d) :
    Measurable (rootedGroundedWalkGradient (B := B) (b := b) L M K slope rank f slot) := by
  let g := rootedGraphReport (B := B) (b := b) L M K slope rank
  have hg := measurable_rootedGraphReport (B := B) (b := b) L M K slope rank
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
      simp only [reportedWalkChart, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hcore.inter (hactive.inter hdir)
    exact ((hmean (measurable_reportedChartJumpEnd a)).sub
      ((measurable_reportedGroundedWalkMean f (.inl a)).comp hg)).ite hmem measurable_const
  | inr a =>
    exact (hmean (measurable_reportedSourceHead a)).ite
      ((rootedGraphSigma_le (B := B) L M K slope rank) _
        (measurableSet_rootedOutgoingCutSource (B := B) L M K slope rank a)) measurable_const

theorem norm_rootedGroundedWalkGradient_le (L M K slope : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (slot : PhysicalDart d) (z : RootedSignedSample b d) :
    ‖rootedGroundedWalkGradient (B := B) L M K slope rank f slot z‖ ≤ 2 := by
  have hg (A : PortWalkChart d) (a : PhysicalDart d) :
      ‖chartGroundedWalkMean A f a‖ ≤ 1 := by
    cases a with
    | inl a => exact norm_chartWalkMean_le A (.inl a) f zero_le_one hf
    | inr a => simp [chartGroundedWalkMean]
  cases slot with
  | inl a =>
    dsimp only [rootedGroundedWalkGradient]
    split
    · exact (norm_sub_le _ _).trans ((add_le_add (hg _ _) (hg _ _)).trans (by norm_num))
    · simp
  | inr a =>
    dsimp only [rootedGroundedWalkGradient]
    split
    · exact (hg _ _).trans (by norm_num)
    · simp

end LorentzMirror.Homogenization
