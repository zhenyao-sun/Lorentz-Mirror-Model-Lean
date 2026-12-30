import LorentzMirror.Homogenization.SpatialHarmonicSlots

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

theorem chartGroundedWalkMean_congr_incoming (A : PortWalkChart d) (f : State d → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ a, ‖f a‖ ≤ R)
    (x : Site d) (p q : Port d) :
    chartGroundedWalkMean A f (.inl (x,p)) = chartGroundedWalkMean A f (.inl (x,q)) := by
  by_cases hx : (A.outgoing x).Nonempty
  · exact chartWalkMean_congr_incoming A x p q f hR hf hx
  have hz (a : Port d) : chartWalkMean A (.inl (x,a)) f = 0 := by
    have hstay (coins : ℕ → PortCoin d) (n : ℕ) : A.headAt (.inl (x,a)) coins n = .inl (x,a) := by
      induction n with
      | zero => rfl
      | succ n ih => simp [PortWalkChart.headAt, ih, PortWalkChart.nextHead, selectPhysicalPort, hx]
    have hzero (coins : ℕ → PortCoin d) : chartExitPayoff A (.inl (x,a)) f coins = 0 := by
      simp [chartExitPayoff,hstay]
    simp [chartWalkMean,hzero]
  exact (hz p).trans (hz q).symm

/-- True chart vertices forget the arriving port only at interior sites.
Terminal half-bonds retain their physical labels. -/
def spatialChartVertex {d : ℕ} : PhysicalDart d → Site d ⊕ State d :=
  Sum.map Prod.fst id

theorem chartGroundedWalkMean_eq_of_vertex (A : PortWalkChart d) (f : State d → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ a, ‖f a‖ ≤ R)
    {a b : PhysicalDart d} (h : spatialChartVertex a = spatialChartVertex b) :
    chartGroundedWalkMean A f a = chartGroundedWalkMean A f b := by
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      rcases a with ⟨x,p⟩
      rcases b with ⟨y,q⟩
      have hxy : x = y := Sum.inl.inj h
      subst y
      exact chartGroundedWalkMean_congr_incoming A f hR hf x p q
    | inr b => cases h
  | inr a =>
    cases b with
    | inl b => cases h
    | inr b => rfl

variable {b B : ℕ} [NeZero b] [NeZero B]

/-- A directed physical slot is present only at an outgoing core port
or at a genuine outgoing cut source. -/
noncomputable def rootedGradientSlotPresent (L M K slope : ℝ) (rank : State d → ℕ)
    (z : RootedSignedSample b d) : PhysicalDart d → Prop
  | .inl a => a.2 ∈ (reportedWalkChart (rootedGraphReport (B := B) L M K slope rank z)).outgoing a.1
  | .inr a => rootedOutgoingCutSource rank a z

noncomputable def rootedGradientSlotHead (L M K slope : ℝ) (rank : State d → ℕ)
    (z : RootedSignedSample b d) : PhysicalDart d → PhysicalDart d
  | .inl a => (reportedWalkChart (rootedGraphReport (B := B) L M K slope rank z)).jumpEnd a
  | .inr a => reportedSourceHead (rootedGraphReport (B := B) L M K slope rank z) a

/-- Actual finite physical cycles telescope exactly before any weak limit.
A reversed traversal carries the negative gradient of its physical slot. -/
theorem rootedGroundedWalkGradient_cycle (L M K slope : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ a, ‖f a‖ ≤ R)
    (z : RootedSignedSample b d) (n : ℕ) (slot : ℕ → PhysicalDart d)
    (v : ℕ → PhysicalDart d) (backward : ℕ → Bool)
    (hp : ∀ i < n, rootedGradientSlotPresent (B := B) L M K slope rank z (slot i))
    (hclose : spatialChartVertex (v n) = spatialChartVertex (v 0))
    (hstep : ∀ i < n,
      let head := rootedGradientSlotHead (B := B) L M K slope rank z (slot i)
      if backward i then
        spatialChartVertex (v i) = spatialChartVertex head ∧
          spatialChartVertex (v (i+1)) = spatialChartVertex (slot i)
      else
        spatialChartVertex (v i) = spatialChartVertex (slot i) ∧
          spatialChartVertex (v (i+1)) = spatialChartVertex head) :
    (∑ i ∈ Finset.range n,
      if backward i then -rootedGroundedWalkGradient (B := B) L M K slope rank f (slot i) z
      else rootedGroundedWalkGradient (B := B) L M K slope rank f (slot i) z) = 0 := by
  let A := reportedWalkChart (rootedGraphReport (B := B) L M K slope rank z)
  let u := chartGroundedWalkMean A f
  let head := rootedGradientSlotHead (B := B) L M K slope rank z
  have hgrad (i : ℕ) (hi : i < n) :
      rootedGroundedWalkGradient (B := B) L M K slope rank f (slot i) z =
        u (head (slot i)) - u (slot i) := by
    have hpi := hp i hi
    cases hs : slot i with
    | inl a =>
      rw [hs] at hpi
      simp only [rootedGradientSlotPresent] at hpi
      simp [rootedGroundedWalkGradient,rootedGradientSlotHead,A,u,head,hpi]
    | inr a =>
      rw [hs] at hpi
      simp only [rootedGradientSlotPresent] at hpi
      simp [rootedGroundedWalkGradient,rootedGradientSlotHead,chartGroundedWalkMean,A,u,head,hpi]
  have hu {a b : PhysicalDart d} (h : spatialChartVertex a = spatialChartVertex b) :
      u a = u b := chartGroundedWalkMean_eq_of_vertex A f hR hf h
  calc
    _ = ∑ i ∈ Finset.range n, (u (v (i+1)) - u (v i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hn := Finset.mem_range.mp hi
      specialize hstep i hn
      dsimp only at hstep
      rw [hgrad i hn]
      by_cases h : backward i = true
      · simp only [h,ite_true] at hstep ⊢
        rw [hu hstep.1,hu hstep.2,neg_sub]
      · simp only [h,Bool.false_eq_true,ite_false] at hstep ⊢
        rw [hu hstep.1,hu hstep.2]
    _ = 0 := by rw [Finset.sum_range_sub (fun i => u (v i)) n,hu hclose,sub_self]

end LorentzMirror.Homogenization
