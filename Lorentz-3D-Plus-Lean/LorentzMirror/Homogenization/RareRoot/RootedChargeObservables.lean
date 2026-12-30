import LorentzMirror.Homogenization.RareRoot.GroundedChargeCoarseWindow
import LorentzMirror.Homogenization.RootedInfiniteChartMeasurable

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory Filter
open scoped Classical ENNReal unitInterval Topology

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero b] [NeZero B]

local instance rootedChargeObsDart : MeasurableSpace (PhysicalDart d) := ⊤
local instance rootedChargeObsDartSingleton : MeasurableSingletonClass (PhysicalDart d) :=
  ⟨fun _ => trivial⟩
local instance rootedChargeObsOption : MeasurableSpace (Option (ℕ × PhysicalDart d)) := ⊤
local instance rootedChargeObsOptionSingleton :
    MeasurableSingletonClass (Option (ℕ × PhysicalDart d)) := ⟨fun _ => trivial⟩

/-- The complex walk decoration on all named arrived heads in the
original signed law is measurable, even off the absorption event. -/
theorem measurable_rootedInfiniteWalkMean (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (a : PhysicalDart d) :
    Measurable (fun z : RootedSignedSample b d =>
      chartWalkMean (rootedInfiniteChart (B := B) L M K h rank z) a f) := by
  apply measurable_of_tendsto_metrizable (f := fun n z =>
    ∫ coins, chartExitPrefix (rootedInfiniteChart (B := B) L M K h rank z) a f n coins
      ∂walkCoinLaw d)
  · intro n
    exact (measurable_rootedInfiniteExitPrefix (B := B) L M K h rank f n
      Prod.fst measurable_fst (fun _ => a) measurable_const Prod.snd measurable_snd).stronglyMeasurable.integral_prod_right.measurable
  · apply tendsto_pi_nhds.mpr
    intro z
    exact chartWalkMean_tendsto_prefix _ _ _ (by norm_num) hf

theorem measurable_rootedInfiniteGroundedValue (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (a : PhysicalDart d) :
    Measurable (fun z : RootedSignedSample b d =>
      groundedChartValue (rootedInfiniteChart (B := B) L M K h rank z) f a) := by
  cases a
  · exact measurable_rootedInfiniteWalkMean L M K h rank f hf _
  · exact measurable_const

theorem measurableSet_rootedInfiniteArrowName (L M K h : ℝ) (rank : State d → ℕ)
    (a : PhysicalDart d) :
    MeasurableSet {z : RootedSignedSample b d | rootedInfiniteArrowName (B := B) L M K h rank z a} := by
  cases a with
  | inl a =>
    exact (measurable_fst (measurableSet_infiniteMarkedGridCore (B := B) L M K h a.1)).inter
      ((measurable_fst (measurableSet_sampleInfiniteActive a)).inter
        (measurableSet_hasOutgoingPathWitness rank a)) |>.congr
      (by
        ext z
        simp [rootedInfiniteArrowName, rootedInfiniteChart, mem_infinitePhysicalOutgoingPorts_iff,
          rootedInfiniteCore])
  | inr a =>
    have hm : Measurable (fun z : RootedSignedSample b d => sampleCut z.1 (physicalBond a)) :=
      (measurable_pi_apply (physicalBond a)).comp (measurable_sampleCut.comp measurable_fst)
    exact (measurableSet_eq_fun hm measurable_const).inter
      (measurableSet_hasOutgoingPathWitness rank a).compl

theorem measurable_rootedInfiniteArrowEnd (L M K h : ℝ) (a : PhysicalDart d) :
    Measurable (fun z : RootedSignedSample b d => rootedInfiniteArrowEnd (B := B) L M K h z a) :=
  (measurable_of_countable (fun o : Option (ℕ × PhysicalDart d) => (o.map Prod.snd).getD a)).comp
    ((measurable_rootedInfiniteNamedReturn (B := B) L M K h a).comp measurable_fst)

set_option maxHeartbeats 600000 in
theorem measurable_rootedInfiniteWalkMean_afterArrow (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (a : PhysicalDart d) :
    Measurable (fun z : RootedSignedSample b d =>
      chartWalkMean (rootedInfiniteChart (B := B) L M K h rank z)
        (rootedInfiniteArrowEnd (B := B) L M K h z a) f) := by
  let Z := RootedSignedSample b d
  let A := rootedInfiniteChart (B := B) (b := b) L M K h rank
  let E (z : Z) := rootedInfiniteArrowEnd (B := B) L M K h z a
  have he : Measurable E := measurable_rootedInfiniteArrowEnd (B := B) (b := b) L M K h a
  apply measurable_of_tendsto_metrizable (f := fun n (z : Z) =>
    ∫ coins, chartExitPrefix (A z) (E z) f n coins ∂walkCoinLaw d)
  · intro n
    exact (measurable_rootedInfiniteExitPrefix (B := B) L M K h rank f n
      Prod.fst measurable_fst (E ∘ Prod.fst) (he.comp measurable_fst) Prod.snd measurable_snd).stronglyMeasurable.integral_prod_right.measurable
  · apply tendsto_pi_nhds.mpr
    intro z
    exact chartWalkMean_tendsto_prefix _ _ _ (by norm_num) hf

theorem measurable_rootedInfiniteCoarseEnergy (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (scale : ℕ) :
    Measurable (rootedInfiniteCoarseEnergy (B := B) (b := b) L M K h rank f scale) := by
  apply Measurable.tsum
  intro a
  let Z := RootedSignedSample b d
  let A := rootedInfiniteChart (B := B) (b := b) L M K h rank
  let g (z : Z × PhysicalDart d) :=
    if cellWithin (4*scale) (gridCellIndex B (namedChargeSite a)) 0 ∨
        cellWithin (4*scale) (gridCellIndex B (namedChargeSite z.2)) 0 then
      ENNReal.ofReal (Complex.normSq
        (groundedChartValue (A z.1) f z.2 - groundedChartValue (A z.1) f a))
    else 0
  have hg : Measurable g := by
    apply measurable_from_prod_countable_left
    intro c
    by_cases hc : cellWithin (4*scale) (gridCellIndex B (namedChargeSite a)) 0 ∨
        cellWithin (4*scale) (gridCellIndex B (namedChargeSite c)) 0
    · simp only [g,hc,ite_true]
      have hm (v : PhysicalDart d) : Measurable (fun z : Z => groundedChartValue (A z) f v) :=
        measurable_rootedInfiniteGroundedValue (B := B) L M K h rank f hf v
      exact ENNReal.measurable_ofReal.comp (Complex.continuous_normSq.measurable.comp
        ((hm c).sub (hm a)))
    · simp [g,hc]
  exact (hg.comp (measurable_id.prodMk (measurable_rootedInfiniteArrowEnd (B := B) L M K h a))).ite
    (measurableSet_rootedInfiniteArrowName (B := B) L M K h rank a) measurable_const

end LorentzMirror.Homogenization
