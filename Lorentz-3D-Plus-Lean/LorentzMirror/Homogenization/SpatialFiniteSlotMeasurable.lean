import LorentzMirror.Homogenization.SpatialCesaroSlotEnergy
import LorentzMirror.Homogenization.RootedFiniteCurrentMeasurable
import LorentzMirror.Homogenization.PhysicalCurrentIncidence

open MeasureTheory
open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]
variable (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)

local instance spatialFiniteDartSpace : MeasurableSpace (PhysicalDart d) := ⊤
local instance spatialFiniteDartSingleton : MeasurableSingletonClass (PhysicalDart d) := ⟨fun _ => trivial⟩
local instance spatialFiniteOptionalDartSpace : MeasurableSpace (Option (PhysicalDart d)) := ⊤

local notation "V[" n "," z "]" => rootedCurrentVolume (B := B) n z
local notation "K[" n "," z "]" => rootedCurrentCore (B := B) L M K slope n z
local notation "ω[" z "]" => sampleMatching z.1
local notation "S[" n "," z "]" => rootedCurrentSigns (B := B) rank hr n z
local notation "A[" n "," z "]" => rootedSpatialFiniteChart (B := B) L M K slope rank hr n z

private theorem measurable_apply_named_dart {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (F : X → PhysicalDart d → Y) (hF : ∀ a, Measurable (fun x => F x a))
    (head : X → PhysicalDart d) (hh : Measurable head) :
    Measurable (fun x => F x (head x)) :=
  (measurable_from_prod_countable_left (f := Function.uncurry F) hF).comp (measurable_id.prodMk hh)

theorem measurableSet_rootedSpatialFiniteChart_outgoing (n : ℕ) (a : State d) :
    MeasurableSet {z : RootedSignedSample b d | a.2 ∈ (A[n,z]).outgoing a.1} := by
  have h₁ := measurableSet_rootedFiniteCurrentPort (B := B) (b := b) L M K slope rank hr n a
  have h₂ := measurableSet_rootedFiniteOutward (B := B) (b := b) rank hr n a
  convert h₁.inter h₂ using 1
  ext z
  let O := (V[n,z]).orientationFromSigns ω[z] K[n,z] S[n,z]
  change a.2 ∈ physicalOutgoingPorts (V[n,z]) ω[z] K[n,z] O a.1 ↔ _
  rw [mem_physicalOutgoingPorts_iff]
  constructor
  · rintro ⟨e,he⟩
    refine ⟨(finiteCurrentPorts_iff_jumpName (V[n,z]) ω[z] K[n,z] S[n,z] a).mpr ⟨e.val,he⟩, ?_⟩
    exact (jump_forward_iff_outward (V[n,z]) ω[z] K[n,z] S[n,z] e.val a he).mp e.property
  · rintro ⟨hc,ho⟩
    obtain ⟨e,he⟩ := (finiteCurrentPorts_iff_jumpName (V[n,z]) ω[z] K[n,z] S[n,z] a).mp hc
    exact ⟨⟨e,(jump_forward_iff_outward (V[n,z]) ω[z] K[n,z] S[n,z] e a he).mpr ho⟩,he⟩

theorem rootedSpatialFiniteChart_jumpEnd_eq (n : ℕ) (z : RootedSignedSample b d) (a : State d)
    (h : a.2 ∈ (A[n,z]).outgoing a.1) :
    (A[n,z]).jumpEnd a = (finiteCurrentEndpoint (V[n,z]) ω[z] K[n,z] (.inl a)).getD (.inl a) := by
  let O := (V[n,z]).orientationFromSigns ω[z] K[n,z] S[n,z]
  obtain ⟨e,he⟩ := (mem_physicalOutgoingPorts_iff (V[n,z]) ω[z] K[n,z] O a.1 a.2).mp h
  change (physicalPortWalkChart (V[n,z]) ω[z] K[n,z] O).jumpEnd a = _
  rw [physicalPortWalkChart_jumpEnd (V[n,z]) ω[z] K[n,z] O e a he,← he]
  exact congrArg (fun r : Option (PhysicalDart d) => r.getD (physicalArrowName (V[n,z]) ω[z] K[n,z] O e))
    (namedCurrentEndpoint_of_jump (V[n,z]) ω[z] K[n,z] e.val).symm

private theorem chartPrefixMean_no_outgoing (A : PortWalkChart d) (f : State d → ℂ)
    (a : State d) (k : ℕ) (h : ¬ (A.outgoing a.1).Nonempty) :
    chartPrefixMean A f k (.inl a) = 0 := by
  unfold chartPrefixMean
  have hs (coins : ℕ → PortCoin d) (j : ℕ) : A.headAt (.inl a) coins j = .inl a := by
    induction j with
    | zero => rfl
    | succ j ih => simp [PortWalkChart.headAt,ih,PortWalkChart.nextHead,selectPhysicalPort,h]
  simp [chartExitPrefix,hs]

private theorem chartPrefixMean_terminal (A : PortWalkChart d) (f : State d → ℂ)
    (a : State d) (k : ℕ) : chartPrefixMean A f k (.inr a) = f a := by
  unfold chartPrefixMean
  have hs (coins : ℕ → PortCoin d) (j : ℕ) : A.headAt (.inr a) coins j = .inr a := by
    induction j with
    | zero => rfl
    | succ j ih => simp [PortWalkChart.headAt,ih,PortWalkChart.nextHead]
  simp [chartExitPrefix,hs]

set_option maxHeartbeats 900000 in
theorem measurable_rootedSpatialPrefixMean (n N : ℕ) (f : State d → ℂ) (q : PhysicalDart d) :
    Measurable (fun z : RootedSignedSample b d => chartPrefixMean (A[n,z]) f N q) := by
  induction N generalizing q with
  | zero =>
    cases q with
    | inl q => simpa only [chartPrefixMean_zero_interior] using (measurable_const (a := (0 : ℂ)))
    | inr q => simpa only [chartPrefixMean_terminal] using (measurable_const (a := f q))
  | succ N ih =>
    cases q with
    | inr q => simpa only [chartPrefixMean_terminal] using (measurable_const (a := f q))
    | inl q =>
      let gate (p : Port d) := {z : RootedSignedSample b d | p ∈ (A[n,z]).outgoing q.1}
      have hg (p : Port d) : MeasurableSet (gate p) :=
        measurableSet_rootedSpatialFiniteChart_outgoing (B := B) L M K slope rank hr n (q.1,p)
      let head (p : Port d) (z : RootedSignedSample b d) :=
        (finiteCurrentEndpoint (V[n,z]) ω[z] K[n,z] (.inl (q.1,p))).getD (.inl (q.1,p))
      have hh (p : Port d) : Measurable (head p) :=
        (measurable_of_countable (fun r : Option (PhysicalDart d) => r.getD (.inl (q.1,p)))).comp
          (measurable_rootedFiniteEndpoint (B := B) L M K slope n (.inl (q.1,p)))
      have hterm (p : Port d) :
          Measurable (fun z => chartPrefixMean (A[n,z]) f N (head p z)) :=
        measurable_apply_named_dart (fun z t => chartPrefixMean (A[n,z]) f N t) ih (head p) (hh p)
      have hval : Measurable (fun z =>
          (∑ p : Port d, if z ∈ gate p then chartPrefixMean (A[n,z]) f N (head p z) else 0) /
          (∑ p : Port d, if z ∈ gate p then (1 : ℂ) else 0)) :=
        (Finset.measurable_sum _ fun p _ => (hterm p).ite (hg p) measurable_const).div
          (Finset.measurable_sum _ fun p _ => measurable_const.ite (hg p) measurable_const)
      convert hval using 1
      funext z
      have hPorts : (Finset.univ.filter fun p : Port d => z ∈ gate p) = (A[n,z]).outgoing q.1 := by
        ext p
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,gate,Set.mem_setOf_eq]
      have hnum :
          (∑ p : Port d, if z ∈ gate p then chartPrefixMean (A[n,z]) f N (head p z) else 0) =
            ∑ p ∈ (A[n,z]).outgoing q.1, chartPrefixMean (A[n,z]) f N ((A[n,z]).jumpEnd (q.1,p)) := by
        rw [← Finset.sum_filter,hPorts]
        apply Finset.sum_congr rfl
        intro p hp
        rw [rootedSpatialFiniteChart_jumpEnd_eq (B := B) L M K slope rank hr n z (q.1,p) hp]
      have hden : (∑ p : Port d, if z ∈ gate p then (1 : ℂ) else 0) =
          (((A[n,z]).outgoing q.1).card : ℂ) := by
        rw [← Finset.sum_filter,hPorts,Finset.sum_const,nsmul_eq_mul,mul_one]
      rw [hnum,hden]
      by_cases h : ((A[n,z]).outgoing q.1).Nonempty
      · exact chartPrefixMean_succ _ f N q.1 q.2 h
      · rw [chartPrefixMean_no_outgoing _ f q _ h,Finset.not_nonempty_iff_eq_empty.mp h]
        simp only [Finset.card_empty,Nat.cast_zero,div_zero]

theorem measurable_rootedSpatialGroundedCesaroMean (n N : ℕ) (f : State d → ℂ) (q : PhysicalDart d) :
    Measurable (fun z : RootedSignedSample b d => chartGroundedCesaroMean (A[n,z]) f N q) := by
  cases q with
  | inr q => exact measurable_const
  | inl q =>
    simpa only [chartGroundedCesaroMean,chartCesaroMean] using
      (Finset.measurable_sum (Finset.range N) fun j _ =>
        measurable_rootedSpatialPrefixMean (B := B) L M K slope rank hr n j f (.inl q)).div_const (N : ℂ)

theorem measurable_rootedSpatialCesaroCoreGradient (n N : ℕ) (f : State d → ℂ) (q : State d) :
    Measurable (fun z : RootedSignedSample b d => chartGroundedCesaroCoreGradient (A[n,z]) f N q) := by
  let head (z : RootedSignedSample b d) :=
    (finiteCurrentEndpoint (V[n,z]) ω[z] K[n,z] (.inl q)).getD (.inl q)
  have hh : Measurable head :=
    (measurable_of_countable (fun r : Option (PhysicalDart d) => r.getD (.inl q))).comp
      (measurable_rootedFiniteEndpoint (B := B) L M K slope n (.inl q))
  have hv : Measurable (fun z => chartGroundedCesaroMean (A[n,z]) f N (head z)) :=
    measurable_apply_named_dart (fun z t => chartGroundedCesaroMean (A[n,z]) f N t)
      (measurable_rootedSpatialGroundedCesaroMean (B := B) L M K slope rank hr n N f) head hh
  have hu := measurable_rootedSpatialGroundedCesaroMean (B := B) (b := b) L M K slope rank hr n N f (.inl q)
  let P := {z : RootedSignedSample b d | q.2 ∈ (A[n,z]).outgoing q.1}
  have hMeas : Measurable (fun z => if z ∈ P then
      chartGroundedCesaroMean (A[n,z]) f N (head z) - chartGroundedCesaroMean (A[n,z]) f N (.inl q)
      else 0) :=
    (hv.sub hu).ite (measurableSet_rootedSpatialFiniteChart_outgoing (B := B)
      L M K slope rank hr n q) measurable_const
  convert hMeas using 1
  funext z
  by_cases hz : q.2 ∈ (A[n,z]).outgoing q.1
  · rw [chartGroundedCesaroCoreGradient,ite_eq_left hz,ite_eq_left (show z ∈ P from hz),
      rootedSpatialFiniteChart_jumpEnd_eq (B := B) L M K slope rank hr n z q hz]
  · rw [chartGroundedCesaroCoreGradient,ite_eq_right hz,ite_eq_right (show z ∉ P from hz)]

end LorentzMirror.Homogenization
