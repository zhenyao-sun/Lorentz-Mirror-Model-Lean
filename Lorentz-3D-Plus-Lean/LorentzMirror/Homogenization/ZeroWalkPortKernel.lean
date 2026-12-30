import LorentzMirror.Homogenization.ZeroWalkRootMass
import Mathlib.Probability.Kernel.WithDensity

open Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b d B : ℕ} [NeZero b] [NeZero B]

scoped instance : MeasurableSpace (Option (Port d)) := ⊤
scoped instance : MeasurableSingletonClass (Option (Port d)) := ⟨fun _ => trivial⟩

/-- The physically available ports. The two measures choose uniformly from
the outgoing or incoming star in the very same observed sample. -/
noncomputable def zeroWalkPorts (L M K slope : ℝ) (forward : Bool)
    (v : ZeroWalkView b d B) : Finset (Port d) :=
  Finset.univ.filter fun port =>
    if forward then zeroOutgoing (B := B) L M K slope (walkCellState 0 (v.2,port)) v.1
    else zeroIncoming (B := B) L M K slope (walkCellState 0 (v.2,port)) v.1

theorem measurableSet_mem_zeroWalkPorts (L M K slope : ℝ) (forward : Bool) (port : Port d) :
    MeasurableSet {v : ZeroWalkView b d B | port ∈ zeroWalkPorts L M K slope forward v} := by
  let f := fun v : ZeroWalkView b d B => if port ∈ zeroWalkPorts L M K slope forward v then true else false
  have hf : Measurable f := by
    apply measurable_from_prod_countable_left
    intro t
    let a := walkCellState 0 (t, port)
    have hstar := measurableSet_zeroStarMem (b := b) (B := B) L M K slope a
    have hsign (value : Bool) : MeasurableSet {z : RootedZeroSignedSample b d | z.2 a = value} :=
      measurableSet_eq_fun ((measurable_pi_apply a).comp measurable_snd) measurable_const
    have hmem : MeasurableSet {z : RootedZeroSignedSample b d |
      port ∈ zeroWalkPorts L M K slope forward (z,t)} := by
      cases forward
      · convert hstar.inter (hsign false) using 1
        ext z
        simp [zeroWalkPorts,zeroIncoming,a]
      · convert hstar.inter (hsign true) using 1
        ext z
        simp [zeroWalkPorts,zeroOutgoing,a]
    exact measurable_const.ite hmem measurable_const
  convert hf (measurableSet_singleton (true : Bool)) using 1
  ext v
  simp [f]

theorem measurable_zeroWalkPorts_card (L M K slope : ℝ) (forward : Bool) :
    Measurable fun v : ZeroWalkView b d B => (zeroWalkPorts L M K slope forward v).card := by
  have h (v : ZeroWalkView b d B) :
      (zeroWalkPorts L M K slope forward v).card =
        ∑ port : Port d, if port ∈ zeroWalkPorts L M K slope forward v then (1 : ℕ) else 0 := by
    rw [← Finset.card_filter]
    congr 1
    simp
  simp_rw [h]
  exact Finset.measurable_sum _ fun port _ =>
    measurable_const.ite (measurableSet_mem_zeroWalkPorts L M K slope forward port) measurable_const

/-- The empty star has only the idle choice. Under the stationary degree
law every sampled port is a physically active dart. -/
noncomputable def zeroWalkPortWeight (L M K slope : ℝ) (forward : Bool)
    (v : ZeroWalkView b d B) : Option (Port d) → ℝ≥0∞
  | none => if (zeroWalkPorts L M K slope forward v).card = 0 then 1 else 0
  | some q => if q ∈ zeroWalkPorts L M K slope forward v
      then ((zeroWalkPorts L M K slope forward v).card : ℝ≥0∞)⁻¹ else 0

theorem measurable_zeroWalkPortWeight (L M K slope : ℝ) (forward : Bool) :
    Measurable (Function.uncurry (zeroWalkPortWeight (B := B) (b := b) (d := d) L M K slope forward)) := by
  apply measurable_from_prod_countable_left
  intro q
  have hcard := measurable_zeroWalkPorts_card (B := B) (b := b) (d := d) L M K slope forward
  cases q with
  | none => exact measurable_const.ite (measurableSet_eq_fun hcard measurable_const) measurable_const
  | some q =>
    exact (Measurable.inv (measurable_from_nat.comp hcard)).ite
      (measurableSet_mem_zeroWalkPorts L M K slope forward q) measurable_const

theorem sum_zeroWalkPortWeight (L M K slope : ℝ) (forward : Bool) (v : ZeroWalkView b d B) :
    ∑ q : Option (Port d), zeroWalkPortWeight L M K slope forward v q = 1 := by
  classical
  let S := zeroWalkPorts L M K slope forward v
  rw [Fintype.sum_option]
  change (if S.card = 0 then 1 else 0) +
    (∑ q : Port d, if q ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) = 1
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  by_cases h : S.card = 0
  · simp [h]
  · simpa [h] using ENNReal.mul_inv_cancel (show (S.card : ℝ≥0∞) ≠ 0 by exact_mod_cast h)
      (ENNReal.natCast_ne_top _)

noncomputable def zeroWalkPortKernel (L M K slope : ℝ) (forward : Bool) :
    Kernel (ZeroWalkView b d B) (Option (Port d)) :=
  (Kernel.const (ZeroWalkView b d B) Measure.count).withDensity
    (zeroWalkPortWeight L M K slope forward)

theorem lintegral_zeroWalkPortKernel (L M K slope : ℝ) (forward : Bool)
    (v : ZeroWalkView b d B) (test : Option (Port d) → ℝ≥0∞) :
    (∫⁻ choice, test choice ∂zeroWalkPortKernel L M K slope forward v) =
      ∑ choice, zeroWalkPortWeight L M K slope forward v choice * test choice := by
  rw [zeroWalkPortKernel, Kernel.withDensity_apply _
    (measurable_zeroWalkPortWeight L M K slope forward)]
  rw [Kernel.const_apply,lintegral_withDensity_eq_lintegral_mul _
    (measurable_of_countable _) (measurable_of_countable _),lintegral_count,tsum_fintype]
  rfl

instance zeroWalkPortKernel_isMarkov (L M K slope : ℝ) (forward : Bool) :
    IsMarkovKernel (zeroWalkPortKernel (B := B) (b := b) (d := d) L M K slope forward) := by
  constructor
  intro v
  constructor
  calc
    _ = ∫⁻ _ : Option (Port d), (1 : ℝ≥0∞) ∂zeroWalkPortKernel L M K slope forward v := by simp
    _ = 1 := by
      rw [lintegral_zeroWalkPortKernel]
      simpa only [mul_one] using sum_zeroWalkPortWeight L M K slope forward v

theorem zeroWalkDegree_eq_out (L M K slope : ℝ) (v : ZeroWalkView b d B) :
    zeroWalkDegree L M K slope v.2 v.1 = (zeroWalkPorts L M K slope true v).card := rfl

theorem zeroWalkPorts_eq_star_filter (L M K slope : ℝ) (forward : Bool)
    (z : RootedZeroSignedSample b d) (t : AmbientCell d B) :
    zeroWalkPorts L M K slope forward (z,t) =
      (zeroCurrentPorts (fun y => (z.1.2 y).2) (zeroSampleCore (B := B) L M K slope z.1)
        (walkCellSite B 0 t)).filter (fun q => z.2 (walkCellSite B 0 t,q) = forward) := by
  ext q
  cases forward <;> simp [zeroWalkPorts,zeroOutgoing,zeroIncoming,walkCellState]

theorem zeroWalkDegree_eq_in_ae (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) :
    ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ t : AmbientCell d B,
      zeroWalkDegree L M K slope t z = (zeroWalkPorts L M K slope false (z,t)).card := by
  filter_upwards [ae_zeroObservedStar_balance (B := B) (b := b) L M K slope rank hr p] with z hz
  intro t
  change zeroWalkDegree L M K slope (z,t).2 (z,t).1 = _
  rw [zeroWalkDegree_eq_out,zeroWalkPorts_eq_star_filter,zeroWalkPorts_eq_star_filter]
  exact hz (walkCellSite B 0 t)

end LorentzMirror.Homogenization
