import LorentzMirror.Homogenization.ObservedDepartureDensity
import LorentzMirror.Homogenization.SpatialAnchorWeakLimit

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]
variable {P A : Type*} [MeasurableSpace A] [Fintype P] [Fintype A] [MeasurableSingletonClass A]

private noncomputable def departureAtomTest (D : DeparturePartition b d P A) (L M K slope : ℝ)
    (i : A) (z : RootedSignedSample b d) : ℂ :=
  if D.positive (B := B) L M K slope z = i then 1 else 0

private theorem measurable_departureAtomTest (D : DeparturePartition b d P A) (L M K slope : ℝ)
    (i : A) : Measurable (departureAtomTest (B := B) D L M K slope i) := by
  have hm : MeasurableSet {z | D.positive (B := B) L M K slope z = i} := by
    change MeasurableSet ((D.positive (B := B) L M K slope) ⁻¹' {i})
    exact D.measurable_positive (B := B) L M K slope (measurableSet_singleton i)
  exact measurable_const.ite hm measurable_const

/-- The piecewise-constant spatial field of tested slot expectations,
one coordinate per atom of a finite actual departure partition. -/
noncomputable def spatialDepartureAtomExpectation (D : DeparturePartition b d P A)
    (L M K slope : ℝ) (rank : State d → ℕ) (p : ℝ) (rate : I) (ε : ℝ) (k : Space d)
    (a : PhysicalDart d) (Z : RootedSignedSample b d → ℂ) (x : Space d × A) : ℂ :=
  let q : Site d := fun i => ⌊x.1 i / (ε * B)⌋
  ∫ z, Z z * departureAtomTest (B := B) D L M K slope x.2
    (shiftPositiveObserved (B := B) q (observePositiveSigns rank z)) *
    (rootedGroundedWalkGradient (B := B) L M K slope rank (midpointFourierPayoff k ε)
      (shiftDart (cellOffset B q) a) z / (ε : ℂ)) ∂rootedSignedLaw b d p rate

set_option maxHeartbeats 800000 in
theorem measurable_spatialDepartureAtomExpectation (D : DeparturePartition b d P A)
    (L M K slope : ℝ) (rank : State d → ℕ) (p : ℝ) (rate : I) (ε : ℝ)
    (k : Space d) (a : PhysicalDart d) (Z : RootedSignedSample b d → ℂ) :
    Measurable (spatialDepartureAtomExpectation (B := B) D L M K slope rank p rate ε k a Z) := by
  let Jread (v : Site d × A) := ∫ z, Z z * departureAtomTest (B := B) D L M K slope v.2
    (shiftPositiveObserved (B := B) v.1 (observePositiveSigns rank z)) *
    (rootedGroundedWalkGradient (B := B) L M K slope rank (midpointFourierPayoff k ε)
      (shiftDart (cellOffset B v.1) a) z / (ε : ℂ)) ∂rootedSignedLaw b d p rate
  have hm (i : Fin d) : Measurable (fun x : Space d => x i) :=
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))
  let cell (x : Space d) : Site d := fun i => ⌊x i / (ε * B)⌋
  have hcell : Measurable cell := measurable_pi_iff.mpr fun i =>
    Int.measurable_floor.comp ((hm i).div_const (ε * B))
  change Measurable (Jread ∘ Prod.map cell (id : A → A))
  exact (measurable_of_countable Jread).comp (hcell.prodMap measurable_id)

theorem norm_spatialDepartureAtomExpectation_le (D : DeparturePartition b d P A)
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2)
    (k : Space d) (a : PhysicalDart d) (Z : RootedSignedSample b d → ℂ)
    (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1) (x : Space d × A) :
    ‖spatialDepartureAtomExpectation (B := B) D L M K slope rank p rate ε k a Z x‖ ≤
      Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1) := by
  let F := departureAtomTest (B := B) D L M K slope x.2
  let μ := positiveObservedLaw b d p rate rank
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (rootedSignedLaw b d p rate) := by unfold rootedSignedLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by
    unfold μ positiveObservedLaw
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_observePositiveSigns rank).aemeasurable).mpr inferInstance
  have hF := measurable_departureAtomTest (B := B) D L M K slope x.2
  have hFb (z : RootedSignedSample b d) : ‖F z‖ ≤ 1 := by
    unfold F departureAtomTest
    split <;> simp
  have hFi : MemLp F 2 μ := MemLp.of_bound hF.aestronglyMeasurable 1 (Eventually.of_forall hFb)
  have hFs : (∫ z, ‖F z‖^2 ∂μ) ≤ 1 := by
    have hi := (memLp_two_iff_integrable_sq_norm hFi.aestronglyMeasurable).mp hFi
    simpa using integral_mono hi (integrable_const (1 : ℝ))
      (fun z => by simpa using pow_le_pow_left₀ (norm_nonneg _) (hFb z) 2)
  let q : Site d := fun i => ⌊x.1 i / (ε * B)⌋
  have H := observedSpatialSlotPairing_le (B := B) L M K slope rank hr hb p rate ε hε hrate k
    ({q} : Finset (Site d)) a (fun _ => 1) Z F hZ hZb hF hFi
  simp only [Finset.sum_singleton,one_mul,norm_one,mul_one] at H
  have hσ : 0 < (ε * (B : ℝ))^d := pow_pos (mul_pos hε (by exact_mod_cast NeZero.pos B)) _
  have hh := le_of_mul_le_mul_left H hσ
  exact hh.trans (by
    simpa only [Real.sqrt_one,mul_one] using
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hFs) (Real.sqrt_nonneg
        ((B : ℝ)^d * (4 * (d : ℝ)) + 1)))

/-- For a fixed physical departure partition, all atom coordinates
admit one weak spatial subsequence with the common original multiplier.
The limit lives on physical space times the finite atom index. -/
theorem spatialDepartureAtomExpectation_subsequence (D : DeparturePartition b d P A)
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2)
    (ν : Measure (Space d × A)) [IsFiniteMeasure ν] (k : Space d) (a : PhysicalDart d)
    (Z : ℕ → RootedSignedSample b d → ℂ) (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1) :
    ∃ (r : ℕ → ℕ) (u : Lp ℂ 2 ν), StrictMono r ∧
      ∀ g : Lp ℂ 2 ν, Tendsto (fun n => ∫ x,
        star (spatialDepartureAtomExpectation (B := B) D L M K slope rank p (rates (r n)) (ε (r n))
          k a (Z (r n)) x) * g x ∂ν) atTop (𝓝 (inner ℂ u g)) := by
  let F n := spatialDepartureAtomExpectation (B := B) D L M K slope rank p (rates n) (ε n) k a (Z n)
  let C := Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1)
  have hB (n : ℕ) (x : Space d × A) : ‖F n x‖ ≤ C :=
    norm_spatialDepartureAtomExpectation_le (B := B) D L M K slope rank hr hb p (rates n)
      (ε n) (hε n) (hrate n) k a (Z n) (hZ n) (hZb n) x
  have hm (n : ℕ) : MemLp (F n) 2 ν :=
    MemLp.of_bound (measurable_spatialDepartureAtomExpectation (B := B)
      D L M K slope rank p (rates n) (ε n) k a (Z n)).aestronglyMeasurable C
      (Eventually.of_forall (hB n))
  let U n := (hm n).toLp (F n)
  have hU (n : ℕ) : ‖U n‖ ≤ (measureUnivNNReal ν : ℝ)^((2 : ℝ≥0∞).toReal⁻¹) * C :=
    Lp.norm_le_of_ae_bound (f := U n) (show 0 ≤ C from Real.sqrt_nonneg _)
      (by filter_upwards [MemLp.coeFn_toLp (hm n)] with x hx; rw [hx]; exact hB n x)
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  obtain ⟨r,u,hr',_,h⟩ := spatialHilbert_subsequence U _ hU
  refine ⟨r,u,hr',fun g => (h g).congr fun n => ?_⟩
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (hm (r n))] with x hx
  change ((inner ℂ ((U (r n) : Lp ℂ 2 ν) x) (g x)) : ℂ) = star (F (r n) x) * g x
  rw [hx]
  exact mul_comm _ _

/-- The finite physical atom field and the actual anchor expectation
have a simultaneous weak limit with the same original sample multipliers. -/
theorem spatialDepartureAndAnchor_subsequence (D : DeparturePartition b d P A)
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2)
    (ν : Measure (Space d × A)) [IsFiniteMeasure ν]
    (τ : Measure (Space d)) [IsFiniteMeasure τ] (k : Space d) (a : PhysicalDart d) (port : Port d)
    (Z : ℕ → RootedSignedSample b d → ℂ) (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1) :
    ∃ (r : ℕ → ℕ) (w : Lp ℂ 2 ν) (u : Lp ℂ 2 τ) (z₀ : ℂ), StrictMono r ∧
      (∀ᵐ x ∂τ, ‖u x‖ ≤ 1) ∧ ‖z₀‖ ≤ 1 ∧
      Tendsto (fun n => ∫ z, Z (r n) z ∂rootedSignedLaw b d p (rates (r n))) atTop (𝓝 z₀) ∧
      (∀ g : Lp ℂ 2 ν, Tendsto (fun n => ∫ x,
        star (spatialDepartureAtomExpectation (B := B) D L M K slope rank p (rates (r n)) (ε (r n))
          k a (Z (r n)) x) * g x ∂ν) atTop (𝓝 (inner ℂ w g))) ∧
      ∀ g : Lp ℂ 2 τ, Tendsto (fun n => ∫ x, star (spatialAnchorExpectation (B := B)
        L M K slope rank (rootedSignedLaw b d p (rates (r n))) (midpointFourierPayoff k (ε (r n)))
        port (ε (r n) * B) (Z (r n)) x) * g x ∂τ) atTop (𝓝 (inner ℂ u g)) := by
  obtain ⟨r,w,hr',hw⟩ := spatialDepartureAtomExpectation_subsequence (B := B) D L M K slope
    rank hr hb p rates ε hε hrate ν k a Z hZ hZb
  let μ n := rootedSignedLaw b d p (rates (r n))
  let _ (n : ℕ) : IsProbabilityMeasure (μ n) := by
    unfold μ rootedSignedLaw gridDigitLaw commonSignLaw
    infer_instance
  obtain ⟨s,u,z₀,hs,hB,hz₀,hAm,ha⟩ :=
    spatialAnchorExpectation_subsequence (B := B) L M K slope rank τ μ
      (fun n => ε (r n) * B) (fun n => midpointFourierPayoff k (ε (r n))) port (Z ∘ r)
      (fun n => hZb (r n)) (fun n t => (norm_midpointFourierPayoff k (ε (r n)) t).le)
  exact ⟨r ∘ s,w,u,z₀,hr'.comp hs,hB,hz₀,hAm,
    fun g => (hw g).comp hs.tendsto_atTop,ha⟩

end LorentzMirror.Homogenization
