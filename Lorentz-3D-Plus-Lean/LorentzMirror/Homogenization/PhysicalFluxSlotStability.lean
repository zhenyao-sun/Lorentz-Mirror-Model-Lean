import LorentzMirror.Homogenization.PhysicalFluxCommonTest

open MeasureTheory Filter
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The observable of the exact physical slot is integrable against
any original observed L² coefficient and one common bounded multiplier. -/
theorem integrable_fluxObservedSlotTest (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ) (rate : I) (hp : 0 < (rate : ℝ))
    (ε : ℝ) (hε : 0 < ε) (k : Space d) (a : PhysicalDart d)
    (Z : RootedSignedSample b d → ℂ) (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1)
    (F : RootedSignedSample b d → ℂ) (hFi : MemLp F 2 (positiveObservedLaw b d p rate rank))
    (x : Space d) :
    Integrable (fluxObservedSlotTest (B := B) L M K h rank ε k a Z F x)
      (rootedSignedLaw b d p rate) := by
  let μ := rootedSignedLaw b d p rate
  let ν := positiveObservedLaw b d p rate rank
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw; infer_instance
  let q : Site d := fun i => ⌊x i / (ε*B)⌋
  let obs := shiftPositiveObserved (B := B) q ∘ observePositiveSigns (b := b) rank
  have ho : MeasurePreserving obs μ ν :=
    (shiftPositiveObserved_preserves (B := B) p rate hp hb q rank hr).comp
      (observePositiveSigns_preserves p rate rank)
  let W (z : RootedSignedSample b d) := rootedGroundedWalkGradient (B := B) L M K h rank
    (midpointFourierPayoff k ε) (shiftDart (cellOffset B q) a) z / (ε : ℂ)
  have hmW : Measurable W :=
    (measurable_rootedGroundedWalkGradient (B := B) L M K h rank _ _).div_const _
  have hw (z : RootedSignedSample b d) : ‖W z‖ ≤ 2 / ε := by
    unfold W
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hε.le]
    exact div_le_div_of_nonneg_right
      (norm_rootedGroundedWalkGradient_le (B := B) L M K h rank _
        (fun t => (norm_midpointFourierPayoff k ε t).le) _ z) hε.le
  have hF := (hFi.comp_measurePreserving ho).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  exact (hF.bdd_mul hZ.aestronglyMeasurable (Eventually.of_forall hZb)).mul_bdd
    hmW.aestronglyMeasurable (Eventually.of_forall hw)

/-- Replacing an observed coefficient in the actual weak slot
costs its L² error at that same physical label, with the same
multipliers and the original geometry. -/
theorem norm_integral_fluxObservedSlotTest_sub_le (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ) (rate : I) (ε : ℝ)
    (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2) (k : Space d) (a : PhysicalDart d)
    (Z : RootedSignedSample b d → ℂ) (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1)
    (F G : RootedSignedSample b d → ℂ) (hF : Measurable F) (hG : Measurable G)
    (hFi : MemLp F 2 (positiveObservedLaw b d p rate rank))
    (hGi : MemLp G 2 (positiveObservedLaw b d p rate rank)) (x : Space d) :
    ‖(∫ z, fluxObservedSlotTest (B := B) L M K h rank ε k a Z F x z
      ∂rootedSignedLaw b d p rate) -
      ∫ z, fluxObservedSlotTest (B := B) L M K h rank ε k a Z G x z
        ∂rootedSignedLaw b d p rate‖ ≤
      Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1) *
        Real.sqrt (∫ z, ‖F z-G z‖^2 ∂positiveObservedLaw b d p rate rank) := by
  have hp : 0 < (rate : ℝ) := by rw [hrate]; exact pow_pos hε 2
  have hiF := integrable_fluxObservedSlotTest (B := B) L M K h rank hr hb p rate hp ε hε k a Z hZ hZb F hFi x
  have hiG := integrable_fluxObservedSlotTest (B := B) L M K h rank hr hb p rate hp ε hε k a Z hZ hZb G hGi x
  rw [← integral_sub hiF hiG]
  have he (z : RootedSignedSample b d) :
      fluxObservedSlotTest (B := B) L M K h rank ε k a Z F x z -
        fluxObservedSlotTest (B := B) L M K h rank ε k a Z G x z =
        fluxObservedSlotTest (B := B) L M K h rank ε k a Z (F-G) x z := by
    simp only [fluxObservedSlotTest,Pi.sub_apply,mul_sub,sub_mul]
  simp_rw [he]
  exact norm_integral_fluxObservedSlotTest_le (B := B) L M K h rank hr hb p rate ε hε hrate k a Z hZ hZb
    (F-G) (hF.sub hG) (hFi.sub hGi) x

theorem measurable_fluxObservedSlotExpectation (L M K h : ℝ) (rank : State d → ℕ)
    (p : ℝ) (rate : I) (ε : ℝ) (k : Space d) (a : PhysicalDart d)
    (Z F : RootedSignedSample b d → ℂ) :
    Measurable (fun x => ∫ z, fluxObservedSlotTest (B := B) L M K h rank ε k a Z F x z
      ∂rootedSignedLaw b d p rate) := by
  let index (x : Space d) : Site d := fun i => ⌊x i / (ε * B)⌋
  have hi : Measurable index :=
    measurable_pi_iff.mpr fun i => Int.measurable_floor.comp
      (((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))).div_const _)
  let A (q : Site d) := ∫ z, Z z * F (shiftPositiveObserved (B := B) q (observePositiveSigns rank z)) *
    (rootedGroundedWalkGradient (B := B) L M K h rank (midpointFourierPayoff k ε)
      (shiftDart (cellOffset B q) a) z / (ε : ℂ)) ∂rootedSignedLaw b d p rate
  exact (measurable_of_countable A).comp hi

/-- Pair a physical departure slot on the exact common spatial
space with a deterministic compact test. -/
noncomputable def fluxObservedSpatialPairing (L M K h : ℝ) (rank : State d → ℕ)
    (p : ℝ) (rate : I) (ε : ℝ) (k : Space d) (a : PhysicalDart d)
    (Z F : RootedSignedSample b d → ℂ) (τ : Measure (Space d)) (ψ : Space d → ℂ) : ℂ :=
  ∫ x, ψ x * star (∫ z, fluxObservedSlotTest (B := B) L M K h rank ε k a Z F x z
    ∂rootedSignedLaw b d p rate) ∂τ

/-- L² approximation of the original observed coefficient controls
the actual integrated physical weak pairing uniformly on a fixed
compact spatial domain. -/
theorem norm_fluxObservedSpatialPairing_sub_le (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ) (rate : I) (ε : ℝ)
    (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2) (k : Space d) (a : PhysicalDart d)
    (Z : RootedSignedSample b d → ℂ) (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1)
    (F G : RootedSignedSample b d → ℂ) (hF : Measurable F) (hG : Measurable G)
    (hFi : MemLp F 2 (positiveObservedLaw b d p rate rank))
    (hGi : MemLp G 2 (positiveObservedLaw b d p rate rank))
    (τ : Measure (Space d)) [IsFiniteMeasure τ] (ψ : Space d → ℂ)
    (hψ : Measurable ψ) (Mψ : ℝ) (hM : 0 ≤ Mψ) (hψb : ∀ x, ‖ψ x‖ ≤ Mψ) :
    ‖fluxObservedSpatialPairing (B := B) L M K h rank p rate ε k a Z F τ ψ -
      fluxObservedSpatialPairing (B := B) L M K h rank p rate ε k a Z G τ ψ‖ ≤
      τ.real Set.univ * (Mψ * Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1)) *
        Real.sqrt (∫ z, ‖F z-G z‖^2 ∂positiveObservedLaw b d p rate rank) := by
  let μ := rootedSignedLaw b d p rate
  let ν := positiveObservedLaw b d p rate rank
  let C := Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1)
  let A (H : RootedSignedSample b d → ℂ) (x : Space d) :=
    ∫ z, fluxObservedSlotTest (B := B) L M K h rank ε k a Z H x z ∂μ
  have hm (H : RootedSignedSample b d → ℂ) : Measurable (A H) :=
    measurable_fluxObservedSlotExpectation (B := B) L M K h rank p rate ε k a Z H
  have hi (H : RootedSignedSample b d → ℂ) (hH : Measurable H) (hH₂ : MemLp H 2 ν) :
      Integrable (fun x => ψ x * star (A H x)) τ := by
    refine Integrable.of_bound (hψ.mul (continuous_star.measurable.comp (hm H))).aestronglyMeasurable
      (Mψ * (C * Real.sqrt (∫ z, ‖H z‖^2 ∂ν))) (Eventually.of_forall fun x => ?_)
    rw [norm_mul,norm_star]
    exact mul_le_mul (hψb x) (norm_integral_fluxObservedSlotTest_le (B := B) L M K h rank hr hb p rate
      ε hε hrate k a Z hZ hZb H hH hH₂ x) (norm_nonneg _) hM
  unfold fluxObservedSpatialPairing
  change ‖(∫ x, ψ x * star (A F x) ∂τ) - ∫ x, ψ x * star (A G x) ∂τ‖ ≤ _
  rw [← integral_sub (hi F hF hFi) (hi G hG hGi)]
  have hbound (x : Space d) :
      ‖ψ x * star (A F x)-ψ x * star (A G x)‖ ≤ Mψ * (C * Real.sqrt (∫ z, ‖F z-G z‖^2 ∂ν)) := by
    rw [← mul_sub,← star_sub,norm_mul,norm_star]
    exact mul_le_mul (hψb x)
      (norm_integral_fluxObservedSlotTest_sub_le (B := B) L M K h rank hr hb p rate ε hε hrate
        k a Z hZ hZb F G hF hG hFi hGi x) (norm_nonneg _) hM
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall hbound)).trans_eq (by dsimp [C,ν]; ring)


end LorentzMirror.Homogenization
