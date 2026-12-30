import LorentzMirror.Homogenization.PhysicalFluxSlotMesh
import LorentzMirror.Homogenization.ZeroCurrentTranslation

open MeasureTheory Set
open scoped Classical ENNReal NNReal unitInterval

namespace LorentzMirror.Homogenization

/-- Freezing the test at the physical endpoint offset in each
cell costs order ε. The coefficient may be any measurable
bounded slot expectation on the common original mesh. -/
theorem physicalFlux_offset_mesh_test_error {d : ℕ}
    (ε width : ℝ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hw : 0 < width) (hw₁ : width ≤ 1)
    (a : Space d) (A ψ : Space d → ℂ) (hA : Measurable A)
    (M : ℝ) (hM : 0 ≤ M) (hAb : ∀ x, ‖A x‖ ≤ M)
    {C : ℝ≥0} (hψ : LipschitzWith C ψ) (R : ℝ)
    (hR : ∀ x ∉ Metric.closedBall (0 : Space d) R, ψ x = 0) :
    ‖(∫ x, ψ (spatialMeshCorner width x + ε • a) * A x) - (∫ x, ψ x * A x)‖ ≤
      (C : ℝ) * (Real.sqrt d * width + ε * ‖a‖) * M *
        volume.real (Metric.closedBall (0 : Space d) (R+Real.sqrt d+‖a‖)) := by
  let S := Metric.closedBall (0 : Space d) (R+Real.sqrt d+‖a‖)
  let ν := (volume : Measure (Space d)).restrict S
  let _ : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : Space d) _).measure_ne_top
  let X x := spatialMeshCorner width x + ε • a
  let F x := ψ (X x) * A x
  let G x := ψ x * A x
  have hX (x : Space d) : dist (X x) x ≤ Real.sqrt d * width + ε * ‖a‖ := by
    calc
      _ ≤ dist (X x) (spatialMeshCorner width x) + dist (spatialMeshCorner width x) x :=
        dist_triangle _ _ _
      _ ≤ _ := by
        rw [show dist (X x) (spatialMeshCorner width x) = ε * ‖a‖ by
          unfold X
          rw [dist_eq_norm, add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hε],add_comm]
        have hd := spatialAnchorCell_dist_corner width hw (fun i => ⌊x i / width⌋) x rfl
        change dist x (spatialMeshCorner width x) ≤ _ at hd
        rw [dist_comm x] at hd
        linarith only [hd]
  have hXb (x : Space d) : dist (X x) x ≤ Real.sqrt d + ‖a‖ :=
    (hX x).trans (add_le_add (mul_le_of_le_one_right (Real.sqrt_nonneg _) hw₁)
      (mul_le_of_le_one_left (norm_nonneg _) hε₁))
  have hfz (x : Space d) (hx : x ∉ S) : F x = 0 := by
    have ht : X x ∉ Metric.closedBall (0 : Space d) R := by
      intro hn
      apply hx
      apply Metric.mem_closedBall.mpr
      calc
        dist x 0 ≤ dist x (X x) + dist (X x) 0 := dist_triangle _ _ _
        _ ≤ _ := by rw [dist_comm x]; linarith only [hXb x,Metric.mem_closedBall.mp hn]
    simp [F,hR _ ht]
  have hgz (x : Space d) (hx : x ∉ S) : G x = 0 := by
    have ht : x ∉ Metric.closedBall (0 : Space d) R := by
      intro hn
      exact hx (Metric.mem_closedBall.mpr
        (le_trans (Metric.mem_closedBall.mp hn) (by linarith [Real.sqrt_nonneg d,norm_nonneg a])))
    simp [G,hR _ ht]
  have hFm : Measurable F := (hψ.continuous.measurable.comp
    ((measurable_spatialMeshCorner width).add measurable_const)).mul hA
  have hGm : Measurable G := hψ.continuous.measurable.mul hA
  have hG : Integrable G ν := by
    have hp : Integrable ψ ν := hψ.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    simpa only [G,mul_comm (ψ _)] using hp.bdd_mul hA.aestronglyMeasurable (Filter.Eventually.of_forall hAb)
  have hBD (x : Space d) :
      ‖F x - G x‖ ≤ (C : ℝ) * (Real.sqrt d * width + ε * ‖a‖) * M := by
    change ‖ψ (X x) * A x - ψ x * A x‖ ≤ _
    rw [← sub_mul,norm_mul]
    exact mul_le_mul (by rw [← dist_eq_norm]; exact hψ.dist_le_mul_of_le (hX x))
      (hAb x) (norm_nonneg _) (by positivity)
  have hD : Integrable (fun x => F x - G x) ν :=
    Integrable.of_bound (hFm.sub hGm).aestronglyMeasurable _ (Filter.Eventually.of_forall hBD)
  have hF : Integrable F ν := by
    convert hD.add hG using 1
    funext x
    exact (sub_add_cancel (F x) (G x)).symm
  have hfr : (∫ x, F x) = ∫ x, F x ∂ν := by
    rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change F x = S.indicator F x
      by_cases hx : x ∈ S <;> simp [Set.indicator_apply,hx,hfz]
  have hgr : (∫ x, G x) = ∫ x, G x ∂ν := by
    rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change G x = S.indicator G x
      by_cases hx : x ∈ S <;> simp [Set.indicator_apply,hx,hgz]
  change ‖(∫ x, F x) - (∫ x, G x)‖ ≤ _
  rw [hfr,hgr,← integral_sub hF hG,← measureReal_restrict_apply_univ]
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hBD)

open LorentzMirror.Moments LorentzMirror.Retention
open scoped BigOperators

/-- The frozen integral of the actual observed slot is exactly the
physical coefficient sum at the translated physical endpoint.
The test can retain a fixed midpoint offset for a terminal label. -/
theorem fluxObservedSlot_frozen_integral_eq_sum {d b B : ℕ} [NeZero b] [NeZero B]
    (L M K h p : ℝ) (rank : State d → ℕ) (rate : I) (ε : ℝ) (hε : 0 < ε)
    (k : Space d) (a : PhysicalDart d) (Z F : RootedSignedSample b d → ℂ)
    (Q : Finset (Site d)) (ψ : Space d → ℂ)
    (hψ : ∀ q ∉ Q, ψ (ε • rootedDartPosition (shiftDart (cellOffset B q) a)) = 0) :
    (∫ x : Space d, ψ (spatialMeshCorner (ε*B) x + ε • rootedDartPosition a) *
      star (∫ z, fluxObservedSlotTest (B := B) L M K h rank ε k a Z F x z
        ∂rootedSignedLaw b d p rate)) =
      ((B : ℝ)^d : ℝ) • ((ε^d : ℝ) • ∑ q ∈ Q,
        ψ (ε • rootedDartPosition (shiftDart (cellOffset B q) a)) *
          star (∫ z, Z z * F (shiftPositiveObserved (B := B) q (observePositiveSigns rank z)) *
            (rootedGroundedWalkGradient (B := B) L M K h rank (midpointFourierPayoff k ε)
              (shiftDart (cellOffset B q) a) z / (ε : ℂ)) ∂rootedSignedLaw b d p rate)) := by
  let D := rootedDartPosition a
  let A (q : Site d) := star (∫ z, Z z * F (shiftPositiveObserved (B := B) q (observePositiveSigns rank z)) *
    (rootedGroundedWalkGradient (B := B) L M K h rank (midpointFourierPayoff k ε)
      (shiftDart (cellOffset B q) a) z / (ε : ℂ)) ∂rootedSignedLaw b d p rate)
  have hx (q : Site d) :
      (WithLp.toLp 2 (fun i => (q i : ℝ) * (ε * (B : ℝ))) : Space d) + ε • D =
        ε • rootedDartPosition (shiftDart (cellOffset B q) a) := by
    ext i
    change (q i : ℝ) * (ε * (B : ℝ)) + ε * D i =
      ε * rootedDartPosition (shiftDart (cellOffset B q) a) i
    rw [coordinate_shiftDart]
    simp only [D,cellOffset,realSite,WithLp.ofLp_toLp,Int.cast_mul,Int.cast_natCast]
    ring
  change (∫ x : Space d, ψ (spatialMeshCorner (ε*B) x + ε • D) *
      A (fun i => ⌊x i / (ε*B)⌋)) = _
  exact (physicalFlux_offset_mesh_integral_eq B ε hε Q D ψ A
    (fun q hq => hx q ▸ hψ q hq)).trans (by simp_rw [hx]; rfl)


end LorentzMirror.Homogenization
