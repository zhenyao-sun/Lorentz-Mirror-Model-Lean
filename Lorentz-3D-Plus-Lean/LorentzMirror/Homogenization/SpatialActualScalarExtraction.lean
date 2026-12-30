import LorentzMirror.Homogenization.SpatialMixedGradientPairing
import LorentzMirror.Homogenization.SpatialMeshTest
import LorentzMirror.Homogenization.SpatialWeakExtraction

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

noncomputable def actualSpatialFourierGradientPairing (L M K slope : ℝ) (rank : State d → ℕ)
    (p : ℝ) (rate : I) (ε : ℝ) (k : Space d) (Q : Finset (Site d)) (S : Finset (PhysicalDart d))
    (Z : RootedSignedSample b d → ℂ) (F : Site d → PhysicalDart d → RootedSignedSample b d → ℂ)
    (ψ : Site d → ℂ) : ℂ :=
  ((ε * B)^d : ℝ) • (∑ q ∈ Q, ψ q * ∑ a ∈ S,
    ∫ z, Z z * F q (shiftPhysicalDart (gridCellCorner B q) a) z *
      (rootedGroundedWalkGradient (B := B) L M K slope rank (midpointFourierPayoff k ε)
        (shiftPhysicalDart (gridCellCorner B q) a) z / (ε : ℂ)) ∂rootedSignedLaw b d p rate)

/-- Simultaneous scalar extraction of the actual spatial gradient
pairings for a countable family of bounded, compactly supported tests.
All pairings retain the original common multiplier at that rate. -/
theorem actualSpatialFourierGradientPairing_subsequence {Test : Type*} [Countable Test]
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rate n : ℝ) = (ε n)^2) (hmesh : ∀ n, ε n * B ≤ 1)
    (k : Space d) (Q : ℕ → Test → Finset (Site d)) (S : Test → Finset (PhysicalDart d))
    (Z : ℕ → RootedSignedSample b d → ℂ)
    (F : ℕ → Test → Site d → PhysicalDart d → RootedSignedSample b d → ℂ)
    (ψ : ℕ → Test → Site d → ℂ) (R Cψ CF : Test → ℝ)
    (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1)
    (hψb : ∀ n t q, ‖ψ n t q‖ ≤ Cψ t)
    (hF : ∀ n t q a, Measurable (F n t q a))
    (hFb : ∀ n t q a z, ‖F n t q a z‖ ≤ CF t)
    (hQ : ∀ n t q, q ∈ Q n t →
      (WithLp.toLp 2 (fun i => (q i : ℝ) * (ε n * B)) : Space d) ∈ Metric.closedBall 0 (R t)) :
    ∃ r : ℕ → ℕ, ∃ limit : Test → ℂ, StrictMono r ∧ ∀ t,
      Tendsto (fun n => actualSpatialFourierGradientPairing (B := B) L M K slope rank p (rate (r n))
        (ε (r n)) k (Q (r n) t) (S t) (Z (r n)) (F (r n) t) (ψ (r n) t)) atTop (𝓝 (limit t)) := by
  let C := Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1)
  let bound (t : Test) := (volume : Measure (Space d)).real (Metric.closedBall 0 (R t + Real.sqrt d)) *
    (Cψ t * (C * Real.sqrt ((S t).card : ℝ) *
      Real.sqrt (((S t).card : ℝ) * (CF t)^2)))
  let P (n : ℕ) (t : Test) := actualSpatialFourierGradientPairing (B := B) L M K slope rank p (rate n)
    (ε n) k (Q n t) (S t) (Z n) (F n t) (ψ n t)
  have hP (n : ℕ) (t : Test) : ‖P n t‖ ≤ bound t := by
    let μ := rootedSignedLaw b d p (rate n)
    letI : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw gridDigitLaw commonSignLaw; infer_instance
    have hεB : 0 < ε n * (B : ℝ) := mul_pos (hε n) (by exact_mod_cast NeZero.pos B)
    have hf (q : Site d) (a : PhysicalDart d) : MemLp (F n t q a) 2 μ :=
      MemLp.of_bound (hF n t q a).aestronglyMeasurable _ (Eventually.of_forall (hFb n t q a))
    have hE (q : Site d) (a : PhysicalDart d) : (∫ z, ‖F n t q a z‖^2 ∂μ) ≤ (CF t)^2 := by
      have hi := (memLp_two_iff_integrable_sq_norm (hf q a).aestronglyMeasurable).mp (hf q a)
      have hc := integral_mono hi (integrable_const ((CF t)^2))
        (fun z => pow_le_pow_left₀ (norm_nonneg _) (hFb n t q a z) 2)
      simpa using hc
    have hE' (q : Site d) :
        (∑ a ∈ S t, ∫ z, ‖F n t q (shiftPhysicalDart (gridCellCorner B q) a) z‖^2 ∂μ) ≤
          ((S t).card : ℝ) * (CF t)^2 := by
      calc
        _ ≤ ∑ _a ∈ S t, (CF t)^2 := Finset.sum_le_sum fun a _ => hE q _
        _ = _ := by simp [nsmul_eq_mul]
    have hCψ : 0 ≤ Cψ t := (norm_nonneg _).trans (hψb n t 0)
    have hmeshQ := spatialMeshCellCount_bound hεB (hmesh n) (Q n t) (R t) (hQ n t)
    have hpair := rootedGroundedFourierScaledSpatialPairing_le (B := B) L M K slope rank hr hb p
      (rate n) (ε n) (hε n) (hrate n) k (Q n t) (S t) (Z n) (F n t) (ψ n t) (hZ n) (hZb n)
      (fun q _ a _ => hf q (shiftPhysicalDart (gridCellCorner B q) a))
    unfold P actualSpatialFourierGradientPairing
    rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hεB.le d)]
    refine hpair.trans ?_
    dsimp only [bound]
    have hsum :
        (∑ q ∈ Q n t, ‖ψ n t q‖ *
          (C * Real.sqrt ((S t).card : ℝ) *
            Real.sqrt (∑ a ∈ S t, ∫ z,
                ‖F n t q (shiftPhysicalDart (gridCellCorner B q) a) z‖^2 ∂μ))) ≤
          ((Q n t).card : ℝ) * (Cψ t * (C * Real.sqrt ((S t).card : ℝ) *
            Real.sqrt (((S t).card : ℝ) * (CF t)^2))) := by
      calc
        _ ≤ ∑ _q ∈ Q n t, Cψ t * (C * Real.sqrt ((S t).card : ℝ) *
            Real.sqrt (((S t).card : ℝ) * (CF t)^2)) := by
          refine Finset.sum_le_sum fun q _ => mul_le_mul (hψb n t q) ?_ (by positivity) hCψ
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hE' q)) (by positivity)
        _ = _ := by simp [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hsum (pow_nonneg hεB.le d)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hmeshQ (by positivity))
  obtain ⟨r,l,hr',hl⟩ := spatialPairings_subsequence P bound hP
  exact ⟨r,l,hr',fun t => (hl t).1⟩

end LorentzMirror.Homogenization
