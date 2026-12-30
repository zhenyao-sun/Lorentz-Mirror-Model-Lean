import LorentzMirror.Homogenization.PhysicalFluxAffineMesh
import LorentzMirror.Homogenization.PhysicalFluxCommonCoefficientLimit

open MeasureTheory Filter Set
open scoped Classical BigOperators ENNReal NNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The exact physical leading sum for a core slot converges to the
weak-pairing value divided by cell volume. The spatial weight is
evaluated at its genuine translated endpoint before passing to the
same weak field. -/
theorem physicalFlux_affineCoreSum_tendsto (L M K h p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b)
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j)
    (hrate : ∀ j, (rates j : ℝ) = (ε j)^2) (hlim : Tendsto ε atTop (𝓝 0))
    (k : Space d) (ref : Port d) (a : State d) (i : Fin d)
    (Z : ℕ → RootedSignedSample b d → ℂ)
    (hZ : ∀ j, Measurable (Z j)) (hZb : ∀ j z, ‖Z j z‖ ≤ 1)
    (H J : ℕ → State d → RootedSignedSample b d → ℝ)
    (hH : ∀ j t, Measurable (H j t))
    (hHcov : ∀ j q t, ∀ᵐ z ∂positiveObservedLaw b d p (rates j) rank,
      H j t (shiftPositiveObserved (B := B) q z) = H j (shiftState (cellOffset B q) t) z)
    (hJ : ∀ j t, H j t ∘ observePositiveSigns rank =ᵐ[rootedSignedLaw b d p (rates j)] J j t)
    (Q : ℕ → Finset (Site d)) (ψ : Space d → ℂ) (C : ℝ≥0) (hψ : LipschitzWith C ψ)
    (R : ℝ) (hR : ∀ x ∉ Metric.closedBall (0 : Space d) R, ψ x = 0)
    (hQ : ∀ j q, q ∉ Q j → ψ (ε j • rootedDartPosition (.inl (shiftState (cellOffset B q) a))) = 0)
    (V : Set (Space d)) (hV : MeasurableSet V) (hψV : ∀ x ∉ V, ψ x = 0)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (limit : ℂ)
    (F : ℕ → RootedSignedSample b d → ℂ)
    (hF : ∀ j z, F j z = (observedAffineCoreCoefficient (B := B) L M K h a i (H j a) z : ℂ))
    (hFi : ∀ j, MemLp (F j) 2 (positiveObservedLaw b d p (rates j) rank))
    (hC : ∀ j, Real.sqrt (∫ z, ‖F j z‖^2 ∂positiveObservedLaw b d p (rates j) rank) ≤ C₀)
    (hW : Tendsto (fun j => fluxObservedSpatialPairing (B := B) L M K h rank p (rates j) (ε j) k
      (.inl a) (Z j) (F j) (volume.restrict V) ψ) atTop (𝓝 limit)) :
    let A (j : ℕ) (q : Site d) :=
      let t := shiftState (cellOffset B q) a
      ψ (ε j • rootedDartPosition (.inl t)) *
        star (∫ z, Z j z * ((rootedCoreDepartureDisplacement (B := B) L M K h rank t i z + J j t z : ℝ) : ℂ) *
          (rootedGroundedWalkGradient (B := B) L M K h rank (midpointFourierPayoff k (ε j)) (.inl t) z /
            (ε j : ℂ)) ∂rootedSignedLaw b d p (rates j))
    Tendsto (fun j => ((ε j)^d : ℝ) • ∑ q ∈ Q j, A j q) atTop (𝓝 (((((B : ℝ)^d)⁻¹) : ℝ) • limit)) := by
  intro A
  let μ j := rootedSignedLaw b d p (rates j)
  let P (j : ℕ) (x : Space d) := star (∫ z, fluxObservedSlotTest (B := B) L M K h rank
    (ε j) k (.inl a) (Z j) (F j) x z ∂μ j)
  let V₀ := rootedDartPosition (.inl a)
  let W j := ∫ x, ψ (spatialMeshCorner (ε j*B) x + ε j • V₀) * P j x
  have hp (j : ℕ) : 0 < (rates j : ℝ) := by rw [hrate]; exact pow_pos (hε j) _
  have hmF (j : ℕ) : Measurable (F j) := by
    rw [show F j = fun z => (observedAffineCoreCoefficient (B := B) L M K h a i (H j a) z : ℂ)
      from funext (hF j)]
    exact Complex.continuous_ofReal.measurable.comp
      ((measurable_positiveObservedCoreDepartureDisplacement (B := B) L M K h a i).add (hH j a))
  have hm (j : ℕ) : Measurable (P j) := continuous_star.measurable.comp
    (measurable_fluxObservedSlotExpectation (B := B) L M K h rank p (rates j) (ε j) k
      (.inl a) (Z j) (F j))
  let M₀ := Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1) * C₀
  have hM₀ : 0 ≤ M₀ := mul_nonneg (Real.sqrt_nonneg _) hC₀
  have hP (j : ℕ) (x : Space d) : ‖P j x‖ ≤ M₀ := by
    dsimp only [P,M₀]
    rw [norm_star]
    exact (norm_integral_fluxObservedSlotTest_le (B := B) L M K h rank hr hb p (rates j) (ε j) (hε j)
      (hrate j) k (.inl a) (Z j) (hZ j) (hZb j) (F j) (hmF j) (hFi j) x).trans
      (mul_le_mul_of_nonneg_left (hC j) (Real.sqrt_nonneg _))
  have hFroz (j : ℕ) : W j = ((B : ℝ)^d : ℝ) • (((ε j)^d : ℝ) • ∑ q ∈ Q j, A j q) := by
    unfold W P V₀
    refine (fluxObservedSlot_frozen_integral_eq_sum (B := B) L M K h p rank (rates j) (ε j) (hε j)
      k (.inl a) (Z j) (F j) (Q j) ψ (hQ j)).trans ?_
    congr 2
    apply Finset.sum_congr rfl
    intro q _
    simp_rw [hF j]
    exact congrArg (fun w : ℂ => ψ (ε j • rootedDartPosition (.inl (shiftState (cellOffset B q) a))) * star w)
      (fluxObservedAffineSlot_reindex (B := B) L M K h p rank hr hb (rates j) (hp j)
        (ε j) k a i (Z j) (H j) (hHcov j) (J j) (hJ j) q ref)
  have hvol (j : ℕ) : (∫ x, ψ x * P j x) = ∫ x, ψ x * P j x ∂volume.restrict V := by
    rw [← integral_indicator hV]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by by_cases hx : x ∈ V <;> simp [hx,hψV]
  let D := (C : ℝ) * (Real.sqrt d * (B : ℝ) + ‖V₀‖) * M₀ *
    volume.real (Metric.closedBall (0 : Space d) (R+Real.sqrt d+‖V₀‖))
  have hB : 0 < (B : ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
  have hσ : Tendsto (fun j => ε j * (B : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hlim.mul_const (B : ℝ)
  have he : ∀ᶠ j in atTop,
      ‖W j - fluxObservedSpatialPairing (B := B) L M K h rank p (rates j) (ε j) k
          (.inl a) (Z j) (F j) (volume.restrict V) ψ‖ ≤ D * ε j := by
    filter_upwards [hlim.eventually_lt_const zero_lt_one,hσ.eventually_lt_const zero_lt_one] with j hj hσj
    have hh := physicalFlux_offset_mesh_test_error (ε j) (ε j*B) (hε j).le hj.le
      (mul_pos (hε j) hB) hσj.le V₀ (P j) ψ (hm j) M₀ hM₀ (hP j) hψ R hR
    change ‖W j - (∫ x, ψ x * P j x)‖ ≤ _ at hh
    rw [hvol] at hh
    exact hh.trans_eq (by unfold D; ring)
  have hD : Tendsto (fun j => D*ε j) atTop (𝓝 0) := by simpa only [mul_zero] using hlim.const_mul D
  have hz : Tendsto (fun j => W j - fluxObservedSpatialPairing (B := B) L M K h rank p
        (rates j) (ε j) k (.inl a) (Z j) (F j) (volume.restrict V) ψ) atTop (𝓝 0) :=
    squeeze_zero_norm' he hD
  have hl := hz.add hW
  simp only [sub_add_cancel,zero_add] at hl
  have hb₀ : ((B : ℝ)^d) ≠ 0 := (pow_pos hB d).ne'
  have ht := hl.const_smul (((B : ℝ)^d)⁻¹)
  simpa only [hFroz,smul_smul,← mul_assoc,inv_mul_cancel₀ hb₀,one_mul] using ht

end LorentzMirror.Homogenization
