import LorentzMirror.Homogenization.CircuitHolder
import LorentzMirror.Homogenization.TransportCoefficient

open Filter MeasureTheory Set
open scoped BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization

open Moments
noncomputable section
variable {d : ℕ}

/-- The exact unnormalized escape coordinate moment at positive
integer time, in the physical Palm terminal orientation. -/
def escapedTerminalCoordinateMoment (p : ℝ) (i : Fin d) (v : Port d) (n : ℕ) : ℝ :=
  p / ((n : ℝ)+1) *
    ∫ ω in {ω | Nonreturning ω (reverseState (0,v))},
      midpointCoordinateSq i (reverseState (0,v)) (n+1) ω ∂environmentLaw d p

theorem spatialPalmCoordinateEnergy_eq_abel (p : ℝ) (rate : I) (hr : 0 < (rate : ℝ))
    (i : Fin d) :
    spatialPalmCoordinateEnergy p rate i =
      (∑ v : Port d, ∑' n : ℕ, geometricTraceWeight (rate : ℝ) n *
        escapedTerminalCoordinateMoment p i v n) / 2 + spatialPalmCircuitEnergy p rate i := by
  rw [spatialPalmCoordinateEnergy_eq_trace_add_circuit rate hr i]
  congr 1
  have h (v : Port d) (n : ℕ) :
      geometricTraceWeight (rate : ℝ) n * escapedTerminalCoordinateMoment p i v n =
        p * (((1 - (rate : ℝ)) ^ n * (rate : ℝ)^2) *
          ∫ ω in {ω | Nonreturning ω (reverseState (0,v))},
            midpointCoordinateSq i (reverseState (0,v)) (n+1) ω ∂environmentLaw d p) := by
    unfold geometricTraceWeight escapedTerminalCoordinateMoment
    field_simp <;> ring
  simp_rw [h,tsum_mul_left,← Finset.mul_sum]
  ring

/-- The ordered limit of the original terminal energy is the same
variance appearing in the physical one-coordinate trace. The circuit
error is controlled by the actual moment input, with the box limit
taken first. -/
theorem predictionOrderedEnergy_of_endpoint (p θ v : ℝ) (hp : 0 < p) (hp₁ : p ≤ 1)
    (B b : ℕ) (hB : 0 < B) (hb : 2 ≤ b) (i : Fin d) (C : ℝ) (hC : 0 ≤ C)
    (hmoment : ∀ a : Port d, Tendsto (escapedTerminalCoordinateMoment p i a) atTop (𝓝 (θ*v)))
    (hM : ∀ (rate : I), 0 < (rate : ℝ) → (rate : ℝ) ≤ p → ∀ a : Port d,
      (∫ z, (infiniteCoordinateAt i 0 a z) ^ (41 / 40 : ℝ) ∂cutSampleLaw d p rate) ≤
        C * (rate : ℝ) ^ (-(1 / 40) : ℝ)) :
    HasOrderedEnergyLimit p B b i ((d : ℝ) * θ * v) := by
  let rate (r : ℝ) := Set.projIcc 0 1 zero_le_one r
  refine ⟨fun r => spatialPalmCoordinateEnergy p (rate r) i, ?_, ?_⟩
  · intro r hr hrp
    have hrate : (rate r : ℝ) = r := congrArg Subtype.val (Set.projIcc_of_mem (h := zero_le_one)
      (show r ∈ Icc (0:ℝ) 1 from ⟨hr.le, hrp.trans hp₁⟩))
    exact coordinateEnergy_tendsto_spatialPalm_geometric hp hB hb (rate r) (by rw [hrate]; exact hr) i
  · have h0 : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
    have h1 : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), r ≤ 1 :=
      (eventually_le_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
    have htrim := h0.and h1
    have hpalm := spatialPalmCircuitEnergy_tendsto_zero_of_moment hp.le hC i hM hp
    have hab := (tendsto_finsetSum Finset.univ fun a _ => geometricTrace_tendsto (hmoment a)).div_const 2
    have hlim : (∑ _ : Port d, θ*v)/2 = (d : ℝ)*θ*v := by
      simp [Port]
      ring
    rw [hlim] at hab
    have ht := hab.add hpalm
    rw [add_zero] at ht
    apply ht.congr'
    filter_upwards [htrim] with r hr
    have hrate : (rate r : ℝ) = r := congrArg Subtype.val (Set.projIcc_of_mem (h := zero_le_one)
      (show r ∈ Icc (0:ℝ) 1 from ⟨hr.1.le,hr.2⟩))
    rw [spatialPalmCoordinateEnergy_eq_abel p (rate r) (by rw [hrate]; exact hr.1) i,hrate]

/-- The physical change of scale takes the common plane-wave amplitude
to the exponential-clock amplitude at exactly the effective variance
used by the ordered energy. -/
theorem physicalAmplitude_eq_clockAmplitude
    (hd : 0 < d) (p θ D s : ℝ) (hp : 0 ≤ p) (hθ : 0 < θ) (hD : 0 ≤ D)
    (hs : 0 < s) (ξ : Space d) :
    ((d : ℝ)*θ) / ((d : ℝ)*θ + D*‖Real.sqrt (p/s) • ξ‖^2) =
      s / (s + effectiveVariance d p θ D * ‖ξ‖^2 / 2) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hθD : 0 < (d : ℝ)*θ := mul_pos hdR hθ
  have hpS := div_nonneg hp hs.le
  have hv : 0 ≤ effectiveVariance d p θ D := by unfold effectiveVariance; positivity
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hpS]
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  unfold effectiveVariance
  field_simp [hs.ne',hdR.ne',hθ.ne'] <;> ring

end
end LorentzMirror.Homogenization
