import LorentzMirror.Homogenization.RareRoot.SelectedRouteLoad
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory Filter Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

/-- A polynomially growing dyadic window can be controlled by a
double-exponential exceptional-height tail. -/
theorem ae_eventually_notMem_of_windowHeight
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (bad : ℕ → Set Ω)
    (C : ℝ≥0∞) (hC : C ≠ ∞) (m : ℕ)
    (hbad : ∀ k, μ (bad k) ≤ C * (2 : ℝ≥0∞)^(m*k) * ((1:ℝ≥0∞)/2)^(2^k)) :
    ∀ᵐ z ∂μ, ∀ᶠ k in atTop, z ∉ bad k := by
  have hlim : Tendsto (fun k : ℕ => (k : ℝ) / 2^k) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)
  have hgeom : ∀ᶠ k : ℕ in atTop, (m+1)*k ≤ 2^k := by
    have ht : 0 < (1:ℝ) / ((m:ℝ)+1) := by positivity
    filter_upwards [hlim.eventually (gt_mem_nhds ht)] with k hk
    have hp : 0 < (2:ℝ)^k := by positivity
    have hk' := (div_lt_div_iff₀ hp (show 0 < (m:ℝ)+1 by positivity)).mp hk
    have hkNat : k * (m+1) ≤ 1 * 2^k := by exact_mod_cast hk'.le
    simpa [Nat.mul_comm k, one_mul] using hkNat
  have hbound : ∀ᶠ k : ℕ in atTop, μ (bad k) ≤ C * ((1:ℝ≥0∞)/2)^k := by
    filter_upwards [hgeom] with k hk
    have hmk : ((1:ℝ≥0∞)/2)^(2^k) ≤ ((1:ℝ≥0∞)/2)^(m*k+k) := by
      apply pow_le_pow_right_of_le_one' (by norm_num)
      simpa [Nat.add_mul] using hk
    refine (hbad k).trans ((mul_le_mul' le_rfl hmk).trans ?_)
    rw [pow_add, ← mul_assoc, mul_assoc C, ← mul_pow]
    have hm : (2:ℝ≥0∞) * (1/2) = 1 := by
      rw [one_div, ENNReal.mul_inv_cancel] <;> norm_num
    rw [hm, one_pow, mul_one]
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbound
  let tail : ℕ → Set Ω := fun k => bad (N+k)
  have htail : (∑' k, μ (tail k)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum fun k =>
      (hN (N+k) (by omega)).trans
        (mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' (by norm_num) (by omega : k ≤ N+k))))
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top hC ((tsum_geometric_lt_top.mpr (by norm_num)).ne)
  filter_upwards [ae_eventually_notMem htail] with z hz
  obtain ⟨K, hK⟩ := eventually_atTop.1 hz
  exact eventually_atTop.2 ⟨N+K, fun k hk => by
    have hh := hK (k-N) (by omega)
    simpa [tail, Nat.add_sub_of_le (by omega : N ≤ k)] using hh⟩

/-- Simultaneous good ancestor heights on every listed actual anchor link
under the escaping, double-source signed law. The argument uses the
checked (1/\theta) marginals and requires no independence of the links. -/
theorem escapingDoubleSource_ae_windowHeight {B b d : ℕ} [NeZero B] [NeZero b]
    (hb : 1 < b) (L K M : ℕ) (h p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (a : State d) (rank : State d → ℕ)
    (hp : environmentLaw d p {ω | Nonreturning ω a} ≠ 0)
    (links : ℕ → Finset (Site d × Fin d)) (A m : ℕ)
    (hcard : ∀ k, (links k).card ≤ A * 2^(m*k))
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (w : ∀ (anchor : Site d) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r) :
    ∀ᵐ s ∂ProbabilityTheory.cond (rootedSignedLaw b d p rate)
      (rootedDoubleSourceProjection ⁻¹' escapingDoubleSource a rank),
      ∀ᶠ k in atTop, ∀ e ∈ links k,
        (s.1.1,s.1.2.1) ∉
          originalAnchorHeightBad (B := B) L M K h e.1 k ∪
          originalAnchorHeightBad (B := B) L M K h (e.1 + Port.displacement (e.2,true)) k := by
  let C := (A : ℝ≥0∞) * (environmentLaw d p {ω | Nonreturning ω a})⁻¹ * 8
  have hC : C ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp [hp])) (by norm_num)
  have hv := ae_eventually_notMem_of_windowHeight
    (ProbabilityTheory.cond (rootedSignedLaw b d p rate)
      (rootedDoubleSourceProjection ⁻¹' escapingDoubleSource a rank))
    (fun k => ⋃ e ∈ links k, {s | (s.1.1,s.1.2.1) ∈
      originalAnchorHeightBad (B := B) L M K h e.1 k ∪
      originalAnchorHeightBad (B := B) L M K h (e.1 + Port.displacement (e.2,true)) k})
    C hC m (fun k => by
      refine (escapingDoubleSource_anchorWindowHeightBad_le
        hb L K M h p rate hpos a rank hp (links k) k r hr w).trans ?_
      have hc : ((links k).card : ℝ≥0∞) ≤ A * 2^(m*k) := by exact_mod_cast hcard k
      calc
        _ ≤ ((A : ℝ≥0∞) * 2^(m*k)) *
            ((environmentLaw d p {ω | Nonreturning ω a})⁻¹ * (8 * ((1:ℝ≥0∞)/2)^(2^k))) :=
          mul_le_mul' hc (mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' hr _)))
        _ = C * 2^(m*k) * ((1:ℝ≥0∞)/2)^(2^k) := by unfold C; ac_rfl)
  filter_upwards [hv] with s hs
  simpa only [mem_iUnion, not_exists, mem_ofPred_eq] using hs

/-- The same simultaneous control on the actual uncut escaping geometry.
Absolute continuity transfers the full eventual window conclusion. -/
theorem originalRoutePalm_ae_windowHeight {B b d : ℕ} [NeZero B] [NeZero b]
    (hb : 1 < b) (L K M : ℕ) (h p : ℝ) (a : State d)
    (links : ℕ → Finset (Site d × Fin d)) (A m : ℕ)
    (hcard : ∀ k, (links k).card ≤ A * 2^(m*k))
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (w : ∀ (anchor : Site d) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r) :
    ∀ᵐ z ∂originalRoutePalm (b := b) p a, ∀ᶠ k in atTop, ∀ e ∈ links k,
      z ∉ originalAnchorHeightBad (B := B) L M K h e.1 k ∪
        originalAnchorHeightBad (B := B) L M K h (e.1 + Port.displacement (e.2,true)) k := by
  let μ := (gridDigitLaw b d).prod (markedEnvironmentLaw d p)
  let C : ℝ≥0∞ := A * 8
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by norm_num)
  have h := ae_eventually_notMem_of_windowHeight μ
    (fun k => ⋃ e ∈ links k, originalAnchorHeightBad (B := B) L M K h e.1 k ∪
      originalAnchorHeightBad (B := B) L M K h (e.1 + Port.displacement (e.2,true)) k)
    C hC m (fun k => by
      refine (measure_biUnion_finset_le _ _).trans ?_
      calc
        _ ≤ ∑ _ ∈ links k, (8 : ℝ≥0∞) * r^(2^k) := by
          apply Finset.sum_le_sum
          intro e _
          refine (measure_union_le _ _).trans ?_
          refine (add_le_add (originalAnchorHeightBad_le hb L K M h p e.1 k r hr w)
            (originalAnchorHeightBad_le hb L K M h p _ k r hr w)).trans ?_
          rw [← add_mul]
          norm_num
        _ ≤ C * 2^(m*k) * ((1:ℝ≥0∞)/2)^(2^k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hc : ((links k).card : ℝ≥0∞) ≤ A * 2^(m*k) := by exact_mod_cast hcard k
          refine (mul_le_mul' hc (mul_le_mul' le_rfl (pow_le_pow_left' hr _))).trans ?_
          change _ ≤ ((A : ℝ≥0∞) * 8) * 2^(m*k) * ((1:ℝ≥0∞)/2)^(2^k)
          exact le_of_eq (by ac_rfl))
  refine ProbabilityTheory.cond_absolutelyContinuous.ae_le ?_
  filter_upwards [h] with z hz
  simpa only [mem_iUnion, not_exists] using hz

end LorentzMirror.Homogenization
