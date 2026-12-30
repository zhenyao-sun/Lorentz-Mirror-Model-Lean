import LorentzMirror.Homogenization.PhysicalFluxDisplacementLaw
import LorentzMirror.Homogenization.PhysicalFluxSourceCurrentBudget

open Filter MeasureTheory
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

private theorem clipped_eLpNorm_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (D : Ω → ℝ) (hD : Measurable D) (M : ℝ) (hM : 0 < M) (A : ℝ≥0∞)
    (hA : (∫⁻ z, ENNReal.ofReal (|D z|^4) ∂μ) ≤ A)
    (ρ : ℝ) (hρ : 0 < ρ) (ht : (ENNReal.ofReal (M^2))⁻¹ * A ≤ ENNReal.ofReal (ρ^2)) :
    eLpNorm (fun z => D z - clipIncidenceCurrent M (D z)) 2 μ ≤ ENNReal.ofReal ρ := by
  have hm : Measurable (fun z => D z - clipIncidenceCurrent M (D z)) :=
    hD.sub ((lipschitz_clipIncidenceCurrent M).continuous.measurable.comp hD)
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp
  simp only [ENNReal.rpow_ofNat]
  rw [← lintegral_sq_ofReal_eq_eLpNorm_sq μ _ hm,← ENNReal.ofReal_pow hρ.le]
  refine le_trans ?_ ht
  have hh : Measurable (fun z => ENNReal.ofReal (|D z|^4)) :=
    ((continuous_abs.measurable.comp hD).pow_const 4).ennreal_ofReal
  calc
    _ ≤ ∫⁻ z, (ENNReal.ofReal (M^2))⁻¹ * ENNReal.ofReal (|D z|^4) ∂μ := by
      apply lintegral_mono
      intro z
      have he := ENNReal.ofReal_le_ofReal (sq_sub_clipIncidenceCurrent_le M hM (D z))
      rw [ENNReal.ofReal_div_of_pos (pow_pos hM 2),div_eq_mul_inv,mul_comm] at he
      exact he
    _ = _ := lintegral_const_mul _ hh
    _ ≤ _ := mul_le_mul' le_rfl hA

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The same bounded physical cylinder approximates the true
departing displacement under the positive and zero cut laws in
L². Both tails are paid by the checked original fourth moment. -/
theorem exists_rootedDisplacement_cylinderL2_near
    (L M K h p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0)) (a : State d) (i : Fin d)
    (A : ℝ≥0∞) (hAfin : A ≠ ∞)
    (hA : ∀ n, (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B)
      L M K h rank (.inl a) i 4 z) ∂rootedSignedLaw b d p (rates n)) ≤ A)
    (ρ : ℝ) (hρ : 0 < ρ) :
    let D := rootedCoreDepartureDisplacement (B := B) (b := b) L M K h rank a i
    let D₀ (z : RootedZeroSignedSample b d) := zeroCoreDepartureDisplacement (B := B) L M K h a i z.1
      (rootedZeroOutgoing (B := B) L M K h rank a z)
    ∃ C : ℝ, 0 < C ∧
      eLpNorm (fun z => D₀ z - clipIncidenceCurrent C (D₀ z)) 2
        (rootedZeroSignedLaw b d p) ≤ ENNReal.ofReal ρ ∧
      ∀ᶠ n in atTop, eLpNorm (fun z => D z - clipIncidenceCurrent C
        (zeroCoreDepartureDisplacement (B := B) L M K h a i (forgetRootedCuts z)
          (rootedInfiniteOutgoing (B := B) L M K h rank a z))) 2
        (rootedSignedLaw b d p (rates n)) ≤ ENNReal.ofReal (2*ρ) := by
  intro D D₀
  let μ n := rootedSignedLaw b d p (rates n)
  let ν := rootedZeroSignedLaw b d p
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ (n : ℕ) : IsProbabilityMeasure (μ n) := by unfold μ rootedSignedLaw; infer_instance
  have hD : Measurable D := measurable_rootedCoreDepartureDisplacement L M K h rank a i
  have hD₀ : Measurable D₀ := (measurable_zeroCoreDepartureDisplacement (B := B) L M K h a i).comp
    (measurable_fst.prodMk (measurable_rootedZeroOutgoing (B := B) L M K h rank hr a))
  have htail : Tendsto (fun m : ℕ => (ENNReal.ofReal ((m : ℝ)^2))⁻¹ * A) atTop (𝓝 0) := by
    have ht := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp
      ENNReal.tendsto_inv_nat_nhds_zero
    have hz : Tendsto (fun m : ℕ => (ENNReal.ofReal ((m : ℝ)^2))⁻¹) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_pow (Nat.cast_nonneg _),ENNReal.ofReal_natCast,ENNReal.inv_pow,
        zero_pow (by decide : (2 : ℕ) ≠ 0),Function.comp_def,ENNReal.rpow_ofNat] using ht
    simpa only [Function.comp_def,zero_mul] using ((ENNReal.continuous_mul_const hAfin).tendsto 0).comp hz
  obtain ⟨m,hm,hm'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (htail.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (pow_pos hρ 2))))).exists
  let C : ℝ := m
  have hC : 0 < C := Nat.cast_pos.mpr hm
  have hA₀ := rootedZeroDepartureDisplacement_fourth_le (B := B) L M K h p rank hr hb hmiss rates hpos hlim a i A hA
  have hA' (n : ℕ) : (∫⁻ z, ENNReal.ofReal (|D z|^4) ∂μ n) ≤ A := by
    have hh (z : RootedSignedSample b d) : |D z|^4 =
        rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inl a) i 4 z := by
      unfold D rootedCoreDepartureDisplacement rootedInfiniteFluxSlotMoment
      split
      · rfl
      · norm_num
    simpa only [hh] using hA n
  refine ⟨C,hC,clipped_eLpNorm_le ν D₀ hD₀ C hC A hA₀ ρ hρ hm'.le,?_⟩
  let P := clipIncidenceCurrent C ∘ D
  let G (z : RootedSignedSample b d) := clipIncidenceCurrent C
    (zeroCoreDepartureDisplacement (B := B) L M K h a i (forgetRootedCuts z)
      (rootedInfiniteOutgoing (B := B) L M K h rank a z))
  have hP : Measurable P := (lipschitz_clipIncidenceCurrent C).continuous.measurable.comp hD
  have hG : Measurable G := (lipschitz_clipIncidenceCurrent C).continuous.measurable.comp
    ((measurable_zeroCoreDepartureDisplacement (B := B) L M K h a i).comp
      (measurable_forgetRootedCuts.prodMk (measurable_rootedInfiniteOutgoing (B := B) L M K h rank a)))
  have hh := clippedCoreDepartureDisplacement_cylinderSqError_tendsto (B := B)
    L M K h p rank hb hmiss rates hpos hlim a i C hC.le
  simp_rw [← rootedInfiniteOutgoing_eq_arrowName] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (pow_pos hρ 2))] with n hn
  have hp : eLpNorm (P-G) 2 (μ n) ≤ ENNReal.ofReal ρ := by
    have hi : Integrable (fun z => ((P-G) z)^2) (μ n) :=
      Integrable.of_bound ((hP.sub hG).pow_const 2).aestronglyMeasurable ((C+C)^2)
        (Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
            (add_le_add (abs_clipIncidenceCurrent_le hC.le _) (abs_clipIncidenceCurrent_le hC.le _))) 2)
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp
    simp only [ENNReal.rpow_ofNat]
    rw [← lintegral_sq_ofReal_eq_eLpNorm_sq (μ n) _ (hP.sub hG),
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z => sq_nonneg _),
      ← ENNReal.ofReal_pow hρ.le]
    exact ENNReal.ofReal_le_ofReal hn.le
  change eLpNorm (D-G) 2 (μ n) ≤ _
  rw [show D-G = (D-P)+(P-G) by abel]
  refine (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
  rw [two_mul,ENNReal.ofReal_add hρ.le hρ.le]
  exact add_le_add (clipped_eLpNorm_le (μ n) D hD C hC A (hA' n) ρ hρ hm'.le) hp

end LorentzMirror.Homogenization
