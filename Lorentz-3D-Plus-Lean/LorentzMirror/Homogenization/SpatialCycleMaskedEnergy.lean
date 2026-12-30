import LorentzMirror.Homogenization.SpatialCyclePairing

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

private theorem normalizedMaskedIntegral_le
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [Fintype A]
    [MeasurableSingletonClass A] (μ : Measure Ω) [IsFiniteMeasure μ]
    (R : Ω → A) (hR : Measurable R) (β : A → Bool) (S : A → ℂ) (E : ℝ)
    (h : ∀ c : A → ℂ, (∀ i, ‖c i‖ ≤ 1) → (∀ i, β i = false → c i = 0) →
      ‖∑ i, c i * S i‖ ≤ E) :
    (∫ z, ‖if β (R z) then S (R z) / (μ.real {u | R u = R z} : ℂ) else 0‖ ∂μ) ≤ E := by
  let mass (i : A) := μ.real {u | R u = i}
  let c (i : A) := if β i = true ∧ mass i ≠ 0 then star (S i) / (‖S i‖ : ℂ) else 0
  let G (i : A) := ‖if β i then S i / (mass i : ℂ) else 0‖
  have hcb (i : A) : ‖c i‖ ≤ 1 := by
    by_cases hi : β i = true ∧ mass i ≠ 0
    · rw [show c i = _ from if_pos hi,norm_div,norm_star,Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
      by_cases hnorm : ‖S i‖ = 0 <;> simp [hnorm]
    · simp [c,hi]
  have hcz (i : A) (hi : β i = false) : c i = 0 := by simp [c,hi]
  have hsum (i : A) : c i * S i = ((mass i * G i : ℝ) : ℂ) := by
    by_cases hb : β i = true
    · by_cases hm : mass i = 0
      · simp [c,hm]
      · rw [show c i = _ from if_pos ⟨hb,hm⟩, div_mul_eq_mul_div,mul_comm (star (S i)),
          Complex.star_def,Complex.mul_conj']
        have hg : mass i * G i = ‖S i‖ := by
          change mass i * ‖if β i then S i / (mass i : ℂ) else 0‖ = _
          rw [if_pos hb,norm_div,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ mass i from measureReal_nonneg),
            mul_comm,div_mul_cancel₀ _ hm]
        rw [hg]
        by_cases hz : ‖S i‖ = 0
        · simp [hz]
        · rw [pow_two,mul_div_cancel_right₀ _ (by exact_mod_cast hz)]
    · have hf : β i = false := Bool.eq_false_iff.mpr hb
      simp [c,G,hf]
  have hs := h c hcb hcz
  simp_rw [hsum,← Complex.ofReal_sum] at hs
  have hnonneg : 0 ≤ ∑ i, mass i * G i :=
    Finset.sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg (norm_nonneg _)
  rw [Complex.norm_real,Real.norm_of_nonneg hnonneg] at hs
  have hG : Measurable G := measurable_of_finite G
  have hGi : Integrable G (μ.map R) := Integrable.of_finite
  calc
    _ = ∫ i, G i ∂μ.map R := (integral_map hR.aemeasurable hG.aestronglyMeasurable).symm
    _ = ∑ i, mass i * G i := by
      rw [integral_fintype hGi]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_eq_mul,measureReal_def,Measure.map_apply hR (measurableSet_singleton i)]
      rfl
    _ ≤ E := hs

set_option maxHeartbeats 450000 in
/-- The normalized cycle integral has vanishing mean on true cycle
atoms, uniformly over arbitrary finer finite partitions. -/
theorem PhysicalCycle.normalizedCycle_integral_norm_le
    {P A : Type*} [Fintype P] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (C : PhysicalCycle d) (D : DeparturePartition b d P A) (L M K slope : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2)
    (k : Space d) (Z : RootedSignedSample b d → ℂ)
    (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1) (x : Space d)
    (β : A → Bool)
    (hsupp : ∀ z, β (D.positive (B := B) L M K slope z) = true →
      C.presentReadout (B := B) L M K slope (forgetRootedCuts z)
        (fun a => positiveObservedOutgoing (B := B) L M K slope a z)) :
    (∫ z, ‖if β (D.zero (B := B) L M K slope z) then
      ∑ i ∈ Finset.range C.length, C.sign i * normalizedDepartureSlotField (B := B)
        D L M K slope rank p rate ε k (.inl (C.slot i)) Z (x,z) else 0‖
        ∂zeroObservedLaw b d p rank) ≤
      (C.length : ℝ) * (Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1) *
        Real.sqrt ((positiveObservedLaw b d p rate rank).real (C.badHeads (B := B) L M K slope))) := by
  let μ := zeroObservedLaw b d p rank
  let R := D.zero (B := B) L M K slope
  let mass (i : A) := μ.real {z | R z = i}
  let U (i : ℕ) (a : A) := spatialDepartureAtomExpectation (B := B)
    D L M K slope rank p rate ε k (.inl (C.slot i)) Z (x,a)
  let S (a : A) := ∑ i ∈ Finset.range C.length, C.sign i * U i a
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (rootedZeroSignedLaw b d p) := by unfold rootedZeroSignedLaw; infer_instance
  let _ : IsFiniteMeasure μ := by unfold μ zeroObservedLaw; infer_instance
  have hc (c : A → ℂ) (hcb : ∀ i, ‖c i‖ ≤ 1) (hcz : ∀ i, β i = false → c i = 0) :
      ‖∑ i, c i * S i‖ ≤ (C.length : ℝ) * (Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1) *
        Real.sqrt ((positiveObservedLaw b d p rate rank).real (C.badHeads (B := B) L M K slope))) := by
    have h := C.norm_spatialDeparturePairing_le (B := B) D L M K slope rank hr hb p rate ε hε hrate
      k Z hZ hZb x c 1 zero_le_one hcb (fun z hz => hsupp z
        (by cases he : β (D.positive (B := B) L M K slope z) with
          | false => exact (hz (hcz _ he)).elim
          | true => rfl))
    change ‖∑ i, c i * (∑ j ∈ Finset.range C.length, C.sign j * U j i)‖ ≤ _
    simp_rw [Finset.mul_sum, ← mul_assoc (c _) (C.sign _), mul_comm (c _) (C.sign _), mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    simpa only [U,one_pow,mul_one] using h
  refine le_trans (le_of_eq ?_) (normalizedMaskedIntegral_le μ R
    (D.measurable_zero (B := B) L M K slope) β S _ hc)
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  change ‖if β (R z) then ∑ i ∈ Finset.range C.length, C.sign i * (U i (R z) / (mass (R z) : ℂ))
    else 0‖ = ‖if β (R z) then S (R z) / (mass (R z) : ℂ) else 0‖
  simp only [← mul_div_assoc,← Finset.sum_div,S]

end LorentzMirror.Homogenization
