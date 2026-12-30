import LorentzMirror.Homogenization.SourceHarmonicSlices

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Homogenization

variable {d B b : ℕ} [NeZero B] [NeZero b]

/-- The two real coordinate components of the physical slope-to-flux
map, in the complex convention of the common wave. -/
def sourceComplexConstitutive (Q : PhysicalSlope d →ₗ[ℝ] PhysicalSlope d)
    (v : Fin d → ℂ) (i : Fin d) : ℂ :=
  (Q (fun j => (v j).re) i : ℂ) + (Q (fun j => (v j).im) i : ℂ) * Complex.I

/-- The physical affine current pairing of a complex slice is the
complexification of the same real map on its actual anchor slope. -/
theorem sourceConstitutiveIdentity
    (L M K h p : ℝ) (rank : State d → ℕ)
    (A : WalkCellPort d B → Fin d → RootedZeroSignedSample b d → ℝ)
    (hA : ∀ a i, MemLp (A a i) 2 (zeroObservedLaw b d p rank))
    (Q : PhysicalSlope d →ₗ[ℝ] PhysicalSlope d)
    (hQ : ∀ P, Q (sourceHarmonicSlope L M K h p rank P) = sourceHarmonicFlux L M K h p rank A hA P)
    (F : RootedZeroSignedSample b d → Site d → ℂ)
    (w : RootedZeroSignedSample b d → State d → ℂ)
    (hw₂ : ∀ a, MemLp (fun z => w z a) 2 (zeroObservedLaw b d p rank))
    (hF : ∀ j : Fin d, Integrable (fun z =>
      F z (zeroObservedAnchorSite (B := B) L M K h (anchorCellUnit j) z) -
        F z (zeroObservedAnchorSite (B := B) L M K h 0 z)) (zeroObservedLaw b d p rank))
    (hSlice : ∀ (c : ℂ →L[ℝ] ℝ),
      ∃ P : sourceHarmonicIncidences (B := B) (b := b) L M K h p rank,
        (∀ z a, P.val.2 z a = c (w z a)) ∧
        ∀ j, sourceHarmonicSlope L M K h p rank P j =
          zeroObservedAnchorSlope (B := B) L M K h p rank (fun z t => c (F z t)) j)
    (i : Fin d) :
    let μ := zeroObservedLaw b d p rank
    let σ j := (∫ z, F z (zeroObservedAnchorSite (B := B) L M K h (anchorCellUnit j) z) -
      F z (zeroObservedAnchorSite (B := B) L M K h 0 z) ∂μ)/(B:ℂ)
    ((2*(B:ℝ)^d)⁻¹ : ℝ) • (∑ a : WalkCellPort d B,
      ∫ z, w z (walkCellState 0 a) * (A a i z : ℂ) ∂μ) = sourceComplexConstitutive Q σ i := by
  intro μ σ
  have hI (a : WalkCellPort d B) : Integrable (fun z => w z (walkCellState 0 a) * (A a i z : ℂ)) μ :=
    (hw₂ _).integrable_mul ((Complex.ofRealCLM.comp_memLp' (hA a i)))
  have hpair (c : ℂ →L[ℝ] ℝ) (hc : ∀ (v : ℂ) (r : ℝ), c (v * (r:ℂ)) = c v * r) :
      c (((2*(B:ℝ)^d)⁻¹ : ℝ) • (∑ a : WalkCellPort d B,
        ∫ z, w z (walkCellState 0 a) * (A a i z : ℂ) ∂μ)) = Q (fun j => c (σ j)) i := by
    obtain ⟨P,hP,hS⟩ := hSlice c
    have hσ (j : Fin d) : c (σ j) = sourceHarmonicSlope L M K h p rank P j := by
      rw [hS]
      unfold σ zeroObservedAnchorSlope
      have hc' (v : ℂ) : c (v/(B:ℂ)) = c v / (B:ℝ) := by
        rw [div_eq_mul_inv,div_eq_mul_inv,← Complex.ofReal_natCast,← Complex.ofReal_inv,hc]
      rw [hc',← c.integral_comp_comm (hF j)]
      simp only [zeroObservedAnchorIncrement,map_sub]
    simp only [hσ,hQ,map_smul,map_sum]
    unfold sourceHarmonicFlux
    change (2*(B:ℝ)^d)⁻¹ * (∑ a : WalkCellPort d B,
      c (∫ z, w z (walkCellState 0 a) * (A a i z : ℂ) ∂μ)) =
        (2*(B:ℝ)^d)⁻¹ * (∑ a : WalkCellPort d B,
          ∫ z, P.val.2 z (walkCellState 0 a) * A a i z ∂μ)
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [← c.integral_comp_comm (hI a)]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by simp only [Function.comp_apply,hc,hP]
  apply Complex.ext
  · have h := hpair Complex.reCLM (fun v r => by simp [Complex.mul_re,mul_comm])
    simpa [sourceComplexConstitutive] using h
  · have h := hpair Complex.imCLM (fun v r => by simp [Complex.mul_im,mul_comm])
    simpa [sourceComplexConstitutive] using h

/-- Real matrix coefficients commute with conjugation in the complex
weak pairing. -/
theorem star_sourceComplexConstitutive_eq_sum (Q : PhysicalSlope d →ₗ[ℝ] PhysicalSlope d)
    (v : Fin d → ℂ) (i : Fin d) : star (sourceComplexConstitutive Q v i) =
      ∑ j, (Q (physicalSlopeUnit j) i : ℂ) * star (v j) := by
  have hQ (u : PhysicalSlope d) : Q u i = ∑ j, Q (physicalSlopeUnit j) i * u j := by
    have hu : (∑ j, u j • physicalSlopeUnit j) = u := by
      ext j
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · simp [physicalSlopeUnit]
      · intro l _ hl
        simp [physicalSlopeUnit,Pi.single_eq_of_ne hl.symm]
      · simp
    conv_lhs => rw [← hu]
    simp [map_sum,Finset.sum_apply,Pi.smul_apply,mul_comm]
  unfold sourceComplexConstitutive
  rw [hQ,hQ]
  push_cast
  rw [Finset.sum_mul,← Finset.sum_add_distrib,star_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

/-- Substitute the physical constitutive law in the scalar flux test.
The pairing and its half-cell-volume factor are those of the (32)
extraction. The right side is the tested anchor slope matrix pairing. -/
theorem sourceTestedConstitutivePair
    (τ : Measure (Space d)) [IsFiniteMeasure τ]
    (μ : Measure (RootedZeroSignedSample b d)) [IsFiniteMeasure μ]
    (w : WalkCellPort d B → Lp ℂ 2 (τ.prod μ))
    (A : WalkCellPort d B → Fin d → RootedZeroSignedSample b d → ℝ)
    (hA : ∀ a i, MemLp (A a i) 2 μ)
    (Q : PhysicalSlope d →ₗ[ℝ] PhysicalSlope d) (σ : Space d → Fin d → ℂ)
    (hσ : ∀ j, Integrable (fun x => σ x j) τ)
    (hEq : ∀ᵐ x ∂τ, ∀ i, ((2*(B:ℝ)^d)⁻¹ : ℝ) • (∑ a : WalkCellPort d B,
      ∫ z, w a (x,z) * (A a i z : ℂ) ∂μ) = sourceComplexConstitutive Q (σ x) i)
    (ψ : Fin d → Space d → ℝ) (hψ : ∀ i, Measurable (ψ i)) (C : ℝ)
    (hC : ∀ i x, |ψ i x| ≤ C) :
    (2:ℂ)⁻¹ * ((((B:ℝ)^d)⁻¹ : ℝ) • ∑ i, ∑ a : WalkCellPort d B,
      ∫ z, star (w a z) * ((ψ i z.1 : ℂ) * star (A a i z.2 : ℂ)) ∂τ.prod μ) =
    ∑ i, ∑ j, (Q (physicalSlopeUnit j) i : ℂ) * (∫ x, (ψ i x : ℂ) * star (σ x j) ∂τ) := by
  let c : ℝ := (2*(B:ℝ)^d)⁻¹
  let f i a (z : Space d × RootedZeroSignedSample b d) :=
    (ψ i z.1 : ℂ) * star (w a z * (A a i z.2 : ℂ))
  have hf (i : Fin d) (a : WalkCellPort d B) : Integrable (f i a) (τ.prod μ) := by
    have hAC : MemLp (fun z => (A a i z : ℂ)) 2 μ := Complex.ofRealCLM.comp_memLp' (hA a i)
    have hAp : MemLp (fun z : Space d × RootedZeroSignedSample b d => (A a i z.2 : ℂ)) 2 (τ.prod μ) := by
      change MemLp ((fun z => (A a i z : ℂ)) ∘ Prod.snd) 2 (τ.prod μ)
      apply MemLp.comp_of_map _ measurable_snd.aemeasurable
      rw [Measure.map_snd_prod]
      exact hAC.smul_measure (measure_ne_top _ _)
    have hi := (Lp.memLp (w a)).integrable_mul hAp
    have hc : Integrable (fun z : Space d × RootedZeroSignedSample b d => star (w a z * (A a i z.2 : ℂ)))
        (τ.prod μ) := Complex.conjCLE.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hi
    apply hc.bdd_mul (f := fun z => (ψ i z.1 : ℂ)) (Complex.continuous_ofReal.measurable.comp
      ((hψ i).comp measurable_fst)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by simpa using hC i z.1
  have hF (i : Fin d) (a : WalkCellPort d B) :
      (∫ z, star (w a z) * ((ψ i z.1 : ℂ) * star (A a i z.2 : ℂ)) ∂τ.prod μ) =
      ∫ x, (ψ i x : ℂ) * star (∫ z, w a (x,z) * (A a i z : ℂ) ∂μ) ∂τ := by
    calc
      _ = ∫ z, f i a z ∂τ.prod μ := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => by simp [f,star_mul]; ring
      _ = _ := by
        rw [integral_prod _ (hf i a)]
        simp only [f,integral_const_mul,Complex.star_def,integral_conj]
  have hi (i : Fin d) (a : WalkCellPort d B) : Integrable
      (fun x => (ψ i x : ℂ) * star (∫ z, w a (x,z) * (A a i z : ℂ) ∂μ)) τ := by
    have h := (hf i a).integral_prod_left
    simpa only [f,integral_const_mul,Complex.star_def,integral_conj] using h
  have hj (i j : Fin d) : Integrable (fun x => (ψ i x : ℂ) * star (σ x j)) τ := by
    have hs : Integrable (fun x => star (σ x j)) τ :=
      Complex.conjCLE.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp (hσ j)
    refine hs.bdd_mul (c := C) (Complex.continuous_ofReal.measurable.comp (hψ i)).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by simpa using hC i x
  have hN (i : Fin d) : (c:ℂ) * (∑ a : WalkCellPort d B,
      ∫ x, (ψ i x : ℂ) * star (∫ z, w a (x,z) * (A a i z : ℂ) ∂μ) ∂τ) =
        ∑ j, (Q (physicalSlopeUnit j) i : ℂ) * (∫ x, (ψ i x : ℂ) * star (σ x j) ∂τ) := by
    rw [← integral_finsetSum _ (fun a _ => hi i a),← integral_const_mul]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun j _ => (hj i j).const_mul _)]
    apply integral_congr_ae
    filter_upwards [hEq] with x hx
    have he := congrArg (star : ℂ → ℂ) (hx i)
    have hc' : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
    change star ((c:ℂ) * ∑ a, ∫ z, w a (x,z) * (A a i z : ℂ) ∂μ) = _ at he
    rw [star_mul,star_sum,hc',mul_comm] at he
    rw [← Finset.mul_sum,← mul_assoc,mul_comm (c:ℂ),mul_assoc,he,
      star_sourceComplexConstitutive_eq_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [hF]
  simp only [Complex.real_smul,← mul_assoc]
  have hc : (2:ℂ)⁻¹ * ↑(((B:ℝ)^d)⁻¹) = (c:ℂ) := by
    push_cast [c]
    field_simp [show (B:ℂ) ≠ 0 by exact_mod_cast NeZero.ne B]
  rw [hc,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hN i

/-- The tested slope pairing is the scalar spatial pairing of the
conditional anchor mean. This retains the original factor `1/B`. -/
theorem testedAnchorSlope_pairing_fubini
    (τ : Measure (Space d)) [IsFiniteMeasure τ]
    (μ : Measure (RootedZeroSignedSample b d)) [IsFiniteMeasure μ]
    (Δ : Space d × RootedZeroSignedSample b d → ℂ) (hΔ : Integrable Δ (τ.prod μ))
    (ψ : Space d → ℂ) (hψ : Measurable ψ) (C : ℝ) (hC : ∀ x, ‖ψ x‖ ≤ C) :
    (∫ v, ψ v.1 * star (Δ v / (B:ℂ)) ∂τ.prod μ) =
      ∫ x, ψ x * star ((∫ z, Δ (x,z) ∂μ) / (B:ℂ)) ∂τ := by
  have hI : Integrable (fun v => star (Δ v / (B:ℂ))) (τ.prod μ) := by
    apply Complex.conjCLE.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
    exact hΔ.div_const _
  have h := hI.bdd_mul (hψ.comp measurable_fst).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v : Space d × RootedZeroSignedSample b d => hC v.1)
  change Integrable (fun v : Space d × RootedZeroSignedSample b d => ψ v.1 * star (Δ v / (B:ℂ))) (τ.prod μ) at h
  rw [integral_prod _ h]
  simp only [Complex.star_def,integral_const_mul,integral_conj,integral_div]

/-- Combine the original complex flux pairing and all tested slope
coordinates into the second-derivative pairing of the anchor limit. -/
theorem sourceWeakFlux_secondDerivative_test
    (τ : Measure (Space d)) [IsFiniteMeasure τ]
    (μ : Measure (RootedZeroSignedSample b d)) [IsFiniteMeasure μ]
    (w : WalkCellPort d B → Lp ℂ 2 (τ.prod μ))
    (A : WalkCellPort d B → Fin d → RootedZeroSignedSample b d → ℝ)
    (hA : ∀ a i, MemLp (A a i) 2 μ)
    (Q : PhysicalSlope d →ₗ[ℝ] PhysicalSlope d)
    (Δ : Fin d → Space d × RootedZeroSignedSample b d → ℂ)
    (hΔ : ∀ j, Integrable (Δ j) (τ.prod μ))
    (hEq : ∀ᵐ x ∂τ, ∀ i, ((2*(B:ℝ)^d)⁻¹ : ℝ) • (∑ a : WalkCellPort d B,
      ∫ z, w a (x,z) * (A a i z : ℂ) ∂μ) =
        sourceComplexConstitutive Q (fun j => (∫ z, Δ j (x,z) ∂μ)/(B:ℂ)) i)
    (ψ : Fin d → Space d → ℝ) (hψ : ∀ i, Measurable (ψ i)) (C : ℝ) (hC : ∀ i x, |ψ i x| ≤ C)
    (Dψ : Fin d → Fin d → Space d → ℂ) (u : Space d → ℂ)
    (hSlope : ∀ i j, (∫ v, (ψ i v.1 : ℂ) * star (Δ j v / (B:ℂ)) ∂τ.prod μ) =
      ∫ x, Dψ i j x * star (u x) ∂τ) :
    (2:ℂ)⁻¹ * ((((B:ℝ)^d)⁻¹ : ℝ) • ∑ i, ∑ a : WalkCellPort d B,
      ∫ z, star (w a z) * ((ψ i z.1 : ℂ) * star (A a i z.2 : ℂ)) ∂τ.prod μ) =
    ∑ i, ∑ j, (Q (physicalSlopeUnit j) i : ℂ) * (∫ x, Dψ i j x * star (u x) ∂τ) := by
  let σ (x : Space d) (j : Fin d) := (∫ z, Δ j (x,z) ∂μ)/(B:ℂ)
  have hσ j : Integrable (fun x => σ x j) τ := (hΔ j).integral_prod_left.div_const _
  rw [sourceTestedConstitutivePair τ μ w A hA Q σ hσ hEq ψ hψ C hC]
  have hF (i j : Fin d) := testedAnchorSlope_pairing_fubini (B := B) τ μ (Δ j) (hΔ j) (fun x => (ψ i x:ℂ))
    (Complex.continuous_ofReal.measurable.comp (hψ i)) C (fun x => by simpa using hC i x)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← hSlope i j, hF i j]

end LorentzMirror.Homogenization
