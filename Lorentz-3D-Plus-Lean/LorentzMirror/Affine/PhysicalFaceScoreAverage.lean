import LorentzMirror.Affine.PhysicalScoreError
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.UniformOn

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Affine

open Moments DirectedNetwork

theorem integral_uniform_finite {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A] (f : A → ℝ) :
    (∫ x, f x ∂uniformOn (Set.univ : Set A)) = (∑ x, f x)/(Fintype.card A : ℝ) := by
  have hμ : uniformOn (Set.univ : Set A) =
      ((Fintype.card A : ℝ≥0∞)⁻¹) • Measure.count := by
    ext t ht
    rw [uniformOn_univ, Measure.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hμ, integral_smul_measure, integral_count, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv, mul_comm]

variable {Ω Ξ A : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] {d : ℕ}
    (V : Ω → Moments.CutVolume d) (ω : Ω → Environment d) (core : Ω → Finset (Site d))
    (O : ∀ o, (V o).Orientation (ω o) (core o))
    (w : ∀ o, (V o).Arrow (ω o) (core o) (O o) → ℝ)
    (origin : Site d) (B : ℤ) (face : CutVolume.GridFace d)
    (index : ∀ o, A ≃ ↥(CutVolume.faceBonds (V o) origin B face)) (center : ℝ)

/-- Actual two-root physical face payoff on the environment and the
two uniform geometric face labels. -/
noncomputable def physicalCenteredFacePair (z : Ω × (A × A)) : ℝ :=
  (CutVolume.bondScore (V z.1) (ω z.1) (core z.1) (O z.1) (w z.1) (index z.1 z.2.1).val - center) *
  (CutVolume.bondScore (V z.1) (ω z.1) (core z.1) (O z.1) (w z.1) (index z.1 z.2.2).val - center)

/-- The actual square of the centered flux is the pair product
integrated over uniform physical bonds with replacement, with the
diagonal included. -/
theorem integral_centeredPhysicalFlux_sq (ν : Measure Ω) [IsFiniteMeasure ν]
    (hf : Integrable (physicalCenteredFacePair V ω core O w origin B face index center)
      (ν.prod (uniformOn (Set.univ : Set (A × A))))) :
    let U := fun o => CutVolume.actualGridFlux (V o) (ω o) (core o) (O o) origin B (w o) face /
      (Fintype.card A : ℝ) - center
    (∫ o, U o^2 ∂ν) =
      ∫ z, physicalCenteredFacePair V ω core O w origin B face index center z
        ∂ν.prod (uniformOn (Set.univ : Set (A × A))) := by
  intro U
  rw [integral_prod _ hf]
  apply integral_congr_ae
  exact ae_of_all _ fun o => by
    change U o^2 = ∫ y : A × A, physicalCenteredFacePair V ω core O w origin B face index center (o,y) ∂uniformOn Set.univ
    rw [integral_uniform_finite, Fintype.card_prod, Nat.cast_mul, ← sq, ← Finset.univ_product_univ,
      Finset.sum_product]
    exact CutVolume.centered_gridFlux_sq_eq_pair (V o) (ω o) (core o) (O o) origin B
      (w o) face center A (index o) (Fintype.card_pos.ne')

/-- The joint physical/ideal law can have infinite padding. Once its
physical pair projection is the marked measure times uniform face
sampling, only the bad event contributes to the comparison. -/
theorem annealed_physicalFlux_variance_of_coupling (ν : Measure Ω) [IsFiniteMeasure ν]
    (μ : Measure Ξ) [IsFiniteMeasure μ] (project : Ξ → Ω × (A × A))
    (hproject : Measurable project)
    (hlaw : μ.map project = ν.prod (uniformOn (Set.univ : Set (A × A))))
    (hf : Integrable (physicalCenteredFacePair V ω core O w origin B face index center)
      (ν.prod (uniformOn (Set.univ : Set (A × A)))))
    (Y : Ξ → ℝ) (hY : Integrable Y μ) (hc : (∫ x, Y x ∂μ) = 0)
    (bad : Set Ξ) (hb : MeasurableSet bad)
    (hagree : ∀ᵐ x ∂μ, x ∉ bad →
      physicalCenteredFacePair V ω core O w origin B face index center (project x) = Y x)
    (hL2 : MemLp (fun x => physicalCenteredFacePair V ω core O w origin B face index center (project x) - Y x)
      2 μ) :
    let U := fun o => CutVolume.actualGridFlux (V o) (ω o) (core o) (O o) origin B (w o) face /
      (Fintype.card A : ℝ) - center
    (∫ o, U o^2 ∂ν) ≤ √(μ.real bad) *
      √(∫ x, (physicalCenteredFacePair V ω core O w origin B face index center (project x) - Y x)^2 ∂μ) := by
  intro U
  let f := physicalCenteredFacePair V ω core O w origin B face index center
  have hmap : Integrable f (μ.map project) := hlaw ▸ hf
  have hX : Integrable (fun x => f (project x)) μ := hmap.comp_measurable hproject
  have h := affine_score_coupling_error (fun x => f (project x)) Y bad hb hX hY hL2 hagree
  rw [hc,sub_zero, ← integral_map hproject.aemeasurable hmap.aestronglyMeasurable, hlaw,
    ← integral_centeredPhysicalFlux_sq V ω core O w origin B face index center ν hf] at h
  exact (le_abs_self _).trans h

end LorentzMirror.Affine
