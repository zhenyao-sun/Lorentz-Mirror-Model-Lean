import LorentzMirror.Homogenization.PhysicalFluxAffineCylinder

open Filter MeasureTheory
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

namespace RealDepartureCylinder

/-- A product of two observed coefficients uses their combined
physical chart. This is the bounded Hessian coefficient rule. -/
noncomputable def mul (F G : RealDepartureCylinder b d) : RealDepartureCylinder b d where
  labels := F.labels ∪ G.labels
  eval z := F.eval (z.1,fun a => z.2 ⟨a.val,Finset.mem_union_left _ a.property⟩) *
    G.eval (z.1,fun a => z.2 ⟨a.val,Finset.mem_union_right _ a.property⟩)
  measurable_eval := (F.measurable_eval.comp (measurable_fst.prodMk
    (measurable_pi_iff.mpr fun a =>
      (measurable_pi_apply (⟨a.val,Finset.mem_union_left _ a.property⟩ : ↥(F.labels ∪ G.labels))).comp
        measurable_snd))).mul (G.measurable_eval.comp (measurable_fst.prodMk
    (measurable_pi_iff.mpr fun a =>
      (measurable_pi_apply (⟨a.val,Finset.mem_union_right _ a.property⟩ : ↥(F.labels ∪ G.labels))).comp
        measurable_snd)))
  bound := F.bound * G.bound
  bounded z := by
    rw [abs_mul]
    have hf := F.bounded (z.1,fun a => z.2 ⟨a.val,Finset.mem_union_left _ a.property⟩)
    have hg := G.bounded (z.1,fun a => z.2 ⟨a.val,Finset.mem_union_right _ a.property⟩)
    exact mul_le_mul hf hg (abs_nonneg _) ((abs_nonneg _).trans hf)

theorem positive_mul (F G : RealDepartureCylinder b d) (L M K h : ℝ)
    (rank : State d → ℕ) :
    (F.mul G).positive (B := B) L M K h rank =
      F.positive (B := B) L M K h rank * G.positive (B := B) L M K h rank := rfl

theorem zero_mul (F G : RealDepartureCylinder b d) (L M K h : ℝ)
    (rank : State d → ℕ) :
    (F.mul G).zero (B := B) L M K h rank =
      F.zero (B := B) L M K h rank * G.zero (B := B) L M K h rank := rfl

end RealDepartureCylinder

private theorem real_eLpNorm_product_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Ω → ℝ) (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (f*g) 1 μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  change eLpNorm (fun z => f z * g z) 1 μ ≤ _
  simpa only [one_mul] using
    (eLpNorm_le_eLpNorm_mul_eLpNorm_of_enorm (p := 2) (q := 2) (r := 1) (· * ·) 1
      (fun hf hg => hf.mul hg) hf hg (Eventually.of_forall fun z => by
        simp only [one_mul,enorm_mul,le_refl]))

/-- The Hessian coefficient, a current times a displacement, is
approximable in L¹ from the very same L² local observations used
in the leading coefficient. No independence of the factors is used. -/
theorem currentDisplacement_cylinderL1_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (D J F G : Ω → ℝ)
    (hD : AEStronglyMeasurable D μ) (hJ : AEStronglyMeasurable J μ)
    (hF : AEStronglyMeasurable F μ) (hG : AEStronglyMeasurable G μ) :
    eLpNorm (D*J-F*G) 1 μ ≤
      eLpNorm (D-F) 2 μ * eLpNorm J 2 μ + eLpNorm F 2 μ * eLpNorm (J-G) 2 μ := by
  rw [show D*J-F*G = (D-F)*J + F*(J-G) by ring]
  exact (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 1)).trans
    (add_le_add (real_eLpNorm_product_le μ (D-F) J (hD.sub hF) hJ)
      (real_eLpNorm_product_le μ F (J-G) hF (hJ.sub hG)))

end LorentzMirror.Homogenization
