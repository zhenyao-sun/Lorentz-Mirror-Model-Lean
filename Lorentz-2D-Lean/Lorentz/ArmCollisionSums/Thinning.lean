module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.ArmCollisionSums

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

variable {ι : Type*} [Fintype ι]

/-- The independent thinning draw, sampled separately from the field and nominations. -/
noncomputable def thinningLaw (ι : Type*) [Fintype ι] (p : Set.Icc (0 : ℝ) 1) :
    Measure (ι → Bool) :=
  Measure.pi fun _ => bernoulliMeasure true false p

instance (p : Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (thinningLaw ι p) := by
  unfold thinningLaw
  infer_instance

def keptPair (i j : ι) : Set (ι → Bool) := {keep | keep i = true ∧ keep j = true}

omit [Fintype ι] in
theorem measurableSet_keptPair (i j : ι) : MeasurableSet (keptPair i j) := by
  change MeasurableSet (((fun f : ι → Bool => f i) ⁻¹' ({true} : Set Bool)) ∩
    ((fun f : ι → Bool => f j) ⁻¹' ({true} : Set Bool)))
  exact ((measurableSet_singleton true).preimage (measurable_pi_apply i)).inter
    ((measurableSet_singleton true).preimage (measurable_pi_apply j))

omit [Fintype ι] in
/-- A diagonal consumes only one draw. Distinct indices consume two. -/
noncomputable def thinningPairWeight (p : Set.Icc (0 : ℝ) 1) (i j : ι) : ℝ :=
  @ite ℝ (i = j) (Classical.propDecidable _) p ((p : ℝ)^2)


theorem thinningLaw_real_keptPair (p : Set.Icc (0 : ℝ) 1) (i j : ι) :
    (thinningLaw ι p).real (keptPair i j) = thinningPairWeight p i j := by
  classical
  let S : Finset ι := {i, j}
  have hS : keptPair i j = (↑S : Set ι).pi (fun _ => {true}) := by
    ext keep
    simp [keptPair, S]
  have hp : bernoulliMeasure true false p {true} = (unitInterval.toNNReal p : ℝ≥0∞) :=
    bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true)
      (by simp) (by simp)
  rw [measureReal_def, hS, thinningLaw, Measure.pi_pi_finset]
  simp only [hp, Finset.prod_const, ENNReal.toReal_pow, ENNReal.coe_toReal]
  by_cases hij : i = j
  · simp [S, thinningPairWeight, hij]
  · simp [S, thinningPairWeight, hij]

theorem measureReal_collision_after_thinning {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p : Set.Icc (0 : ℝ) 1)
    (E : Set Ω) (i j : ι) :
    (μ.prod (thinningLaw ι p)).real (E ×ˢ keptPair i j) =
      μ.real E * thinningPairWeight p i j := by
  rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    thinningLaw_real_keptPair]


end Lorentz.ArmCollisionSums
