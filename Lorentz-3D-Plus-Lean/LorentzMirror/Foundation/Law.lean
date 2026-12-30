import LorentzMirror.Foundation.Model
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProductMeasure

open MeasureTheory
open scoped ENNReal

namespace LorentzMirror

instance (d : ℕ) : MeasurableSpace (Matching d) := ⊤

instance (d : ℕ) : MeasurableSingletonClass (Matching d) := ⟨fun _ => trivial⟩

noncomputable def uniformMatching (d : ℕ) : Measure (Matching d) :=
  Measure.uniformOfFinset Finset.univ

instance (d : ℕ) : IsProbabilityMeasure (uniformMatching d) where
  measure_univ := by
    classical
    rw [uniformMatching, Measure.uniformOfFinset_apply]
    simp [ENNReal.div_self, Fintype.card_ne_zero]

theorem uniformMatching_apply_singleton (m : Matching d) :
    uniformMatching d {m} = (Fintype.card (Matching d) : ℝ≥0∞)⁻¹ := by
  classical
  simp [uniformMatching]

/-- Total extension of the density parameter by clamping outside the probability range. -/
noncomputable def density (p : ℝ) : ℝ := min 1 (max 0 p)

theorem density_of_mem {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : density p = p := by
  simp [density, max_eq_right hp.1, min_eq_right hp.2]

noncomputable def siteLaw (d : ℕ) (p : ℝ) : Measure (Matching d) :=
  ENNReal.ofReal (1 - density p) • Measure.dirac (Matching.straight d) +
    ENNReal.ofReal (density p) • uniformMatching d

instance (d : ℕ) (p : ℝ) : IsProbabilityMeasure (siteLaw d p) where
  measure_univ := by
    have h₀ : 0 ≤ density p := le_min zero_le_one (le_max_left 0 p)
    have h₁ : density p ≤ 1 := min_le_left _ _
    simp only [siteLaw, Measure.add_apply, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr h₁) h₀, sub_add_cancel, ENNReal.ofReal_one]

theorem siteLaw_of_mem (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    siteLaw d p = ENNReal.ofReal (1 - p) • Measure.dirac (Matching.straight d) +
      ENNReal.ofReal p • uniformMatching d := by
  simp [siteLaw, density_of_mem hp]

/-- Product law of the original frozen matching field. -/
noncomputable def environmentLaw (d : ℕ) (p : ℝ) : Measure (Environment d) :=
  Measure.infinitePi (fun _ : Site d => siteLaw d p)

instance (d : ℕ) (p : ℝ) : IsProbabilityMeasure (environmentLaw d p) := by
  unfold environmentLaw
  infer_instance

theorem environmentLaw_map_restrict (p : ℝ) (sites : Finset (Site d)) :
    (environmentLaw d p).map (fun ω => sites.restrict ω) =
      Measure.pi (fun _ : sites => siteLaw d p) :=
  Measure.infinitePi_map_restrict _

theorem environmentLaw_map_eval (p : ℝ) (x : Site d) :
    (environmentLaw d p).map (fun ω => ω x) = siteLaw d p :=
  Measure.infinitePi_map_eval _ _

theorem measurable_step_in_environment (s : State d) :
    Measurable (fun ω : Environment d => step ω s) :=
  ((measurable_of_countable (fun m : Matching d => (s.1 + s.2.displacement,
    m s.2.opposite))).comp (measurable_pi_apply _))

theorem measurable_step (d : ℕ) :
    Measurable (fun z : Environment d × State d => step z.1 z.2) :=
  measurable_from_prod_countable_left measurable_step_in_environment

theorem measurable_stateAt (s : State d) (n : ℕ) :
    Measurable (fun ω : Environment d => stateAt ω s n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [stateAt_succ]
    exact (measurable_step d).comp (measurable_id.prodMk ih)

theorem measurable_position (hd : 0 < d) (n : ℕ) :
    Measurable (fun ω : Environment d => position ω hd n) :=
  measurable_fst.comp (measurable_stateAt (root hd) n)

theorem measurable_velocity (hd : 0 < d) (n : ℕ) :
    Measurable (fun ω : Environment d => velocity ω hd n) :=
  measurable_snd.comp (measurable_stateAt (root hd) n)

theorem measurableSet_nonreturning (s : State d) :
    MeasurableSet {ω : Environment d | Nonreturning ω s} := by
  have he : {ω : Environment d | Nonreturning ω s} =
      ⋂ n : ℕ, ⋂ _ : 0 < n, (fun ω : Environment d => stateAt ω s n) ⁻¹' {s}ᶜ := by
    ext ω
    simp [Nonreturning]
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
    measurable_stateAt s n (measurableSet_singleton s).compl

theorem measurableSet_escapeEvent (hd : 0 < d) : MeasurableSet (escapeEvent hd) :=
  measurableSet_nonreturning (root hd)

noncomputable def escapeLaw (p : ℝ) (hd : 0 < d) : Measure (Environment d) :=
  ProbabilityTheory.cond (environmentLaw d p) (escapeEvent hd)

theorem escapeLaw_isProbability (p : ℝ) (hd : 0 < d)
    (hA : environmentLaw d p (escapeEvent hd) ≠ 0) :
    IsProbabilityMeasure (escapeLaw p hd) :=
  ProbabilityTheory.cond_isProbabilityMeasure hA

end LorentzMirror
