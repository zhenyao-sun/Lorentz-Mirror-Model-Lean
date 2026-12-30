import LorentzMirror.Homogenization.RootCharging
import LorentzMirror.Escape.Retention.CurrentEnergy
import Mathlib.Probability.Moments.Variance

open MeasureTheory Set Finset
open scoped Classical

namespace LorentzMirror.Homogenization

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Each simple route is counted once at an interval it uses. -/
noncomputable def routeUseCount {J : Type*} (S : Finset J) (uses : J → Set Ω) (ω : Ω) : ℝ :=
  ∑ j ∈ S, (uses j).indicator (fun _ => (1 : ℝ)) ω

private theorem integral_route_indicator_mul (μ : Measure Ω) [IsFiniteMeasure μ]
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * B.indicator (fun _ => (1 : ℝ)) ω ∂μ) =
      μ.real (A ∩ B) := by
  have he (ω : Ω) : A.indicator (fun _ => (1 : ℝ)) ω * B.indicator (fun _ => (1 : ℝ)) ω =
      (A ∩ B).indicator (fun _ => (1 : ℝ)) ω := by
    by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [indicator_apply, ha, hb]
  simp_rw [he]
  rw [integral_indicator (hA.inter hB), setIntegral_const]
  simp

private theorem measureReal_inter_le_sqrt_prod (μ : Measure Ω) [IsFiniteMeasure μ] (A B : Set Ω) :
    μ.real (A ∩ B) ≤ Real.sqrt (μ.real A) * Real.sqrt (μ.real B) := by
  have h1 := measureReal_mono (μ := μ) (inter_subset_left : A ∩ B ⊆ A)
  have h2 := measureReal_mono (μ := μ) (inter_subset_right : A ∩ B ⊆ B)
  have hn : 0 ≤ μ.real (A ∩ B) := ENNReal.toReal_nonneg
  have hs := mul_le_mul h1 h2 hn (measureReal_nonneg (μ := μ) (s := A))
  have h10 : 0 ≤ μ.real A := ENNReal.toReal_nonneg
  have h20 : 0 ≤ μ.real B := ENNReal.toReal_nonneg
  rw [← Real.sqrt_mul h10]
  exact (Real.le_sqrt hn (mul_nonneg h10 h20)).mpr (by simpa [pow_two] using hs)

/-- The second moment of the load on one physical interval is bounded by
the square of the sum of square roots of its route-use probabilities.
The routes can be arbitrarily dependent. -/
theorem routeUseCount_second_moment {J : Type*} (μ : Measure Ω) [IsFiniteMeasure μ]
    (S : Finset J) (uses : J → Set Ω) (hM : ∀ j ∈ S, MeasurableSet (uses j)) :
    (∫ ω, (routeUseCount S uses ω) ^ 2 ∂μ) ≤
      (∑ j ∈ S, Real.sqrt (μ.real (uses j))) ^ 2 := by
  have hi (j k : J) (hj : j ∈ S) (hk : k ∈ S) :
      Integrable (fun ω => (uses j).indicator (fun _ => (1 : ℝ)) ω *
        (uses k).indicator (fun _ => (1 : ℝ)) ω) μ := by
    have he (ω : Ω) : (uses j).indicator (fun _ => (1 : ℝ)) ω *
        (uses k).indicator (fun _ => (1 : ℝ)) ω =
        (uses j ∩ uses k).indicator (fun _ => (1 : ℝ)) ω := by
      by_cases ha : ω ∈ uses j <;> by_cases hb : ω ∈ uses k <;>
        simp [indicator_apply, ha, hb]
    simp_rw [he]
    exact (integrable_const _).indicator ((hM j hj).inter (hM k hk))
  unfold routeUseCount
  simp_rw [pow_two, sum_mul_sum]
  rw [integral_finsetSum _ (fun j hj => integrable_finsetSum _ fun k hk => hi j k hj hk)]
  apply sum_le_sum
  intro j hj
  rw [integral_finsetSum _ (fun k hk => hi j k hj hk)]
  apply sum_le_sum
  intro k hk
  rw [integral_route_indicator_mul μ (hM j hj) (hM k hk)]
  exact measureReal_inter_le_sqrt_prod μ _ _

/-- A uniform one-interval load estimate follows by comparing route-use
events to the respective route-radius events before summing. -/
theorem routeUseCount_second_moment_of_radius {J : Type*} (μ : Measure Ω)
    [IsFiniteMeasure μ] (S : Finset J) (uses far : J → Set Ω)
    (hM : ∀ j ∈ S, MeasurableSet (uses j)) (hU : ∀ j ∈ S, uses j ⊆ far j) :
    (∫ ω, (routeUseCount S uses ω) ^ 2 ∂μ) ≤
      (∑ j ∈ S, Real.sqrt (μ.real (far j))) ^ 2 := by
  refine (routeUseCount_second_moment μ S uses hM).trans ?_
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _) (sum_le_sum
    fun j hj => Real.sqrt_le_sqrt (measureReal_mono (hU j hj))) _

/-- Replacing each broken interval by at most two labelled jumps multiplies
the squared load bound by at most twice the overlap. -/
theorem splitInterval_load_energy {J E : Type*} [Fintype J] [Fintype E]
    (ends : J → Finset E) (load : J → ℝ) (overlap : ℕ)
    (htwo : ∀ j, (ends j).card ≤ 2)
    (hOverlap : ∀ e, (Finset.univ.filter fun j => e ∈ ends j).card ≤ overlap) :
    (∑ e : E, (∑ j : J, if e ∈ ends j then load j else 0) ^ 2) ≤
      (2 * overlap : ℝ) * ∑ j : J, (load j) ^ 2 := by
  let f (j : J) (e : E) : ℝ := if e ∈ ends j then load j else 0
  have hf (e : E) : (Finset.univ.filter fun j => f j e ≠ 0).card ≤ overlap := by
    refine (Finset.card_le_card ?_).trans (hOverlap e)
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, by by_contra h; exact hj.2 (if_neg h)⟩
  refine (LorentzMirror.Retention.current_superposition_energy f overlap hf).trans ?_
  have hsum (j : J) : (∑ e, (f j e) ^ 2) ≤ 2 * (load j) ^ 2 := by
    simp only [f, ite_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast htwo j) (sq_nonneg _)
  calc
    _ ≤ (overlap : ℝ) * ∑ j, 2 * (load j) ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hsum j) (by positivity)
    _ = _ := by rw [← mul_sum]; ring

end LorentzMirror.Homogenization
