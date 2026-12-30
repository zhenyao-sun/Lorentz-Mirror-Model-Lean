module

public import Lorentz.LocalCounts.WindowCounts
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.LocalCounts

open MeasureTheory
open scoped BigOperators

/-- A deterministic cover turns a large count into at least one large covering count. -/
theorem bad_event_le_of_cover {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Y : Ω → ℝ) (X : J → Ω → ℝ)
    (a b : ℝ) (ha : 0 ≤ a) (cutoff : J → ℝ)
    (hcover : ∀ x, Y x ≤ a * ∑ j, X j x) (hcutoff : a * ∑ j, cutoff j < b) :
    μ.real {x | b ≤ Y x} ≤ ∑ j, μ.real {x | cutoff j ≤ X j x} := by
  classical
  let E (j : J) := {x | cutoff j ≤ X j x}
  refine (measureReal_mono (s₂ := ⋃ j ∈ (Finset.univ : Finset J), E j) ?_ (measure_ne_top μ _)).trans
    (measureReal_biUnion_finset_le _ E)
  intro x hx
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, E, Set.mem_ofPred_eq]
  by_contra! hn
  have hsum : ∑ j, X j x ≤ ∑ j, cutoff j := Finset.sum_le_sum fun j _ => (hn j).le
  exact (hx.trans (hcover x)).not_gt
    ((mul_le_mul_of_nonneg_left hsum ha).trans_lt hcutoff)

/-- The regularity input for backward comparisons at a fixed dyadic index. -/
def RegularAt (q : ℝ) (hq : 0 < q ∧ q < 1) (exponent : ℝ) (v : ℕ) : Prop :=
  ∀ u ≤ v, κ q hq u ≤ (2 : ℝ) ^ (exponent * (v - u : ℕ)) * κ q hq v

/-- The count mean from a deterministic trim-and-cover bound. The smaller packing means
can come from translated boxes or another comparison that gives the indicated bounds. -/
theorem mean_longCount_le_of_regular_cover {J : Type*} [Fintype J]
    (q : ℝ) (hq : 0 < q ∧ q < 1) (exponent : ℝ) (v : ℕ)
    (hreg : RegularAt q hq exponent v) (u : J → ℕ) (hu : ∀ j, u j ≤ v)
    (inside : Finset Vertex) (region : Set Point) (span a : ℝ) (ha : 0 ≤ a)
    (P : J → Config → ℝ) (hP : ∀ j, Integrable (P j) (iidLaw q hq))
    (hPmean : ∀ j, (∫ ω, P j ω ∂iidLaw q hq) ≤ κ q hq (u j))
    (hcover : ∀ ω, (longCount inside region span ω : ℝ) ≤ a * ∑ j, P j ω) :
    (∫ ω, (longCount inside region span ω : ℝ) ∂iidLaw q hq) ≤
      (a * ∑ j, (2 : ℝ) ^ (exponent * (v - u j : ℕ))) * κ q hq v := by
  calc
    _ ≤ a * ∑ j, ∫ ω, P j ω ∂iidLaw q hq :=
      mean_le_of_cover _ _ _ _ (fun _ => Nat.cast_nonneg _) hP hcover
    _ ≤ a * ∑ j, (2 : ℝ) ^ (exponent * (v - u j : ℕ)) * κ q hq v :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ => (hPmean j).trans (hreg (u j) (hu j))) ha
    _ = _ := by rw [← Finset.sum_mul, mul_assoc]

/-- A long-count mean at a packing scale yields a second moment at the square of that scale. -/
theorem second_moment_longCount_le_of_mean (q : ℝ) (hq : 0 < q ∧ q < 1)
    (v : ℕ) (inside : Finset Vertex) (region : Set Point) (span C : ℝ) (hC : 0 ≤ C)
    (hmean : (∫ ω, (longCount inside region span ω : ℝ) ∂iidLaw q hq) ≤ C * κ q hq v) :
    (∫ ω, (longCount inside region span ω : ℝ) ^ 2 ∂iidLaw q hq) ≤
      (2 * (48 : ℝ) ^ 2 * Real.exp (2 / 48) * (1 + C) ^ 2) * (κ q hq v) ^ 2 := by
  let K := (1 + C) * κ q hq v
  have hκ := one_le_κ q hq v
  have hκ₀ : 0 ≤ κ q hq v := by linarith
  have hK : 1 ≤ K := by
    dsimp [K]
    nlinarith [mul_nonneg hC hκ₀]
  have hμ : (∫ ω, (longCount inside region span ω : ℝ) ∂iidLaw q hq) ≤ K :=
    hmean.trans (mul_le_mul_of_nonneg_right (by linarith) hκ₀)
  simpa only [K, mul_pow, mul_assoc] using
    second_moment_longCount inside region span q hq K hK hμ

/-- The packing second moment from an exit-cover comparison. The multiplicity two in
the hypothesis is the deterministic per-window bound on assignments to one terminal path. -/
theorem scalePacking_second_moment_of_exit_cover {J : Type*} [Fintype J]
    (q : ℝ) (hq : 0 < q ∧ q < 1) (v : ℕ)
    (inside : J → Finset Vertex) (region : J → Set Point) (span : J → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hmean : ∀ j, (∫ ω, (longCount (inside j) (region j) (span j) ω : ℝ) ∂iidLaw q hq) ≤
      C * κ q hq v)
    (hcover : ∀ ω, scalePacking ω v ≤ 2 * ∑ j, longCount (inside j) (region j) (span j) ω) :
    (∫ ω, (scalePacking ω v : ℝ) ^ 2 ∂iidLaw q hq) ≤
      (4 * (Fintype.card J : ℝ) ^ 2 * (2 * (48 : ℝ) ^ 2 * Real.exp (2 / 48) * (1 + C) ^ 2)) *
        (κ q hq v) ^ 2 := by
  let X (j : J) (ω : Config) := (longCount (inside j) (region j) (span j) ω : ℝ)
  let B := 2 * (48 : ℝ) ^ 2 * Real.exp (2 / 48) * (1 + C) ^ 2
  have hX (j : J) := integrable_longCount_comp (inside j) (region j) (span j) (iidLaw q hq)
    (fun n => (n : ℝ) ^ 2)
  have hX₂ (j : J) : (∫ ω, (X j ω) ^ 2 ∂iidLaw q hq) ≤ B * (κ q hq v) ^ 2 :=
    second_moment_longCount_le_of_mean q hq v (inside j) (region j) (span j) C hC (hmean j)
  calc
    _ ≤ (2 : ℝ) ^ 2 * Fintype.card J * ∑ j, ∫ ω, (X j ω) ^ 2 ∂iidLaw q hq :=
      second_moment_le_of_cover _ _ X 2 (fun _ => Nat.cast_nonneg _) hX
        (fun ω => by dsimp [X]; exact_mod_cast hcover ω)
    _ ≤ (2 : ℝ) ^ 2 * Fintype.card J * ∑ _j : J, B * (κ q hq v) ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hX₂ j) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Lorentz.LocalCounts
