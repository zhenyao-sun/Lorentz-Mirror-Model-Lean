import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic

namespace LorentzMirror.Moments

open MeasureTheory
open scoped BigOperators

/-- A geometric upper bound for a finite hierarchy level's tail
gives a uniform moment of its exponential weight. The bound
is independent of the top height. -/
theorem boundedLevel_weight_integral_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (level : Ω → ℕ) (hm : Measurable level) (top : ℕ) (htop : ∀ x, level x ≤ top)
    {r c ρ : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (hρ : 0 ≤ ρ) (hsmall : r * ρ < 1)
    (htail : ∀ j, μ.real {x | j ≤ level x} ≤ c * ρ^j) :
    (∫ x, r^(level x) ∂μ) ≤ c / (1 - r * ρ) := by
  classical
  let window := Finset.range (top+1)
  let T (j : ℕ) : Set Ω := {x | j ≤ level x}
  have ht (j : ℕ) : MeasurableSet (T j) := (measurableSet_Ici.preimage hm)
  let cut (j : ℕ) : Ω → ℝ := (T j).indicator (fun _ => r^j)
  have hi (j : ℕ) : Integrable (cut j) μ := (integrable_const _).indicator (ht j)
  have hpoint (x : Ω) : r^(level x) ≤ ∑ j ∈ window, cut j x := by
    have hl : level x ∈ window := Finset.mem_range.mpr (Nat.lt_succ_of_le (htop x))
    have hx : x ∈ T (level x) := by
      change level x ≤ level x
      exact le_rfl
    have he : cut (level x) x = r^(level x) := Set.indicator_of_mem hx _
    rw [← he]
    have hn (j : ℕ) : 0 ≤ cut j x := by
      change 0 ≤ (T j).indicator (fun _ => r^j) x
      by_cases hx : x ∈ T j
      · rw [Set.indicator_of_mem hx]; exact pow_nonneg hr _
      · rw [Set.indicator_of_notMem hx]
    exact Finset.single_le_sum (f := fun j : ℕ => cut j x) (fun j _ => hn j) hl
  have hint : Integrable (fun x => r ^ level x) μ := by
    apply (integrable_finsetSum _ (fun j _ => hi j)).mono'
    · exact ((measurable_of_countable (fun j : ℕ => r^j)).comp hm).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (pow_nonneg hr _)]
        exact hpoint x
  calc
    _ ≤ ∫ x, ∑ j ∈ window, cut j x ∂μ :=
      integral_mono hint (integrable_finsetSum _ (fun j _ => hi j)) hpoint
    _ = ∑ j ∈ window, μ.real (T j) * r^j := by
      rw [integral_finsetSum _ (fun j _ => hi j)]
      exact Finset.sum_congr rfl fun j _ => by
        change (∫ x, (T j).indicator (fun _ => r^j) x ∂μ) = _
        rw [integral_indicator_const _ (ht j), smul_eq_mul]
    _ ≤ ∑ j ∈ window, c * (r * ρ)^j := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_pow]
      calc
        _ ≤ (c * ρ^j) * r^j := mul_le_mul_of_nonneg_right (htail j) (pow_nonneg hr _)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← mul_one_div]
      apply mul_le_mul_of_nonneg_left _ hc
      change (∑ j ∈ Finset.range (top+1), (r * ρ)^j) ≤ _
      rw [← Nat.Ico_zero_eq_range]
      exact geom_sum_Ico_le_of_lt_one (m := 0) (n := top+1) (mul_nonneg hr hρ) hsmall

/-- A summable comparison uniform in the top height, for any fixed
weight base and a doubly exponential retained-level tail. -/
theorem doubleExponential_geometric_majorant {r p c : ℝ}
    (hr : 1 ≤ r) (hp : 0 ≤ p) (hp' : p < 1) (hc : 0 ≤ c) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 ≤ ρ ∧ r * ρ < 1 ∧
      ∀ j : ℕ, c * p^(2^j) ≤ C * ρ^j := by
  let ρ : ℝ := (2 * r)⁻¹
  have hr' : 0 < r := by linarith
  have hρ : 0 < ρ := inv_pos.mpr (by positivity)
  have hρ₁ : ρ ≤ 1 := by
    change (2*r)⁻¹ ≤ 1
    rw [← one_div]
    exact (div_le_one (by positivity : 0 < 2 * r)).mpr (by linarith)
  have hsmall : r * ρ = 1 / 2 := by dsimp [ρ]; field_simp
  have he : ∀ᶠ j : ℕ in Filter.atTop, p^j < ρ :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hp hp').eventually (gt_mem_nhds hρ)
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp he
  have hpL : p^(2^L) ≤ ρ := (pow_le_pow_of_le_one hp hp'.le L.lt_two_pow_self.le).trans
    (hL L le_rfl).le
  let C := c * (ρ^L)⁻¹
  refine ⟨C, ρ, mul_nonneg hc (by positivity), hρ.le, by rw [hsmall]; norm_num, ?_⟩
  intro j
  by_cases hj : L ≤ j
  · have hex : 2^L * (j-L) ≤ 2^j := by
      calc
        _ ≤ 2^L * 2^(j-L) := Nat.mul_le_mul_left _ (j-L).lt_two_pow_self.le
        _ = 2^(L+(j-L)) := (pow_add 2 L (j-L)).symm
        _ = _ := by rw [Nat.add_sub_of_le hj]
    calc
      _ ≤ c * (p^(2^L))^(j-L) := by
        rw [← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp hp'.le hex) hc
      _ ≤ c * ρ^(j-L) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpL _) hc
      _ = _ := by
        dsimp [C]
        conv_rhs => rw [← Nat.add_sub_of_le hj, pow_add]
        field_simp
  · have hLj := Nat.le_of_lt (lt_of_not_ge hj)
    have hpow : ρ^L ≤ ρ^j := pow_le_pow_of_le_one hρ.le hρ₁ hLj
    calc
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hp hp'.le) hc
      _ = C * ρ^L := by dsimp [C]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by dsimp [C]; positivity)

/-- Any fixed polynomial size penalty on a branching hierarchy is
uniformly absorbed by a doubly exponential top-failure bound. -/
theorem branching_exception_cost_le {r κ A : ℝ} (hr : 1 ≤ r) (hκ : 0 < κ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ top : ℕ, r^top * (A * Real.exp (-κ * (2^top : ℕ))) ≤ C := by
  let p := Real.exp (-κ)
  have hp : 0 ≤ p := (Real.exp_pos _).le
  have hp' : p < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hκ)
  obtain ⟨C,ρ,hC,hρ,hsmall,hbound⟩ := doubleExponential_geometric_majorant hr hp hp' hA
  refine ⟨C,hC,fun top => ?_⟩
  have he : Real.exp (-κ * (2^top : ℕ)) = p^(2^top) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he]
  calc
    _ ≤ r^top * (C * ρ^top) := mul_le_mul_of_nonneg_left (hbound top)
      (pow_nonneg (zero_le_one.trans hr) _)
    _ = C * (r * ρ)^top := by rw [mul_pow]; ring
    _ ≤ C := by
      simpa using mul_le_mul_of_nonneg_left
        (pow_le_one₀ (mul_nonneg (zero_le_one.trans hr) hρ) hsmall.le) hC

/-- All fixed exponential moments of the projection level are
uniform whenever the physical level law has the stated tail. -/
theorem boundedLevel_weight_of_doubleExponential {r p c : ℝ}
    (hr : 1 ≤ r) (hp : 0 ≤ p) (hp' : p < 1) (hc : 0 ≤ c) :
    ∃ K : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
      (level : Ω → ℕ) (hm : Measurable level) (top : ℕ) (htop : ∀ x, level x ≤ top),
      (∀ j, μ.real {x | j ≤ level x} ≤ c * p^(2^j)) →
      (∫ x, r^(level x) ∂μ) ≤ K := by
  obtain ⟨C, ρ, hC, hρ, hsmall, hmaj⟩ := doubleExponential_geometric_majorant hr hp hp' hc
  refine ⟨C / (1-r*ρ), ?_⟩
  intro Ω meas μ fin level hm top htop htail
  exact boundedLevel_weight_integral_le μ level hm top htop (by linarith) hC hρ hsmall
    (fun j => (htail j).trans (hmaj j))

end LorentzMirror.Moments
