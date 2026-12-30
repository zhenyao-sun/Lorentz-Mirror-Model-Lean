import LorentzMirror.Moments.DyadicTime
import LorentzMirror.Moments.Tightness

open MeasureTheory Set
open scoped NNReal ENNReal

namespace LorentzMirror.Moments

variable {E : Type*} [MetricSpace E] [ProperSpace E]
variable [MeasurableSpace C(ℝ≥0, E)]

/-- An edge at level `j` contributes to the event only if its right
endpoint lies in the prescribed time interval. -/
def dyadicBad (H j : ℕ) (L α : ℝ) : Set C(ℝ≥0, E) :=
  {f | ∃ i, dyadicTime j (i + 1) ≤ H ∧
      L * ((1 / 2 : ℝ) ^ α) ^ j <
        dist (f (dyadicTime j i)) (f (dyadicTime j (i + 1)))}

/-- Uniformly small dyadic exceptional probabilities on each integer time
interval imply tightness in the compact-open topology. -/
theorem tight_of_dyadic_bounds (z₀ : E) {α : ℝ} (hα : 0 < α)
    {law : Set (Measure C(ℝ≥0, E))}
    (hzero : ∀ μ ∈ law, ∀ᵐ f ∂μ, f 0 = z₀)
    (hdyadic : ∀ H : ℕ, ∀ δ > (0 : ℝ≥0∞), ∃ L ≥ (0 : ℝ),
      ∀ μ ∈ law, μ (⋃ j, dyadicBad H j L α) ≤ δ) :
    IsTightMeasureSet law := by
  apply tight_of_holder_on_balls 0 z₀ hα hzero
  intro ε hε
  obtain ⟨b, hb, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  choose L hL hbad using fun n => hdyadic n (b n) (hb n)
  choose C hC using fun n => holder_of_dyadic (E := E) n hα (hL n)
  refine ⟨C, b, hsum.le, fun μ hμ n => (measure_mono ?_).trans (hbad n μ hμ)⟩
  intro f hf
  by_contra! hmiss
  have hinc j i (hi : dyadicTime j (i + 1) ≤ n) :
      dist (f (dyadicTime j i)) (f (dyadicTime j (i + 1))) ≤
        L n * ((1 / 2 : ℝ) ^ α) ^ j := by
    refine le_of_not_gt fun h => hmiss ?_
    exact mem_iUnion.mpr ⟨j, i, hi, h⟩
  apply hf
  intro x y hx hy
  have ht (s : ℝ≥0) : dist s 0 = (s : ℝ) := by
    simp [NNReal.dist_eq]
  rw [ht] at hx hy
  exact hC n f.continuous hinc x y (by exact_mod_cast hx) (by exact_mod_cast hy)

noncomputable def scaledDyadicPower (α r : ℝ) (j i : ℕ) (f : C(ℝ≥0, E)) : ℝ≥0∞ :=
  ENNReal.ofReal ((dist (f (dyadicTime j i)) (f (dyadicTime j (i + 1))) /
    ((1 / 2 : ℝ) ^ α) ^ j) ^ r)

private theorem dyadicTime_right_le_iff (H j i : ℕ) :
    dyadicTime j (i + 1) ≤ H ↔ i < H * 2 ^ j := by
  unfold dyadicTime
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (Nat.succ_le_iff : i + 1 ≤ H * 2 ^ j ↔ _)

/-- Summable bounds on the sum of normalized dyadic increment moments
imply tightness. No independence of increments is required. -/
theorem tight_of_summable_dyadic_moments (z₀ : E) {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    {law : Set (Measure C(ℝ≥0, E))}
    (hzero : ∀ μ ∈ law, ∀ᵐ f ∂μ, f 0 = z₀)
    (hAEM : ∀ μ ∈ law, ∀ j i, AEMeasurable (scaledDyadicPower (E := E) α r j i) μ)
    (M : ℕ → ℕ → ℝ≥0∞) (hsum : ∀ H, (∑' j, M H j) ≠ ∞)
    (hmom : ∀ μ ∈ law, ∀ H j, (∑ i : Fin (H * 2 ^ j),
      ∫⁻ f, scaledDyadicPower α r j i f ∂μ) ≤ M H j) :
    IsTightMeasureSet law := by
  apply tight_of_dyadic_bounds z₀ hα hzero
  intro H δ hδ
  let K := ∑' j, M H j
  let B := (K / δ).toReal + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let L := B ^ r⁻¹
  have hL : 0 < L := Real.rpow_pos_of_pos hB _
  let w := ENNReal.ofReal B
  have hw₀ : w ≠ 0 := (ENNReal.ofReal_pos.mpr hB).ne'
  have hw₁ : w ≠ ∞ := ENNReal.ofReal_ne_top
  have hKw : K / w ≤ δ := by
    apply (ENNReal.div_le_iff hw₀ hw₁).2
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (.inr hw₁) (.inr hw₀)]
    have hb' : (K / δ).toReal ≤ B := by dsimp [B]; linarith
    exact (ENNReal.ofReal_toReal (ENNReal.div_ne_top (hsum H) hδ.ne')).symm.le.trans
      (ENNReal.ofReal_le_ofReal hb')
  refine ⟨L, hL.le, fun μ hμ => ?_⟩
  have had (j : ℕ) :
      dyadicBad (E := E) H j L α ⊆ ⋃ i : Fin (H * 2 ^ j),
        {f : C(ℝ≥0, E) | w ≤ scaledDyadicPower α r j i f} := by
    rintro f ⟨i, hi, hf⟩
    refine mem_iUnion.mpr ⟨⟨i, (dyadicTime_right_le_iff H j i).1 hi⟩, ?_⟩
    have hp : 0 < ((1 / 2 : ℝ) ^ α) ^ j := by positivity
    have hh := (le_div_iff₀ hp).2 hf.le
    apply ENNReal.ofReal_le_ofReal
    change B ≤ (dist (f (dyadicTime j i)) (f (dyadicTime j (i + 1))) /
      ((1 / 2 : ℝ) ^ α) ^ j) ^ r
    rw [← Real.rpow_inv_rpow hB.le hr.ne']
    exact Real.rpow_le_rpow hL.le hh hr.le
  have hlevel (j : ℕ) : μ (dyadicBad H j L α) ≤ M H j / w := by
    apply ((measure_mono (had j)).trans (measure_iUnion_le _)).trans
    rw [tsum_fintype]
    calc
      _ ≤ ∑ i : Fin (H * 2 ^ j), (∫⁻ f, scaledDyadicPower α r j i f ∂μ) / w :=
        Finset.sum_le_sum (fun i _ => meas_ge_le_lintegral_div (hAEM μ hμ j i) hw₀ hw₁)
      _ ≤ M H j / w := by
        simp only [ENNReal.div_eq_inv_mul, ← Finset.mul_sum]
        gcongr
        exact hmom μ hμ H j
  apply (measure_iUnion_le _).trans
  calc
    _ ≤ ∑' j, M H j / w := ENNReal.tsum_le_tsum hlevel
    _ = K / w := by simp only [ENNReal.div_eq_inv_mul, ENNReal.tsum_mul_left, K]
    _ ≤ δ := hKw

/-- A geometric bound for each raw dyadic increment moment yields tightness
when the decay pays for both the number of edges and the Hölder rescaling. -/
theorem tight_of_dyadic_increment_moments (z₀ : E) {α r q : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hq : 0 ≤ q) (hdecay : 2 * q < ((1 / 2 : ℝ) ^ α) ^ r)
    {law : Set (Measure C(ℝ≥0, E))}
    (hzero : ∀ μ ∈ law, ∀ᵐ f ∂μ, f 0 = z₀)
    (K : ℝ≥0∞) (hK : K ≠ ∞)
    (hAEM : ∀ μ ∈ law, ∀ j i, AEMeasurable (fun f : C(ℝ≥0, E) =>
      ENNReal.ofReal (dist (f (dyadicTime j i)) (f (dyadicTime j (i + 1))) ^ r)) μ)
    (hmom : ∀ μ ∈ law, ∀ j i, (∫⁻ f : C(ℝ≥0, E),
      ENNReal.ofReal (dist (f (dyadicTime j i)) (f (dyadicTime j (i + 1))) ^ r) ∂μ) ≤
      K * ENNReal.ofReal q ^ j) :
    IsTightMeasureSet law := by
  let ρ := (1 / 2 : ℝ) ^ α
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let a : ℝ≥0∞ := ENNReal.ofReal (ρ ^ r)⁻¹
  let σ : ℝ≥0∞ := ENNReal.ofReal (2 * q * (ρ ^ r)⁻¹)
  have hσ : σ < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact (div_lt_one (by positivity : 0 < ρ ^ r)).2 hdecay
  have heq (j i : ℕ) (f : C(ℝ≥0, E)) :
      scaledDyadicPower α r j i f =
        a ^ j * ENNReal.ofReal (dist (f (dyadicTime j i)) (f (dyadicTime j (i + 1))) ^ r) := by
    unfold scaledDyadicPower
    change ENNReal.ofReal ((_ / ρ ^ j : ℝ) ^ r) = _
    rw [Real.div_rpow dist_nonneg (by positivity), div_eq_inv_mul,
      ← Real.rpow_natCast_mul hρ.le, mul_comm (j : ℝ) r,
      Real.rpow_mul_natCast hρ.le, ← inv_pow, ENNReal.ofReal_mul (by positivity)]
    simp only [a, ENNReal.ofReal_pow (by positivity : 0 ≤ (ρ ^ r)⁻¹)]
  have hAEM' (μ : Measure C(ℝ≥0, E)) (hμ : μ ∈ law) (j i : ℕ) : AEMeasurable (scaledDyadicPower (E := E) α r j i) μ := by
    rw [funext (heq j i)]
    exact aemeasurable_const.mul (hAEM μ hμ j i)
  apply tight_of_summable_dyadic_moments z₀ hα hr hzero hAEM'
    (fun H j => (H : ℝ≥0∞) * K * σ ^ j)
  · intro H
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hK)
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hσ).ne')
  · intro μ hμ H j
    have hi (i : Fin (H * 2 ^ j)) : (∫⁻ f, scaledDyadicPower α r j i f ∂μ) ≤
        a ^ j * (K * ENNReal.ofReal q ^ j) := by
      simp_rw [heq]
      rw [lintegral_const_mul'' _ (hAEM μ hμ j i)]
      gcongr
      exact hmom μ hμ j i
    calc
      _ ≤ ∑ _i : Fin (H * 2 ^ j), a ^ j * (K * ENNReal.ofReal q ^ j) :=
        Finset.sum_le_sum (fun i _ => hi i)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, σ, a,
          ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * q), ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
          ENNReal.ofReal_ofNat, mul_pow]
        ac_rfl

private theorem dist_dyadic_edge (j i : ℕ) :
    dist (dyadicTime j i) (dyadicTime j (i + 1)) = (1 / 2 : ℝ) ^ j := by
  rw [NNReal.dist_eq, abs_sub_comm]
  have h : ((dyadicTime j (i + 1) : ℝ≥0) : ℝ) - (dyadicTime j i : ℝ) =
      (1 / 2 : ℝ) ^ j := by
    simp [dyadicTime]
    ring
  rw [h, abs_of_nonneg (by positivity)]

/-- The power-increment bound in the moment proof, with the stated
superquadratic exponent, gives compact-open tightness. -/
theorem tight_of_rMoment_increments (z₀ : E)
    {law : Set (Measure C(ℝ≥0, E))}
    (hzero : ∀ μ ∈ law, ∀ᵐ f ∂μ, f 0 = z₀)
    (K : ℝ≥0∞) (hK : K ≠ ∞)
    (hAEM : ∀ μ ∈ law, ∀ s t : ℝ≥0, AEMeasurable (fun f : C(ℝ≥0, E) =>
      ENNReal.ofReal (dist (f s) (f t) ^ (41 / 20 : ℝ))) μ)
    (hmom : ∀ μ ∈ law, ∀ s t : ℝ≥0, (∫⁻ f : C(ℝ≥0, E),
      ENNReal.ofReal (dist (f s) (f t) ^ (41 / 20 : ℝ)) ∂μ) ≤
      K * ENNReal.ofReal (dist s t ^ (41 / 40 : ℝ))) :
    IsTightMeasureSet law := by
  let q : ℝ := (1 / 2 : ℝ) ^ (41 / 40 : ℝ)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpos : 0 < (1 / 2 : ℝ) := by norm_num
  have hhalf : (1 / 2 : ℝ) < 1 := by norm_num
  refine tight_of_dyadic_increment_moments z₀ (α := 1 / 200)
    (r := 41 / 20) (q := q) (by norm_num) (by norm_num) hq ?_ hzero K hK ?_ ?_
  · have hrewrite : 2 * q = (1 / 2 : ℝ) ^ ((41 / 40 : ℝ) - 1) := by
      rw [Real.rpow_sub hpos, Real.rpow_one]
      dsimp [q]
      ring
    rw [hrewrite, ← Real.rpow_mul hpos.le]
    exact Real.rpow_lt_rpow_of_exponent_gt hpos hhalf (by norm_num)
  · exact fun μ hμ j i => hAEM μ hμ _ _
  · intro μ hμ j i
    refine (hmom μ hμ _ _).trans_eq ?_
    rw [dist_dyadic_edge, ← Real.rpow_natCast_mul hpos.le, mul_comm (j : ℝ),
      Real.rpow_mul_natCast hpos.le, ENNReal.ofReal_pow hq]

end LorentzMirror.Moments
