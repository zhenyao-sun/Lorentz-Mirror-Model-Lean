import LorentzMirror.Homogenization.AnchorWalkMoment

open Filter MeasureTheory
open scoped Classical Topology

namespace LorentzMirror.Homogenization

/-- The stationary martingale argument works directly with its actual
finite-history laws, which live on different sample spaces. If the
normalized displacement tends to zero in probability, uniform square
approximation by fourth-moment-bounded truncations forces its stationary
one-step variance to be zero. -/
theorem harmonicVariance_eq_zero_of_truncations {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, Ω n → ℝ) (hX : ∀ n, Measurable (X n))
    (hX2 : ∀ n, Integrable (fun z => (X n z)^2) (μ n))
    (v : ℝ) (hv : ∀ n > 0, (∫ z, (X n z)^2 ∂μ n) = v)
    (hprob : ∀ a > 0, Tendsto (fun n => (μ n).real {z | a < |X n z|}) atTop (𝓝 0))
    (happrox : ∀ e > (0 : ℝ), ∃ (C : ℝ) (Y : ∀ n, Ω n → ℝ), 0 ≤ C ∧
      (∀ n, Integrable (fun z => (Y n z)^4) (μ n)) ∧
      (∀ n, Integrable (fun z => (X n z - Y n z)^2) (μ n)) ∧
      (∀ n > 0, (∫ z, (Y n z)^4 ∂μ n) ≤ C) ∧
      (∀ n > 0, (∫ z, (X n z - Y n z)^2 ∂μ n) ≤ e)) :
    v = 0 := by
  have hnonneg : 0 ≤ v := by
    rw [← hv 1 (by decide)]
    exact integral_nonneg fun _ => sq_nonneg _
  by_contra hne
  have hvp : 0 < v := lt_of_le_of_ne hnonneg (Ne.symm hne)
  let a := min (v/8) 1
  have ha : 0 < a := lt_min (by linarith) zero_lt_one
  have hav : a^2 ≤ v/8 := by
    calc
      _ ≤ a := by nlinarith [min_le_right (v/8) (1 : ℝ)]
      _ ≤ _ := min_le_left _ _
  obtain ⟨C,Y,hC,hY4,hD,hYC,hDE⟩ := happrox (v/16) (by positivity)
  let δ := v/(16*(C+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδC : δ*C ≤ v/16 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div,div_le_iff₀ (show 0 < 16*(C+1) by positivity)]
    nlinarith
  obtain ⟨n,hn,hnp⟩ : ∃ n, 0 < n ∧ (μ n).real {z | a < |X n z|} < δ*v/4 := by
    exact (((eventually_gt_atTop 0).and ((tendsto_order.mp (hprob a ha)).2
      (δ*v/4) (by positivity))).exists)
  let E : Set (Ω n) := {z | a < |X n z|}
  have hE : MeasurableSet E :=
    by simpa only [Real.norm_eq_abs] using measurableSet_lt (measurable_const (a := a)) (hX n).norm
  let I := E.indicator (fun _ => (2*δ)⁻¹)
  have hI : Integrable I (μ n) := (integrable_const _).indicator hE
  have hpoint (z : Ω n) :
      (X n z)^2 ≤ a^2 + 2*(X n z-Y n z)^2 + (2*δ)*(Y n z)^4 + I z := by
    by_cases hz : z ∈ E
    · have hinv : 0 ≤ ((2*δ)*(Y n z)^2-1)^2 / (2*δ) := by positivity
      have hnorm :
          ((2*δ)*(Y n z)^2-1)^2 / (2*δ) =
            (2*δ)*(Y n z)^4 - 2*(Y n z)^2 + (2*δ)⁻¹ := by
        field_simp; ring
      rw [hnorm] at hinv
      dsimp [I]
      rw [Set.indicator_of_mem hz]
      nlinarith [sq_nonneg (X n z-2*Y n z)]
    · have hz' : |X n z| ≤ a := le_of_not_gt hz
      have hsq : (X n z)^2 ≤ a^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz' 2
      dsimp [I]
      rw [Set.indicator_of_notMem hz]
      nlinarith [mul_nonneg hδ.le (pow_nonneg (sq_nonneg (Y n z)) 2)]
  have hbound : v ≤ a^2 + 2*(v/16) + (2*δ)*C + (2*δ)⁻¹*(μ n).real E := by
    let l := (integrable_const (a^2)).add ((hD n).const_mul 2)
    let r := (hY4 n).const_mul (2*δ)
    have hh := integral_mono (hX2 n) ((l.add r).add hI) hpoint
    rw [hv _ hn,integral_add' (l.add r) hI,integral_add' l r,
      integral_add' (integrable_const _) ((hD n).const_mul 2)] at hh
    have hu : (μ n).real Set.univ = 1 := by simp [measureReal_def]
    simp only [integral_const,hu,one_smul,integral_const_mul,I,
      integral_indicator_const _ hE,smul_eq_mul,one_mul] at hh
    exact hh.trans (by
      rw [mul_comm ((2*δ)⁻¹) ((μ n).real E)]
      exact add_le_add
        (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hDE _ hn) (by norm_num)))
          (mul_le_mul_of_nonneg_left (hYC _ hn) (by positivity))) le_rfl)
  have he : (2*δ)⁻¹*(μ n).real E ≤ v/8 := by
    rw [← div_eq_inv_mul,div_le_iff₀ (by positivity)]
    change (μ n).real E ≤ _
    exact hnp.le.trans (by ring_nf; rfl)
  nlinarith

end LorentzMirror.Homogenization
