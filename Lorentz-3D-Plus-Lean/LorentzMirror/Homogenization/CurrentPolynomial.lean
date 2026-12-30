import LorentzMirror.Homogenization.CurrentLocality

open Filter NormedSpace
open scoped Matrix.Norms.Operator NNReal Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

/-- A common exponential-series tail controls the heat polynomials on
every finite graph with a common matrix bound and a common time window. -/
theorem exp_sub_polynomial_le {A : Type*} [NormedRing A] [NormOneClass A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (x : A) {R : ℝ} (hR : ‖x‖ ≤ R) (N : ℕ) :
    ‖exp x - ∑ n ∈ Finset.range N, ((n.factorial : ℝ)⁻¹) • x ^ n‖ ≤
      ∑' n : ℕ, (((n + N).factorial : ℝ)⁻¹) * R ^ (n + N) := by
  let f (n : ℕ) := ((n.factorial : ℝ)⁻¹) • x ^ n
  let g (n : ℕ) := ((n.factorial : ℝ)⁻¹) * R ^ n
  have hR₀ : 0 ≤ R := (norm_nonneg x).trans hR
  have hf : Summable f := expSeries_summable' (𝕂 := ℝ) x
  have hfn : Summable (fun n => ‖f (n + N)‖) :=
    (summable_nat_add_iff N).mpr (norm_expSeries_summable' (𝕂 := ℝ) x)
  have hg : Summable (fun n => g (n + N)) :=
    (summable_nat_add_iff N).mpr (expSeries_summable' (𝕂 := ℝ) R)
  have he : exp x - ∑ n ∈ Finset.range N, f n = ∑' n : ℕ, f (n + N) := by
    rw [← (exp_series_hasSum_exp' (𝕂 := ℝ) x).tsum_eq, ← hf.sum_add_tsum_nat_add N,
      add_sub_cancel_left]
  change ‖exp x - ∑ n ∈ Finset.range N, f n‖ ≤ ∑' n, g (n + N)
  rw [he]
  refine (norm_tsum_le_tsum_norm hfn).trans (hfn.tsum_le_tsum (fun n => ?_) hg)
  rw [show ‖f (n + N)‖ = (((n + N).factorial : ℝ)⁻¹) * ‖x ^ (n + N)‖ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]]
  exact mul_le_mul_of_nonneg_left ((norm_pow_le x _).trans (pow_le_pow_left₀
    (norm_nonneg x) hR _)) (by positivity)

theorem exponential_tail_tendsto_zero (R : ℝ) :
    Tendsto (fun N : ℕ => ∑' n : ℕ, (((n + N).factorial : ℝ)⁻¹) * R ^ (n + N))
      atTop (𝓝 0) := by
  let g (n : ℕ) := ((n.factorial : ℝ)⁻¹) * R ^ n
  have h : HasSum g (exp R) := exp_series_hasSum_exp' (𝕂 := ℝ) R
  have he (N : ℕ) : ∑' n : ℕ, g (n + N) = exp R - ∑ n ∈ Finset.range N, g n := by
    rw [← h.tsum_eq, ← h.summable.sum_add_tsum_nat_add N, add_sub_cancel_left]
  change Tendsto (fun N : ℕ => ∑' n : ℕ, g (n + N)) atTop (𝓝 0)
  simp_rw [he]
  have hc : Tendsto (fun _ : ℕ => exp R) atTop (𝓝 (exp R)) := tendsto_const_nhds
  simpa only [sub_self] using hc.sub h.tendsto_sum_nat

set_option backward.isDefEq.respectTransparency false in
/-- Choose one polynomial order for all grounded finite graphs of bounded
operator norm on a bounded time interval. Its coefficients depend only
on the time and order. -/
theorem groundedHeat_uniform_polynomial {B T₀ ε : ℝ} (hT : 0 ≤ T₀) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {I T E : Type*} [Fintype I] [Nonempty I] [Fintype E] [DecidableEq I]
      (G : DirectedNetwork I T E), ‖G.groundedMatrix‖ ≤ B →
      ∀ t ∈ Set.Icc 0 T₀,
        ‖G.groundedHeat t - ∑ n ∈ Finset.range N,
          (((n.factorial : ℝ)⁻¹) * (-t) ^ n) • G.groundedMatrix ^ n‖ < ε := by
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp ((exponential_tail_tendsto_zero (T₀ * B)).eventually_lt_const hε)
  refine ⟨N, ?_⟩
  intro I T E _ _ _ _ G hG t ht
  have hM : ‖(-t) • G.groundedMatrix‖ ≤ T₀ * B := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht.1]
    exact mul_le_mul ht.2 hG (norm_nonneg _) hT
  have hb := (exp_sub_polynomial_le ((-t) • G.groundedMatrix) hM N).trans_lt (hN N le_rfl)
  rw [DirectedNetwork.groundedHeat]
  simp only [smul_pow, smul_smul] at hb
  exact hb

variable {I T E : Type*} [Fintype I] [Fintype E] [DecidableEq I]

/-- Each labelled arrow contributes at most one to each of its two
endpoint diagonal entries. -/
theorem groundedMatrix_diag_le_degree (G : DirectedNetwork I T E) (i : I) :
    G.groundedMatrix i i ≤ G.outDegree i + G.inDegree i := by
  classical
  simp only [DirectedNetwork.groundedMatrix, LinearMap.toMatrix'_apply,
    DirectedNetwork.groundedLinear_apply, DirectedNetwork.grounded,
    DirectedNetwork.outDegree, DirectedNetwork.inDegree]
  let u : I ⊕ T → ℝ := DirectedNetwork.zeroExtend (Pi.single i 1)
  have hi : u (.inl i) = 1 := by simp [u]
  have hn (z : I ⊕ T) : 0 ≤ u z := by
    cases z <;> simp [u, Pi.single_apply]
    split <;> norm_num
  apply add_le_add
  · unfold DirectedNetwork.dirichlet DirectedNetwork.outFlux
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases he : G.tail e = .inl i
    · simp only [ite_eq_left he]
      change -G.gradient u e ≤ 1
      rw [DirectedNetwork.gradient, he, hi]
      linarith [hn (G.head e)]
    · simp [he]
  · unfold DirectedNetwork.reverseDirichlet DirectedNetwork.inFlux
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases he : G.head e = .inl i
    · simp only [ite_eq_left he]
      change G.gradient u e ≤ 1
      rw [DirectedNetwork.gradient, he, hi]
      linarith [hn (G.tail e)]
    · simp [he]

theorem groundedMatrix_norm_le_of_degree (G : DirectedNetwork I T E)
    {D : ℝ} (hD : 0 ≤ D) (h : ∀ i, G.outDegree i + G.inDegree i ≤ D) :
    ‖G.groundedMatrix‖ ≤ 2 * D := by
  classical
  rw [Matrix.linfty_opNorm_def]
  let B : ℝ≥0 := ⟨2 * D, by positivity⟩
  change ((Finset.univ.sup fun i => ∑ j, ‖G.groundedMatrix i j‖₊ : ℝ≥0) : ℝ) ≤ (B : ℝ)
  exact_mod_cast (Finset.sup_le (fun i _ => show (∑ j, ‖G.groundedMatrix i j‖₊) ≤ B from by
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_sum, coe_nnnorm, Real.norm_eq_abs]
    have hd₀ : 0 ≤ G.groundedMatrix i i := by
      have hr := G.groundedMatrix_rows i
      rw [← Finset.add_sum_erase Finset.univ (fun j => G.groundedMatrix i j)
        (Finset.mem_univ i)] at hr
      have ho : ∑ j ∈ Finset.univ.erase i, G.groundedMatrix i j ≤ 0 :=
        Finset.sum_nonpos fun j hj =>
          G.groundedMatrix_offdiag i j (Finset.ne_of_mem_erase hj).symm
      linarith
    have ha : ∑ j, |G.groundedMatrix i j| =
        2 * G.groundedMatrix i i - ∑ j, G.groundedMatrix i j := by
      rw [← Finset.add_sum_erase Finset.univ (fun j => |G.groundedMatrix i j|)
        (Finset.mem_univ i), abs_of_nonneg hd₀,
        ← Finset.add_sum_erase Finset.univ (fun j => G.groundedMatrix i j)
          (Finset.mem_univ i)]
      have he : ∑ j ∈ Finset.univ.erase i, |G.groundedMatrix i j| =
          -∑ j ∈ Finset.univ.erase i, G.groundedMatrix i j := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j hj =>
          abs_of_nonpos (G.groundedMatrix_offdiag i j (Finset.ne_of_mem_erase hj).symm)
      rw [he]
      ring
    rw [ha]
    change _ ≤ 2 * D
    linarith [G.groundedMatrix_rows i, groundedMatrix_diag_le_degree G i, h i]))

end LorentzMirror.Homogenization
