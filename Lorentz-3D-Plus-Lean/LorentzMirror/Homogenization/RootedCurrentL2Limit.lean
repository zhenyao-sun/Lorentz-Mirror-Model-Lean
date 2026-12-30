import LorentzMirror.Homogenization.RootedCurrentJointLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSpace.Complete

open Filter MeasureTheory
open scoped Classical BigOperators unitInterval Topology ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- Symmetric clipping preserves zero incidence values. -/
noncomputable def clipIncidenceCurrent (M x : ℝ) : ℝ := max (-M) (min M x)

theorem abs_clipIncidenceCurrent_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    |clipIncidenceCurrent M x| ≤ M := by
  rw [abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem lipschitz_clipIncidenceCurrent (M : ℝ) :
    LipschitzWith 1 (clipIncidenceCurrent M) :=
  (LipschitzWith.id.const_min M).const_max (-M)

private theorem abs_sub_clipIncidenceCurrent_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    |x - clipIncidenceCurrent M x| ≤ |x| := by
  by_cases h₁ : x ≤ M
  · by_cases h₂ : -M ≤ x
    · simp [clipIncidenceCurrent,min_eq_right h₁,max_eq_right h₂]
    · have hx : x < -M := lt_of_not_ge h₂
      have hn : x ≤ 0 := by linarith
      rw [clipIncidenceCurrent,min_eq_right h₁,max_eq_left hx.le,abs_of_nonpos (sub_nonpos.mpr hx.le),
        abs_of_nonpos hn]
      linarith
  · have hx : M ≤ x := (lt_of_not_ge h₁).le
    rw [clipIncidenceCurrent,min_eq_left hx,max_eq_right (by linarith : -M ≤ M),
      abs_of_nonneg (sub_nonneg.mpr hx),abs_of_nonneg (hM.trans hx)]
    linarith

/-- The clipped-current error is controlled by the finite resolvent
(17/8)-moment. The decay is in the clip height, uniformly in the box. -/
theorem clipIncidenceCurrent_error_sq {M : ℝ} (hM : 0 < M) (x : ℝ) :
    (x - clipIncidenceCurrent M x)^2 ≤ M^(-(1/8) : ℝ) * |x|^(17/8 : ℝ) := by
  by_cases hx : |x| ≤ M
  · have h := abs_le.mp hx
    rw [clipIncidenceCurrent,min_eq_right h.2,max_eq_right h.1,sub_self,zero_pow (by decide)]
    positivity
  · have hx' : M ≤ |x| := (lt_of_not_ge hx).le
    have hpow := Real.rpow_le_rpow hM.le hx' (by norm_num : (0 : ℝ) ≤ 1/8)
    have hp : 0 < |x| := hM.trans_le hx'
    calc
      _ ≤ |x|^2 := by
        rw [← sq_abs (x - clipIncidenceCurrent M x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_clipIncidenceCurrent_le hM.le x) _
      _ ≤ M^(-(1/8) : ℝ) * |x|^(17/8 : ℝ) := by
        rw [Real.rpow_neg hM.le, ← div_eq_inv_mul, le_div_iff₀ (Real.rpow_pos_of_pos hM _)]
        calc
          _ = |x|^(2 : ℝ) * M^(1/8 : ℝ) := by rw [Real.rpow_two]
          _ ≤ |x|^(2 : ℝ) * |x|^(1/8 : ℝ) :=
            mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hp.le _)
          _ = _ := by rw [← Real.rpow_add hp]; norm_num

/-- Clipping an approximate finite current charges its existing
mean-square error and the high-moment tail of the exact current. -/
theorem clipIncidenceCurrent_approximation_sq {M : ℝ} (hM : 0 < M) (x y : ℝ) :
    (x - clipIncidenceCurrent M y)^2 ≤
      2 * (x - y)^2 + 2 * M^(-(1/8) : ℝ) * |x|^(17/8 : ℝ) := by
  have h := (lipschitz_clipIncidenceCurrent M).dist_le_mul x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at h
  have hs : (clipIncidenceCurrent M x - clipIncidenceCurrent M y)^2 ≤ (x-y)^2 := by
    rw [← sq_abs (clipIncidenceCurrent M x - clipIncidenceCurrent M y),← sq_abs (x-y)]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  have ht := clipIncidenceCurrent_error_sq hM x
  nlinarith only [hs,ht,sq_nonneg ((x - clipIncidenceCurrent M x) -
    (clipIncidenceCurrent M x - clipIncidenceCurrent M y))]

private theorem measurable_clipIncidenceCurrent (M : ℝ) :
    Measurable (clipIncidenceCurrent M) :=
  measurable_const.max (measurable_const.min measurable_id)

private theorem rootedSignedLaw_isProbability (p : ℝ) (rate : I) :
    IsProbabilityMeasure (rootedSignedLaw b d p rate) := by
  let : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  unfold rootedSignedLaw
  infer_instance

/-- For each fixed polynomial, clipping gives genuine mean-square
convergence on the physical signed rooted law. No estimate on the
unbounded heat tail is used in this finite-window step. -/
theorem rootedClippedPolynomialAt_meanSquare
    (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun n =>
      ∫ z, (clipIncidenceCurrent M (rootedFinitePolynomialAt (B := B) lineCap trailCap incompleteCap
        expansion rank hr n a i N coeff z) - clipIncidenceCurrent M
        (rootedInfinitePolynomialAt (B := B) lineCap trailCap incompleteCap expansion rank a i N coeff z))^2
      ∂rootedSignedLaw b d p rate) atTop (𝓝 0) := by
  let μ := rootedSignedLaw b d p rate
  let F n := clipIncidenceCurrent M ∘ rootedFinitePolynomialAt (B := B) (b := b)
    lineCap trailCap incompleteCap expansion rank hr n a i N coeff
  let G := clipIncidenceCurrent M ∘ rootedInfinitePolynomialAt (B := B) (b := b)
    lineCap trailCap incompleteCap expansion rank a i N coeff
  let : IsProbabilityMeasure μ := rootedSignedLaw_isProbability p rate
  have hF n : Measurable (F n) := (measurable_clipIncidenceCurrent M).comp
    (measurable_rootedFinitePolynomialAt (B := B) lineCap trailCap incompleteCap expansion rank hr n a i N coeff)
  have hG : Measurable G := (measurable_clipIncidenceCurrent M).comp
    (measurable_rootedInfinitePolynomialAt (B := B) lineCap trailCap incompleteCap expansion rank a i N coeff)
  have he := rootedPolynomialAt_eventually_eq (B := B) lineCap trailCap incompleteCap expansion
    rank hr hb p rate hpos a i N coeff
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun n => (F n z - G z)^2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [he] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with n hn
    have heq : F n z = G z := congrArg (clipIncidenceCurrent M) hn
    simp [heq]
  have hbnd (n : ℕ) (z : RootedSignedSample b d) : ‖(F n z - G z)^2‖ ≤ (2*M)^2 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs (F n z - G z)]
    have ht : |F n z - G z| ≤ 2 * M := calc
      _ ≤ |F n z| + |G z| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (F n z) (-G z)
      _ ≤ M + M := add_le_add (abs_clipIncidenceCurrent_le hM _) (abs_clipIncidenceCurrent_le hM _)
      _ = _ := (two_mul _).symm
    exact pow_le_pow_left₀ (abs_nonneg _) ht _
  simpa only [integral_zero,F,G,μ,Function.comp_apply] using
    (tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n z => (F n z - G z)^2) (f := fun _ => (0 : ℝ))
      (fun _ => (2*M)^2) (fun n => ((hF n).sub hG |>.pow_const _).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall (hbnd n)) hlim)


/-- Transfer a finite mean-square Cauchy budget to the exact rooted
incidence rules. The budget is an input from the uniform heat and
window estimates; convergence of finite boxes alone does not give it. -/
theorem rootedClippedPolynomialAt_L2_of_finite_budget
    (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) (a : State d) (i : Fin d)
    (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ) (hclip : ∀ k, 0 ≤ clip k)
    (error : ℕ → ℝ≥0∞) (herror : Tendsto error atTop (𝓝 0))
    (hfinite : ∀ k l, ∀ᶠ n in atTop,
      eLpNorm ((fun z => clipIncidenceCurrent (clip k) (rootedFinitePolynomialAt (B := B)
        lineCap trailCap incompleteCap expansion rank hr n a i (order k) (coeff k) z)) -
        (fun z => clipIncidenceCurrent (clip l) (rootedFinitePolynomialAt (B := B)
        lineCap trailCap incompleteCap expansion rank hr n a i (order l) (coeff l) z))) 2
        (rootedSignedLaw b d p rate) ≤ error k + error l) :
    ∃ j : Lp ℝ 2 (rootedSignedLaw b d p rate),
      Tendsto (fun k =>
        eLpNorm ((fun z => clipIncidenceCurrent (clip k) (rootedInfinitePolynomialAt (B := B)
          lineCap trailCap incompleteCap expansion rank a i (order k) (coeff k) z)) - (j : _ → ℝ))
          2 (rootedSignedLaw b d p rate)) atTop (𝓝 0) := by
  let μ := rootedSignedLaw b d p rate
  let F n k := clipIncidenceCurrent (clip k) ∘ rootedFinitePolynomialAt (B := B) (b := b)
    lineCap trailCap incompleteCap expansion rank hr n a i (order k) (coeff k)
  let G k := clipIncidenceCurrent (clip k) ∘ rootedInfinitePolynomialAt (B := B) (b := b)
    lineCap trailCap incompleteCap expansion rank a i (order k) (coeff k)
  let : IsProbabilityMeasure μ := rootedSignedLaw_isProbability p rate
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hF n k : Measurable (F n k) := (measurable_clipIncidenceCurrent _).comp
    (measurable_rootedFinitePolynomialAt (B := B) lineCap trailCap incompleteCap expansion rank hr n a i (order k) (coeff k))
  have hG k : Measurable (G k) := (measurable_clipIncidenceCurrent _).comp
    (measurable_rootedInfinitePolynomialAt (B := B) lineCap trailCap incompleteCap expansion rank a i (order k) (coeff k))
  have hLp k : MemLp (G k) 2 μ := MemLp.of_bound (hG k).aestronglyMeasurable (clip k)
    (Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs,G,Function.comp_apply] using abs_clipIncidenceCurrent_le (hclip k)
        (rootedInfinitePolynomialAt (B := B) lineCap trailCap incompleteCap expansion rank a i (order k) (coeff k) z))
  have hconv k : ∀ᵐ z ∂μ, ∀ᶠ n in atTop, F n k z = G k z := by
    filter_upwards [rootedPolynomialAt_eventually_eq (B := B) lineCap trailCap incompleteCap expansion
      rank hr hb p rate hpos a i (order k) (coeff k)] with z hz
    exact hz.mono fun _ h => congrArg (clipIncidenceCurrent (clip k)) h
  have hc k l : eLpNorm (G k - G l) 2 μ ≤ error k + error l := by
    apply Lp.eLpNorm_le_of_ae_tendsto (hfinite k l)
      (fun n => ((hF n k).sub (hF n l)).aestronglyMeasurable)
      ((hG k).sub (hG l)).aestronglyMeasurable
    filter_upwards [hconv k,hconv l] with z hk hl
    apply tendsto_const_nhds.congr'
    filter_upwards [hk,hl] with n hn hm
    exact (congrArg₂ (· - ·) hn hm).symm
  let g k : Lp ℝ 2 μ := (hLp k).toLp (G k)
  have hcmp (k l : ℕ) :
      eLpNorm ((g k : _ → ℝ) - (g l : _ → ℝ)) 2 μ ≤ error k + error l := by
    rw [eLpNorm_congr_ae ((MemLp.coeFn_toLp (hLp k)).sub (MemLp.coeFn_toLp (hLp l)))]
    exact hc k l
  have hC : CauchySeq g := by
    apply (Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm g).mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun kl => hcmp kl.1 kl.2)
    rw [← prod_atTop_atTop_eq]
    simpa only [Function.comp_apply,add_zero] using (herror.comp tendsto_fst).add
      (herror.comp tendsto_snd)
  obtain ⟨j,hj⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨j,?_⟩
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' g j).mp hj
  refine ht.congr fun k => ?_
  exact eLpNorm_congr_ae ((MemLp.coeFn_toLp (hLp k)).sub EventuallyEq.rfl)

end LorentzMirror.Homogenization
