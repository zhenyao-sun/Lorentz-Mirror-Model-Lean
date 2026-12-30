import LorentzMirror.Homogenization.RareRoot.EscapeCountApproximation
import Mathlib.Probability.Moments.Variance

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments.CutVolume

variable {d : ℕ}

/-- Physical starts with overlapping radius-m test cubes occur in
the actual radius-2m cube about the first start. -/
theorem escapeThroughSites_overlap_mem {a b : State d} (m : ℕ)
    (h : ¬ Disjoint (escapeThroughSites a m) (escapeThroughSites b m)) :
    b.1 ∈ escapeThroughSites a (2*m) := by
  obtain ⟨x,ha,hb⟩ := Finset.not_disjoint_iff.mp h
  apply mem_cellSites_iff_coordinates.mpr
  intro i
  have h₁ := (mem_cellSites_iff_coordinates.mp ha) i
  have h₂ := (mem_cellSites_iff_coordinates.mp hb) i
  change a.1 i - (m : ℤ) ≤ x i ∧ x i < a.1 i - (m : ℤ) + ((2*m+1 : ℕ) : ℤ) at h₁
  change b.1 i - (m : ℤ) ≤ x i ∧ x i < b.1 i - (m : ℤ) + ((2*m+1 : ℕ) : ℤ) at h₂
  change a.1 i - ((2*m : ℕ) : ℤ) ≤ b.1 i ∧
    b.1 i < a.1 i - ((2*m : ℕ) : ℤ) + ((2*(2*m)+1 : ℕ) : ℤ)
  push_cast at h₁ h₂ ⊢
  omega

theorem escapeThroughSites_card_le (a : State d) (m : ℕ) :
    (escapeThroughSites a m).card ≤ (2*m+1)^d := by
  unfold escapeThroughSites cellSites
  exact Finset.card_image_le.trans (by simp)

/-- The variance bound for the actual finite nonreturning-bond
proxies at a fixed physical direction. It applies to arbitrary
bounded deterministic spatial test weights. -/
theorem escapeThrough_weighted_centered_sq_le (p : ℝ) (v : Port d) (m : ℕ)
    (W : Finset (Site d)) (weight : Site d → ℝ) (hw : ∀ x ∈ W, |weight x| ≤ 1) :
    let μ := environmentLaw d p
    let q := μ.real (escapeThrough (0,v) m)
    (∫ ω, (∑ x ∈ W, weight x *
      ((if ω ∈ escapeThrough (x,v) m then (1 : ℝ) else 0) - q))^2 ∂μ) ≤
      (W.card : ℝ) * ((2*(2*m)+1)^d : ℕ) := by
  intro μ q
  let _ : IsProbabilityMeasure μ := by unfold μ environmentLaw; infer_instance
  let event (x : Site d) := escapeThrough (x,v) m
  let D (x : Site d) (b : Bool) := weight x * ((if b then (1 : ℝ) else 0) - q)
  let X (x : Site d) (ω : Environment d) := D x (decide (ω ∈ event x))
  have hX (x : Site d) (ω : Environment d) :
      X x ω = weight x * ((event x).indicator (fun _ => (1 : ℝ)) ω - q) := by
    by_cases h : ω ∈ event x <;> simp [X,D,h]
  simp_rw [show ∀ x ω, weight x *
      ((if ω ∈ escapeThrough (x,v) m then (1 : ℝ) else 0) - q) = X x ω by
        intro x ω; rw [hX]; rfl]
  have hq₀ : 0 ≤ q := ENNReal.toReal_nonneg
  have hq₁ : q ≤ 1 := by
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by norm_num)).mpr (prob_le_one)
  have hbound (x : Site d) (hx : x ∈ W) (ω : Environment d) : ‖X x ω‖ ≤ 1 := by
    rw [hX,Real.norm_eq_abs,abs_mul]
    have h : |(event x).indicator (fun _ => (1 : ℝ)) ω - q| ≤ 1 := by
      by_cases h : ω ∈ event x <;> simp [indicator_apply,h,abs_le] <;> constructor <;> linarith
    exact (mul_le_mul (hw x hx) h (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans (by norm_num)
  have hLp (x : Site d) (hx : x ∈ W) : MemLp (X x) 2 μ := by
    have hm : Measurable (X x) := by
      rw [show X x = fun ω => weight x * ((event x).indicator (fun _ => (1 : ℝ)) ω - q)
        from funext (hX x)]
      exact measurable_const.mul (((measurable_const : Measurable (fun _ : Environment d => (1 : ℝ))).indicator
        (measurableSet_escapeThrough (x,v) m)).sub_const q)
    exact MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ (hbound x hx))
  have hmean (x : Site d) : (∫ ω, X x ω ∂μ) = 0 := by
    simp_rw [hX]
    rw [integral_const_mul,integral_sub ((integrable_const _).indicator (measurableSet_escapeThrough _ _))
      (integrable_const _),integral_indicator (measurableSet_escapeThrough _ _),setIntegral_const,
      integral_const]
    simp only [smul_eq_mul,mul_one,probReal_univ]
    have he := escapeThrough_translate p (0,v) x m
    have es : shiftState x ((0,v) : State d) = (x,v) := by simp [shiftState]
    rw [es] at he
    have hqr : μ.real (event x) = q := congrArg ENNReal.toReal he
    rw [hqr,one_mul,sub_self,mul_zero]
  have hCov (x y : Site d) (hx : x ∈ W) (hy : y ∈ W) :
      cov[X x, X y; μ] ≤
        if y ∈ escapeThroughSites (x,v) (2*m) then (1 : ℝ) else 0 := by
    split_ifs with hy'
    · rw [covariance_eq_sub (hLp x hx) (hLp y hy),hmean,hmean,zero_mul,sub_zero]
      calc
        _ ≤ ∫ _ : Environment d, (1 : ℝ) ∂μ := by
          apply integral_mono ((hLp x hx).integrable_mul (hLp y hy)) (integrable_const _)
          intro ω
          change X x ω * X y ω ≤ 1
          exact (le_abs_self _).trans (by
            rw [abs_mul]
            simpa only [Real.norm_eq_abs,mul_one] using
              mul_le_mul (hbound x hx ω) (hbound y hy ω) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1))
        _ = 1 := by simp
    · have hdis : Disjoint (escapeThroughSites (x,v) m) (escapeThroughSites (y,v) m) :=
        by_contra fun h => hy' (escapeThroughSites_overlap_mem m h)
      have hi := (escapeThrough_indepFun p (x,v) (y,v) m m hdis).comp
        (measurable_of_countable (D x)) (measurable_of_countable (D y))
      exact (hi.covariance_eq_zero (hLp x hx) (hLp y hy)).le
  have hLs : MemLp (fun ω => ∑ x ∈ W, X x ω) 2 μ := memLp_finsetSum _ fun x hx => hLp x hx
  have hzero : (∫ ω, ∑ x ∈ W, X x ω ∂μ) = 0 := by
    rw [integral_finsetSum _ (fun x hx => (hLp x hx).integrable (by norm_num))]
    simp only [hmean,Finset.sum_const_zero]
  rw [← show Var[fun ω => ∑ x ∈ W, X x ω; μ] = (∫ ω, (∑ x ∈ W, X x ω)^2 ∂μ) by
        rw [variance_eq_integral hLs.aemeasurable,hzero]; simp only [sub_zero],
    variance_fun_sum' (fun x hx => hLp x hx)]
  calc
    _ ≤ ∑ x ∈ W, ∑ y ∈ W, if y ∈ escapeThroughSites (x,v) (2*m) then (1 : ℝ) else 0 :=
      Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hCov x y hx hy
    _ ≤ ∑ _x ∈ W, (((2*(2*m)+1)^d : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast ((Finset.card_le_card (show
        W.filter (fun y => y ∈ escapeThroughSites (x,v) (2*m)) ⊆ escapeThroughSites (x,v) (2*m)
        from fun y hy => (Finset.mem_filter.mp hy).2)).trans (escapeThroughSites_card_le (x,v) (2*m)))
    _ = _ := by simp [nsmul_eq_mul]

/-- The physical original-law nonreturning probability in a
specified direction does not depend on the start site. -/
theorem nonreturning_mass_start_independent (p : ℝ) (x : Site d) (v : Port d) :
    environmentLaw d p {ω | Nonreturning ω (x,v)} =
      environmentLaw d p {ω | Nonreturning ω (0,v)} := by
  have h : {ω | Nonreturning ω (x,v)} =
      translate x ⁻¹' {ω | Nonreturning ω (0,v)} := by
    ext ω
    simpa [shiftState] using (nonreturning_translate_iff ω x (0,v)).symm
  rw [h,(translate_preserves p x).measure_preimage (measurableSet_nonreturning _).nullMeasurableSet]

/-- The weighted count error for the actual nonreturning bonds,
before multiplication by the cut rate. -/
noncomputable def originalEscapeCountError (p : ℝ) (v : Port d)
    (W : Finset (Site d)) (weight : Site d → ℝ) (ω : Environment d) : ℝ :=
  let q := (environmentLaw d p).real {ω' | Nonreturning ω' (0,v)}
  ∑ x ∈ W, weight x * ((if Nonreturning ω (x,v) then (1 : ℝ) else 0) - q)

/-- The finite-local variance and the monotone matching approximation
give the original spatial count error in mean absolute value. -/
theorem originalEscapeCountError_integral_abs_le (p : ℝ) (v : Port d) (m : ℕ)
    (W : Finset (Site d)) (weight : Site d → ℝ) (hw : ∀ x ∈ W, |weight x| ≤ 1) :
    let μ := environmentLaw d p
    let q := μ.real (escapeThrough (0,v) m) - μ.real {ω | Nonreturning ω (0,v)}
    (∫ ω, |originalEscapeCountError p v W weight ω| ∂μ) ≤
      Real.sqrt ((W.card : ℝ) * ((2*(2*m)+1)^d : ℕ)) + 2 * W.card * q := by
  intro μ q
  let _ : IsProbabilityMeasure μ := by unfold μ environmentLaw; infer_instance
  let A (x : Site d) : Set (Environment d) := {ω | Nonreturning ω (x,v)}
  let P (x : Site d) := escapeThrough (x,v) m
  let ind (S : Set (Environment d)) := S.indicator (fun _ => (1 : ℝ))
  let ψ (ω : Environment d) := ∑ x ∈ W, weight x * (ind (P x) ω - μ.real (P 0))
  let diff (x : Site d) (ω : Environment d) := ind (P x) ω - ind (A x) ω
  have hA (x : Site d) : MeasurableSet (A x) := measurableSet_nonreturning _
  have hP (x : Site d) : MeasurableSet (P x) := measurableSet_escapeThrough _ _
  have hsub (x : Site d) : A x ⊆ P x := fun ω h n hn _ => h n hn
  have hdiff (x : Site d) (ω : Environment d) : 0 ≤ diff x ω := by
    by_cases ha : ω ∈ A x
    · simp [diff,ind,ha,hsub x ha]
    · by_cases hp : ω ∈ P x <;> simp [diff,ind,ha,hp]
  have hini (x : Site d) :
      (∫ ω, diff x ω ∂μ) = q := by
    unfold diff ind
    rw [integral_sub ((integrable_const _).indicator (hP x)) ((integrable_const _).indicator (hA x)),
      integral_indicator (hP x),integral_indicator (hA x),setIntegral_const,setIntegral_const]
    simp only [smul_eq_mul,mul_one]
    have hp := escapeThrough_translate p (0,v) x m
    have es : shiftState x ((0,v) : State d) = (x,v) := by simp [shiftState]
    rw [es] at hp
    change μ.real (P x) - μ.real (A x) = μ.real (P 0) - μ.real (A 0)
    rw [show μ.real (P x) = μ.real (P 0) from congrArg ENNReal.toReal hp,
      show μ.real (A x) = μ.real (A 0) from congrArg ENNReal.toReal (nonreturning_mass_start_independent p x v)]
  have hq : 0 ≤ q := by
    rw [← hini 0]
    exact integral_nonneg (hdiff 0)
  have hψ : MemLp ψ 2 μ := by
    apply memLp_finsetSum
    intro x hx
    have hmeas : Measurable (ind (P x)) := measurable_const.indicator (hP x)
    have hp₀ : 0 ≤ μ.real (P 0) := ENNReal.toReal_nonneg
    have hp₁ : μ.real (P 0) ≤ 1 :=
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by norm_num)).mpr prob_le_one
    refine MemLp.of_bound (measurable_const.mul (hmeas.sub_const _)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    have h : |ind (P x) ω - μ.real (P 0)| ≤ 1 := by
      by_cases h : ω ∈ P x <;> simp [ind,h,abs_le] <;> linarith
    exact (mul_le_mul (hw x hx) h (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans (by norm_num)
  have hψabs : (∫ ω, |ψ ω| ∂μ) ≤ Real.sqrt ((W.card : ℝ) * ((2*(2*m)+1)^d : ℕ)) := by
    have h₂ : (∫ ω, ψ ω ^ 2 ∂μ) ≤ (W.card : ℝ) * ((2*(2*m)+1)^d : ℕ) := by
      simpa [ψ,ind,indicator_apply,P] using escapeThrough_weighted_centered_sq_le p v m W weight hw
    have hv := variance_nonneg (fun ω => ‖ψ ω‖) μ
    rw [variance_eq_sub hψ.norm] at hv
    have hv' : 0 ≤ (∫ ω, ψ ω ^ 2 ∂μ) - (∫ ω, |ψ ω| ∂μ)^2 := by
      simpa [Pi.pow_apply,Real.norm_eq_abs,sq_abs] using hv
    exact (Real.le_sqrt (integral_nonneg fun _ => abs_nonneg _) (by positivity)).mpr
      ((sub_nonneg.mp hv').trans h₂)
  have hp (ω : Environment d) :
      |originalEscapeCountError p v W weight ω| ≤ |ψ ω| + ∑ x ∈ W, (diff x ω + q) := by
    have h : originalEscapeCountError p v W weight ω =
        ψ ω + ∑ x ∈ W, weight x * (q - diff x ω) := by
      unfold originalEscapeCountError ψ
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      change weight x * (ind (A x) ω - μ.real (A 0)) =
        weight x * (ind (P x) ω - μ.real (P 0)) + weight x * (q - diff x ω)
      dsimp [q,diff]
      ring
    rw [h]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun x hx => ?_)))
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hw x hx)).trans ?_
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hq,abs_of_nonneg (hdiff x ω),add_comm])
  have hDi (x : Site d) : Integrable (diff x) μ :=
    ((integrable_const _).indicator (hP x)).sub ((integrable_const _).indicator (hA x))
  have hQi (x : Site d) : Integrable (fun ω => diff x ω + q) μ :=
    (hDi x).add (integrable_const _)
  have hInt : Integrable (originalEscapeCountError p v W weight) μ := by
    unfold originalEscapeCountError
    apply integrable_finsetSum
    intro x _
    exact (((integrable_const (1 : ℝ)).indicator (hA x)).sub
      (integrable_const (μ.real (A 0)))).const_mul (weight x)
  calc
    _ ≤ ∫ ω, |ψ ω| + ∑ x ∈ W, (diff x ω + q) ∂μ :=
      integral_mono hInt.abs ((hψ.integrable (by norm_num)).abs.add
        (integrable_finsetSum _ fun x _ => hQi x)) hp
    _ = (∫ ω, |ψ ω| ∂μ) + (2 * W.card * q) := by
      rw [integral_add (hψ.integrable (by norm_num)).abs
        (integrable_finsetSum _ fun x _ => hQi x),integral_finsetSum _ (fun x _ => hQi x)]
      have hh (x : Site d) : (∫ ω, diff x ω + q ∂μ) = 2*q := by
        rw [integral_add (hDi x) (integrable_const _),hini,integral_const,probReal_univ,one_smul]
        ring
      simp only [hh,Finset.sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add hψabs le_rfl

/-- Weighted spatial averages of the actual nonreturning indicator
concentrate around the original escape mass times the deterministic
average of the weights. No restriction on the window shape is needed. -/
theorem originalEscapeCountError_average_tendsto (p : ℝ) (v : Port d)
    (W : ℕ → Finset (Site d)) (weight : ℕ → Site d → ℝ)
    (hW : Tendsto (fun k => (W k).card) atTop atTop)
    (hw : ∀ k x, x ∈ W k → |weight k x| ≤ 1) :
    Tendsto (fun k => (∫ ω, |originalEscapeCountError p v (W k) (weight k) ω|
        ∂environmentLaw d p) / ((W k).card : ℝ)) atTop (𝓝 0) := by
  let μ := environmentLaw d p
  let θ := μ.real {ω | Nonreturning ω (0,v)}
  let q (m : ℕ) := μ.real (escapeThrough (0,v) m) - θ
  have hq : Tendsto q atTop (𝓝 0) := by
    have hθ : μ {ω | Nonreturning ω (0,v)} ≠ ∞ := measure_ne_top _ _
    have h := ((ENNReal.tendsto_toReal hθ).comp (escapeThrough_mass_tendsto p (0,v))).sub_const θ
    simpa [q,θ,Measure.real] using h
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨m,hm⟩ := (eventually_atTop.mp (hq.eventually_lt_const
    (show 0 < ε/4 by positivity)))
  let c : ℝ := ((2*(2*m)+1)^d : ℕ)
  have hc : 0 ≤ c := by positivity
  have hcard : Tendsto (fun k => ((W k).card : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hW
  have hr := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hcard)).const_mul (Real.sqrt c)
  have hr' : Tendsto (fun k => Real.sqrt c * (Real.sqrt ((W k).card : ℝ))⁻¹)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using hr
  have hs : ∀ᶠ k in atTop, Real.sqrt c * (Real.sqrt ((W k).card : ℝ))⁻¹ < ε/2 :=
    hr'.eventually_lt_const (by positivity)
  filter_upwards [hs,hcard.eventually (eventually_gt_atTop (0 : ℝ))] with k hk hk₀
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (integral_nonneg fun _ => abs_nonneg _) hk₀.le)]
  let n : ℝ := (W k).card
  have hn : 0 < n := hk₀
  have hn' : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  have hb := div_le_div_of_nonneg_right
    (originalEscapeCountError_integral_abs_le p v m (W k) (weight k) (hw k)) hn.le
  have hright : (Real.sqrt (n*c) + 2*n*q m) / n =
      Real.sqrt c * (Real.sqrt n)⁻¹ + 2*q m := by
    rw [Real.sqrt_mul hn.le,add_div]
    rw [← Real.sq_sqrt hn.le]
    rw [Real.sqrt_sq hn'.le]
    field_simp [hn'.ne']
  change _ ≤ (Real.sqrt (n*c) + 2*n*q m) / n at hb
  rw [hright] at hb
  exact hb.trans_lt (by change Real.sqrt c * (Real.sqrt n)⁻¹ < ε/2 at hk
                        linarith [hm m le_rfl])

end LorentzMirror.Homogenization
