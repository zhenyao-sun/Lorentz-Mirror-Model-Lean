import LorentzMirror.Moments.HeatGradient
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory
open scoped Classical BigOperators Matrix ENNReal

namespace LorentzMirror.Moments

noncomputable section

/-- Minkowski for an integral in a finite weighted edge space. -/
theorem finite_weighted_integral_rpow_norm_le {S X : Type*} [Fintype S]
    [MeasurableSpace X] (μ : Measure X) (m : S → ℝ) (hm : ∀ x, 0 ≤ m x)
    (f : X → S → ℝ) (hf : ∀ i, Integrable (fun t => f t i) μ)
    {r : ℝ} (hr : 1 ≤ r) :
    (∑ i, m i * |∫ t, f t i ∂μ|^r)^(1/r : ℝ) ≤
      ∫ t, (∑ i, m i * |f t i|^r)^(1/r : ℝ) ∂μ := by
  let p := ENNReal.ofReal r
  have hp : p.toReal = r := ENNReal.toReal_ofReal (by linarith)
  letI : Fact (1 ≤ p) := ⟨by exact ENNReal.one_le_ofReal.mpr hr⟩
  let F (t : X) : PiLp p (fun _ : S => ℝ) := WithLp.toLp p (fun i => (m i)^(1/r : ℝ) * f t i)
  have hF : Integrable F μ := Integrable.of_eval_piLp (fun i => (hf i).const_mul ((m i)^(1/r : ℝ)))
  have hnorm (g : S → ℝ) :
      ‖WithLp.toLp p (fun i => (m i)^(1/r : ℝ) * g i)‖ =
        (∑ i, m i * |g i|^r)^(1/r : ℝ) := by
    rw [PiLp.norm_eq_sum (by rw [hp]; linarith), hp]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change |(m i)^(1/r : ℝ) * g i|^r = _
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hm i) _),
      Real.mul_rpow (Real.rpow_nonneg (hm i) _) (abs_nonneg _),
      ← Real.rpow_mul (hm i), div_mul_cancel₀ _ (show r ≠ 0 by linarith), Real.rpow_one]
  have he : (∫ t, F t ∂μ) = WithLp.toLp p (fun i => (m i)^(1/r : ℝ) * ∫ t, f t i ∂μ) := by
    ext i
    change (PiLp.proj (𝕜 := ℝ) p (fun _ : S => ℝ) i) (∫ t, F t ∂μ) = _
    rw [← ContinuousLinearMap.integral_comp_comm _ hF]
    simpa only [F, PiLp.proj_apply, WithLp.ofLp_toLp] using integral_const_mul ((m i)^(1/r : ℝ)) (fun t => f t i)
  have h := norm_integral_le_integral_norm (μ := μ) (f := F)
  rw [he, hnorm] at h
  simpa only [F, hnorm] using h

namespace DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] [DecidableEq I] (G : DirectedNetwork I T E)

theorem gradient_heat_integrableOn_Ioi (hg : G.ReachesGround) (u : I → ℝ)
    (T₀ : ℝ) (e : E) :
    IntegrableOn (fun t => G.gradient (zeroExtend (G.groundedHeat t *ᵥ u)) e) (Set.Ioi T₀) := by
  have hi (x : I ⊕ T) : IntegrableOn (fun t => zeroExtend (G.groundedHeat t *ᵥ u) x)
      (Set.Ioi T₀) := by
    cases x with
    | inl i => exact G.groundedHeat_mulVec_integrableOn_Ioi hg u T₀ i
    | inr t => simp
  exact (hi (G.head e)).sub (hi (G.tail e))

/-- The actual heat integral beginning at the truncation time. -/
def heatTailPotential (u : I → ℝ) (T₀ : ℝ) (i : I) :=
  ∫ t in Set.Ioi T₀, (G.groundedHeat t *ᵥ u) i

theorem grounded_heatTailPotential (hg : G.ReachesGround) (u : I → ℝ) (T₀ : ℝ) :
    G.grounded (G.heatTailPotential u T₀) = G.groundedHeat T₀ *ᵥ u :=
  G.grounded_integral_heat_tail hg u T₀

theorem grounded_heatTailPotential_zero (hg : G.ReachesGround) (u : I → ℝ) :
    G.grounded (G.heatTailPotential u 0) = u := by
  rw [G.grounded_heatTailPotential hg, groundedHeat]
  simp

end DirectedNetwork

open DirectedNetwork

/-- Integrable heat-current decay transfers to the exact resolvent
tail. In (15) the truncation-error exponents are r=2 and β=17/15. -/
theorem weighted_heatTailPotential_norm_le {Ω : Type*} [Fintype Ω]
    {I T E : Ω → Type*} [∀ z, Fintype (I z)] [∀ z, DecidableEq (I z)] [∀ z, Fintype (E z)]
    (G : ∀ z, DirectedNetwork (I z) (T z) (E z)) (hg : ∀ z, (G z).ReachesGround)
    (u : ∀ z, I z → ℝ) (m : Ω → ℝ) (hm : ∀ z, 0 ≤ m z)
    {r : ℝ} (hr : 1 ≤ r) {β : ℝ} (hβ : 1 < β) {C : ℝ} (hC : 0 ≤ C)
    {T₀ : ℝ} (hT : 0 < T₀)
    (decay : ∀ t > T₀, (∑ z, m z * ∑ e,
      |(G z).gradient (zeroExtend ((G z).groundedHeat t *ᵥ u z)) e|^r)^(1/r : ℝ) ≤ C * t^(-β)) :
    (∑ z, m z * ∑ e, |(G z).gradient (zeroExtend ((G z).heatTailPotential (u z) T₀)) e|^r)^(1/r : ℝ) ≤
      (C / (β-1)) * T₀^(1-β) := by
  let S := Σ z, E z
  let mass (x : S) := m x.1
  let f (t : ℝ) (x : S) := (G x.1).gradient (zeroExtend ((G x.1).groundedHeat t *ᵥ u x.1)) x.2
  let K (t : ℝ) := (∑ x : S, mass x * |f t x|^r)^(1/r : ℝ)
  let μ := (volume : Measure ℝ).restrict (Set.Ioi T₀)
  have hf (i : S) : Integrable (fun t => f t i) μ :=
    (G i.1).gradient_heat_integrableOn_Ioi (hg i.1) (u i.1) T₀ i.2
  have hM := finite_weighted_integral_rpow_norm_le μ mass (fun i => hm i.1) f hf hr
  have htint : Integrable (fun t => C * t^(-β)) μ :=
    (integrableOn_Ioi_rpow_of_lt (show -β < -1 by linarith) hT).const_mul C
  have hle : (∫ t, K t ∂μ) ≤ ∫ t, C * t^(-β) ∂μ := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun t =>
      Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hm i.1) (Real.rpow_nonneg (abs_nonneg _) _)) _) htint
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with t ht
    simpa only [K,S,mass,f,Fintype.sum_sigma, Finset.mul_sum] using decay t ht
  calc
    _ = (∑ x : S, mass x * |∫ t, f t x ∂μ|^r)^(1/r : ℝ) := by
      simp only [S,mass,f,μ,Fintype.sum_sigma, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro e _
      exact congrArg (fun y : ℝ => m z * |y|^r)
        ((G z).gradient_integral_heat_tail (hg z) (u z) T₀ e)
    _ ≤ _ := hM.trans (hle.trans_eq (by
      dsimp only [μ]
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (show -β < -1 by linarith) hT]
      rw [show -β + 1 = 1-β by ring, show 1-β = -(β-1) by ring, div_neg, neg_div, neg_neg]
      ring))


/-- Integrate a bounded early heat norm and an integrably decaying
late heat norm over the actual grounded solution. With r=17/8 and
β=143/135 this is the full resolvent-norm step of (15). -/
theorem weighted_groundedInverse_gradient_norm_le {Ω : Type*} [Fintype Ω]
    {I T E : Ω → Type*} [∀ z, Fintype (I z)] [∀ z, DecidableEq (I z)] [∀ z, Fintype (E z)]
    (G : ∀ z, DirectedNetwork (I z) (T z) (E z)) (hg : ∀ z, (G z).ReachesGround)
    (u : ∀ z, I z → ℝ) (m : Ω → ℝ) (hm : ∀ z, 0 ≤ m z)
    {r : ℝ} (hr : 1 ≤ r) {β : ℝ} (hβ : 1 < β) {C₀ C₁ : ℝ}
    (early : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (∑ z, m z * ∑ e,
      |(G z).gradient (zeroExtend ((G z).groundedHeat t *ᵥ u z)) e|^r)^(1/r : ℝ) ≤ C₀)
    (late : ∀ t > 1, (∑ z, m z * ∑ e,
      |(G z).gradient (zeroExtend ((G z).groundedHeat t *ᵥ u z)) e|^r)^(1/r : ℝ) ≤ C₁ * t^(-β)) :
    (∑ z, m z * ∑ e, |(G z).gradient (zeroExtend ((G z).heatTailPotential (u z) 0)) e|^r)^(1/r : ℝ) ≤
      C₀ + C₁ / (β-1) := by
  let S := Σ z, E z
  let mass (x : S) := m x.1
  let f (t : ℝ) (x : S) := (G x.1).gradient (zeroExtend ((G x.1).groundedHeat t *ᵥ u x.1)) x.2
  let F (t : ℝ) := (∑ x : S, mass x * |f t x|^r)^(1/r : ℝ)
  let μ := (volume : Measure ℝ).restrict (Set.Ioi 0)
  let majorant (t : ℝ) := if t ≤ 1 then C₀ else C₁ * t^(-β)
  have hf (x : S) : Integrable (fun t => f t x) μ :=
    (G x.1).gradient_heat_integrableOn_Ioi (hg x.1) (u x.1) 0 x.2
  have hM := finite_weighted_integral_rpow_norm_le μ mass (fun x => hm x.1) f hf hr
  have hshort (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) : majorant t = C₀ := if_pos ht.2
  have hlong (t : ℝ) (ht : t ∈ Set.Ioi (1 : ℝ)) : majorant t = C₁ * t^(-β) := if_neg ht.not_ge
  have hs : IntegrableOn majorant (Set.Ioc (0 : ℝ) 1) :=
    (integrableOn_const (C := C₀) (by simp)).congr_fun (fun t ht => (hshort t ht).symm) measurableSet_Ioc
  have hlbase : IntegrableOn (fun t : ℝ => C₁ * t^(-β)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (show -β < -1 by linarith) (by norm_num : (0 : ℝ) < 1)).const_mul C₁
  have hl : IntegrableOn majorant (Set.Ioi (1 : ℝ)) :=
    hlbase.congr_fun (fun t ht => (hlong t ht).symm) measurableSet_Ioi
  have huv : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi (by norm_num)
  have hJ : Integrable majorant μ := by
    change IntegrableOn majorant (Set.Ioi 0)
    rw [← huv]
    exact hs.union hl
  have hdom : (∫ t, F t ∂μ) ≤ ∫ t, majorant t ∂μ := by
    apply integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun t => Real.rpow_nonneg
        (Finset.sum_nonneg fun x _ => mul_nonneg (hm x.1) (Real.rpow_nonneg (abs_nonneg _) _)) _)
      hJ
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with t ht
    by_cases h : t ≤ 1
    · rw [hshort t ⟨ht,h⟩]
      simpa only [F,mass,S,f,Fintype.sum_sigma,Finset.mul_sum] using early t ⟨ht,h⟩
    · rw [hlong t (lt_of_not_ge h)]
      simpa only [F,mass,S,f,Fintype.sum_sigma,Finset.mul_sum] using late t (lt_of_not_ge h)
  have hI : (∫ t, majorant t ∂μ) = C₀ + C₁/(β-1) := by
    change (∫ t in Set.Ioi (0 : ℝ), majorant t) = _
    rw [← huv, setIntegral_union (Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.not_ge h₁.2)
      measurableSet_Ioi hs hl]
    rw [setIntegral_congr_fun measurableSet_Ioc hshort, setIntegral_congr_fun measurableSet_Ioi hlong,
      integral_const_mul, integral_Ioi_rpow_of_lt (show -β < -1 by linarith) (by norm_num : (0 : ℝ) < 1)]
    simp
    rw [show -β + 1 = -(β-1) by ring, div_neg, neg_div, neg_neg, mul_one_div]
  calc
    _ = (∑ x : S, mass x * |∫ t, f t x ∂μ|^r)^(1/r : ℝ) := by
      simp only [S,mass,f,μ,Fintype.sum_sigma,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro e _
      exact congrArg (fun y : ℝ => m z * |y|^r)
        ((G z).gradient_integral_heat_tail (hg z) (u z) 0 e)
    _ ≤ _ := hM.trans (hdom.trans_eq hI)


end
end LorentzMirror.Moments
