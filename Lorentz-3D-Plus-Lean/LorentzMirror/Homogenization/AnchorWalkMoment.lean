import LorentzMirror.Homogenization.ZeroWalkDisplacementBound

open Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b d B : ℕ} [NeZero b] [NeZero B]

private theorem norm_zeroWalkPortMean_le (L M K slope : ℝ) (forward : Bool)
    (f : ZeroWalkView b d B → Option (Port d) → ℝ) (v : ZeroWalkView b d B)
    (C : ℝ) (hC : ∀ q, ‖f v q‖ ≤ C) : ‖zeroWalkPortMean L M K slope forward f v‖ ≤ C := by
  unfold zeroWalkPortMean
  simpa using (norm_integral_le_of_norm_le_const (Eventually.of_forall hC) :
    ‖∫ q, f v q ∂zeroWalkPortKernel L M K slope forward v‖ ≤ _)

theorem norm_zeroWalkCenteredSum_le (L M K slope : ℝ) (forward : Bool)
    (f : ZeroWalkView b d B → Option (Port d) → ℝ) (C : ℝ)
    (hC : ∀ v q, ‖f v q‖ ≤ C) (n : ℕ) (h : ZeroWalkHistory b d B n) :
    ‖zeroWalkCenteredSum L M K slope forward f n h‖ ≤ (n : ℝ)*(2*C) := by
  induction n with
  | zero => simp [zeroWalkCenteredSum]
  | succ n ih =>
    let v := zeroWalkHistoryView L M K slope n h.1
    have hmean := norm_zeroWalkPortMean_le L M K slope forward f v C (hC v)
    have hf := hC v h.2
    have hstep := norm_sub_le (f v h.2) (zeroWalkPortMean L M K slope forward f v)
    have hs := norm_add_le (zeroWalkCenteredSum L M K slope forward f n h.1)
      (f v h.2 - zeroWalkPortMean L M K slope forward f v)
    have hh := ih h.1
    change ‖zeroWalkCenteredSum L M K slope forward f n h.1 +
      (f v h.2 - zeroWalkPortMean L M K slope forward f v)‖ ≤ (↑(n+1) : ℝ)*(2*C)
    push_cast
    linarith

/-- Bounded observables of the actual sampled physical ports have the
fourth-moment estimate needed for truncation and re-centering in the
harmonic-gradient uniqueness argument. -/
theorem zeroWalkCenteredSum_fourthMoment_le (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (forward : Bool) (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (f : ZeroWalkView b d B → Option (Port d) → ℝ) (hf : Measurable (Function.uncurry f))
    (C : ℝ) (hC : 0 ≤ C) (hfb : ∀ v q, ‖f v q‖ ≤ C) (n : ℕ) :
    let μ := zeroWalkFinitePathLaw L M K slope p rank hr forward n
    (∫ h, (zeroWalkCenteredSum L M K slope forward f n h)^4 ∂μ) ≤
      8*(2*C)^4*(n : ℝ)^2 := by
  let c := 2*C
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let τ := zeroWalkPalmLaw (b := b) (B := B) L M K slope p rank ⊗ₘ zeroWalkPortKernel L M K slope forward
  letI : IsProbabilityMeasure (zeroWalkPalmLaw (b := b) (B := B) L M K slope p rank) :=
    isProbabilityMeasure_zeroWalkPalmLaw L M K slope p rank hpos (zeroWalkRootMass_ne_top L M K slope p rank hr)
  letI : IsProbabilityMeasure τ := ⟨Measure.compProd_apply_univ.trans measure_univ⟩
  let g (e : ZeroWalkView b d B × Option (Port d)) :=
    f e.1 e.2 - zeroWalkPortMean L M K slope forward f e.1
  have hgm : Measurable g := hf.sub ((measurable_zeroWalkPortMean L M K slope forward f hf).comp measurable_fst)
  have hgb e : ‖g e‖ ≤ c := by
    calc
      ‖g e‖ ≤ ‖f e.1 e.2‖ + ‖zeroWalkPortMean L M K slope forward f e.1‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (hfb e.1 e.2) (norm_zeroWalkPortMean_le L M K slope forward f e.1 C (hfb e.1))
      _ = c := (two_mul C).symm
  have hg2 : Integrable (fun e => (g e)^2) τ := by
    apply Integrable.of_bound (hgm.pow_const 2).aestronglyMeasurable (c^2)
    exact Eventually.of_forall fun e => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hgb e) _
  have hvar : (∫ e, (g e)^2 ∂τ) ≤ c^2 := by
    calc
      _ ≤ ∫ _ : ZeroWalkView b d B × Option (Port d), c^2 ∂τ :=
        integral_mono hg2 (integrable_const _) (fun e => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgb e) _)
      _ = _ := by simp
  induction n with
  | zero => simp [zeroWalkCenteredSum]
  | succ k ih =>
    let μ := zeroWalkFinitePathLaw (b := b) (B := B) L M K slope p rank hr forward (k+1)
    let ν := zeroWalkFinitePathLaw (b := b) (B := B) L M K slope p rank hr forward k
    let S := zeroWalkCenteredSum L M K slope forward f k
    let A (h : ZeroWalkHistory b d B (k+1)) := S h.1
    let H (h : ZeroWalkHistory b d B (k+1)) := g (zeroWalkHistoryView L M K slope k h.1,h.2)
    letI : IsProbabilityMeasure μ := zeroWalkFinitePathLaw_isProbability L M K slope p rank hr forward hpos (k+1)
    have hp := zeroWalkFinitePathLaw_prefix L M K slope p rank hr forward hpos k
    have hS := measurable_zeroWalkCenteredSum L M K slope p rank hr forward f hf k
    have hA : Measurable A := hS.comp measurable_fst
    have hv : Measurable (fun h : ZeroWalkHistory b d B k × Option (Port d) =>
        zeroWalkHistoryView L M K slope k h.1) :=
      (measurable_zeroWalkHistoryView L M K slope p rank hr k).comp measurable_fst
    have hH : Measurable H := hgm.comp (hv.prodMk measurable_snd)
    have hAn (h : ZeroWalkHistory b d B (k+1)) : ‖A h‖ ≤ (k : ℝ)*c :=
      norm_zeroWalkCenteredSum_le L M K slope forward f C hfb k h.1
    have hHn (h : ZeroWalkHistory b d B (k+1)) : ‖H h‖ ≤ c := hgb _
    have hAint (m : ℕ) : Integrable (fun h => (A h)^m) μ := by
      apply Integrable.of_bound (hA.pow_const m).aestronglyMeasurable (((k : ℝ)*c)^m)
      exact Eventually.of_forall fun h => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hAn h) _
    have hcross : Integrable (fun h => (A h)^3 * H h) μ :=
      (hAint 3).mul_bdd hH.aestronglyMeasurable (Eventually.of_forall hHn)
    have hcross0 : (∫ h, (A h)^3 * H h ∂μ) = 0 :=
      zeroWalkFinitePath_centered_orthogonal L M K slope p rank hr forward hpos k f
        (fun h => (S h)^3) hcross
    have hA2 : (∫ h, (A h)^2 ∂μ) ≤ (k : ℝ)*c^2 := by
      calc
        _ = ∫ h, (S h)^2 ∂ν := by
          calc
            _ = ∫ h, (S h)^2 ∂μ.map (Prod.fst : ZeroWalkHistory b d B (k+1) → ZeroWalkHistory b d B k) :=
              (integral_map hp.measurable.aemeasurable (hS.pow_const 2).aestronglyMeasurable).symm
            _ = _ := by rw [hp.map_eq]
        _ = (k : ℝ) * ∫ e, (g e)^2 ∂τ :=
          (zeroWalkCenteredSum_secondMoment L M K slope p rank hr hb hmiss forward hpos f hf hg2 k).2
        _ ≤ _ := mul_le_mul_of_nonneg_left hvar (by positivity)
    have hA4 : (∫ h, (A h)^4 ∂μ) ≤ 8*c^4*(k : ℝ)^2 := by
      calc
        _ = ∫ h, (S h)^4 ∂ν := by
          calc
            _ = ∫ h, (S h)^4 ∂μ.map (Prod.fst : ZeroWalkHistory b d B (k+1) → ZeroWalkHistory b d B k) :=
              (integral_map hp.measurable.aemeasurable (hS.pow_const 4).aestronglyMeasurable).symm
            _ = _ := by rw [hp.map_eq]
        _ ≤ _ := ih
    have hsum : Integrable (fun h => (A h + H h)^4) μ := by
      apply Integrable.of_bound ((hA.add hH).pow_const 4).aestronglyMeasurable ((((k : ℝ)*c)+c)^4)
      exact Eventually.of_forall fun h => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add (hAn h) (hHn h))) _
    let Q h := (A h)^4 + 4*((A h)^3 * H h) + (8*c^2)*(A h)^2 + 3*c^4
    have hQ : Integrable Q μ := (((hAint 4).add (hcross.const_mul 4)).add
      ((hAint 2).const_mul _)).add (integrable_const _)
    have hle (h : ZeroWalkHistory b d B (k+1)) : (A h + H h)^4 ≤ Q h := by
      have h2 : (H h)^2 ≤ c^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hHn h) _
      have h4 : (H h)^4 ≤ c^4 := by
        calc
          _ = ((H h)^2)^2 := by ring
          _ ≤ (c^2)^2 := pow_le_pow_left₀ (sq_nonneg _) h2 _
          _ = _ := by ring
      have hprod := mul_le_mul_of_nonneg_left h2 (sq_nonneg (A h))
      dsimp [Q]
      nlinarith [sq_nonneg (A h * H h - (H h)^2)]
    change (∫ h, (A h + H h)^4 ∂μ) ≤ _
    refine (integral_mono hsum hQ hle).trans ?_
    have h1 : (∫ h, (A h)^4+4*((A h)^3*H h) ∂μ) = (∫ h, (A h)^4 ∂μ) := by
      have he := integral_add (hAint 4) (hcross.const_mul 4)
      change (∫ h, (A h)^4+4*((A h)^3*H h) ∂μ) =
        (∫ h, (A h)^4 ∂μ)+(∫ h, 4*((A h)^3*H h) ∂μ) at he
      rw [he,integral_const_mul,hcross0,mul_zero,add_zero]
    have h2 : (∫ h, (A h)^4+4*((A h)^3*H h)+(8*c^2)*(A h)^2 ∂μ) =
        (∫ h, (A h)^4 ∂μ)+(8*c^2)*(∫ h, (A h)^2 ∂μ) := by
      calc
        _ = (∫ h, (A h)^4+4*((A h)^3*H h) ∂μ)+(∫ h, (8*c^2)*(A h)^2 ∂μ) :=
          integral_add ((hAint 4).add (hcross.const_mul 4)) ((hAint 2).const_mul _)
        _ = _ := by rw [h1,integral_const_mul]
    calc
      _ = (∫ h, (A h)^4 ∂μ)+(8*c^2)*(∫ h, (A h)^2 ∂μ)+3*c^4 := by
        calc
          _ = (∫ h, (A h)^4+4*((A h)^3*H h)+(8*c^2)*(A h)^2 ∂μ) +
              (∫ _ : ZeroWalkHistory b d B (k+1), 3*c^4 ∂μ) :=
            integral_add (((hAint 4).add (hcross.const_mul 4)).add ((hAint 2).const_mul _))
              (integrable_const _)
          _ = _ := by rw [h2]; simp
      _ ≤ (8*c^4*(k : ℝ)^2)+(8*c^2)*((k : ℝ)*c^2)+3*c^4 :=
        add_le_add (add_le_add hA4 (mul_le_mul_of_nonneg_left hA2 (by positivity))) le_rfl
      _ ≤ _ := by
        push_cast
        change _ ≤ 8*c^4*((k : ℝ)+1)^2
        nlinarith [mul_nonneg (pow_nonneg hc 4) (show 0 ≤ (k : ℝ) by positivity)]

end LorentzMirror.Homogenization
