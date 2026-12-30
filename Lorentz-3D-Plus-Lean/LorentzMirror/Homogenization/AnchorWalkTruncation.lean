import LorentzMirror.Homogenization.AnchorWalkMoment

open Filter MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b d B : ℕ} [NeZero b] [NeZero B]

private theorem zeroWalkCenteredSum_sub (L M K slope : ℝ) (forward : Bool)
    (f g : ZeroWalkView b d B → Option (Port d) → ℝ) (n : ℕ) (h : ZeroWalkHistory b d B n) :
    zeroWalkCenteredSum L M K slope forward f n h - zeroWalkCenteredSum L M K slope forward g n h =
      zeroWalkCenteredSum L M K slope forward (fun v q => f v q-g v q) n h := by
  induction n with
  | zero => simp [zeroWalkCenteredSum]
  | succ n ih =>
    simp only [zeroWalkCenteredSum,zeroWalkPortMean]
    rw [integral_sub Integrable.of_finite Integrable.of_finite]
    have hn := ih h.1
    unfold zeroWalkPortMean at hn
    linarith

private noncomputable def portTruncate (f : ZeroWalkView b d B → Option (Port d) → ℝ)
    (c : ℕ) (v : ZeroWalkView b d B) (q : Option (Port d)) : ℝ :=
  if ‖f v q‖ ≤ (c : ℝ) then f v q else 0

/-- Recentered truncations of the actual physical port martingale have
an error bounded uniformly in the history length after Brownian
normalization. -/
theorem zeroWalkCenteredSum_uniform_truncation (L M K slope p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (forward : Bool) (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (f : ZeroWalkView b d B → Option (Port d) → ℝ) (hf : Measurable (Function.uncurry f))
    (hsecond : Integrable (fun e => (f e.1 e.2)^2)
      ((zeroWalkPalmLaw L M K slope p rank) ⊗ₘ (zeroWalkPortKernel L M K slope forward)))
    (e : ℝ) (he : 0 < e) :
    ∃ (c : ℕ) (g : ZeroWalkView b d B → Option (Port d) → ℝ),
      Measurable (Function.uncurry g) ∧ (∀ v q, ‖g v q‖ ≤ (c : ℝ)) ∧
      ∀ n, let μ := zeroWalkFinitePathLaw L M K slope p rank hr forward n
           let D h := zeroWalkCenteredSum L M K slope forward f n h -
             zeroWalkCenteredSum L M K slope forward g n h
           Integrable (fun h => (D h)^2) μ ∧ (∫ h, (D h)^2 ∂μ) ≤ (n : ℝ)*e := by
  let μ := zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank
  let κ := zeroWalkPortKernel (B := B) (b := b) (d := d) L M K slope forward
  letI : IsProbabilityMeasure (zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank) :=
    isProbabilityMeasure_zeroWalkPalmLaw L M K slope p rank hpos (zeroWalkRootMass_ne_top L M K slope p rank hr)
  let R (c : ℕ) (v : ZeroWalkView b d B) (q : Option (Port d)) := f v q - portTruncate f c v q
  have hgm c : Measurable (Function.uncurry (portTruncate f c)) := by
    exact Measurable.ite (measurableSet_le hf.norm measurable_const) hf measurable_const
  have hR c : Measurable (Function.uncurry (R c)) := hf.sub (hgm c)
  have hdom c (x : ZeroWalkView b d B × Option (Port d)) : ‖(R c x.1 x.2)^2‖ ≤ (f x.1 x.2)^2 := by
    by_cases h : ‖f x.1 x.2‖ ≤ (c : ℝ)
    · dsimp only [R]
      rw [portTruncate,ite_eq_left h,sub_self,zero_pow (by decide),norm_zero]
      exact sq_nonneg _
    · dsimp only [R]
      rw [portTruncate,ite_eq_right h,sub_zero,Real.norm_of_nonneg (sq_nonneg _)]
  have hR2 c : Integrable (fun x => (R c x.1 x.2)^2) (μ ⊗ₘ κ) :=
    hsecond.mono' ((hR c).pow_const 2).aestronglyMeasurable (Eventually.of_forall (hdom c))
  have hlimit : Tendsto (fun c => ∫ x, (R c x.1 x.2)^2 ∂(μ ⊗ₘ κ)) atTop (𝓝 0) := by
    have hzero : (∫ _ : ZeroWalkView b d B × Option (Port d), (0 : ℝ) ∂(μ ⊗ₘ κ)) = 0 := integral_zero _ _
    rw [← hzero]
    apply tendsto_integral_filter_of_dominated_convergence (fun x => (f x.1 x.2)^2)
    · exact Eventually.of_forall fun c => ((hR c).pow_const 2).aestronglyMeasurable
    · exact Eventually.of_forall fun c => Eventually.of_forall (hdom c)
    · exact hsecond
    · exact Eventually.of_forall fun x => tendsto_const_nhds.congr' (by
        filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop ‖f x.1 x.2‖)]
          with c hc
        dsimp only [R]
        rw [portTruncate,ite_eq_left hc,sub_self,zero_pow (by decide)])
  obtain ⟨c,hc⟩ := ((tendsto_order.mp hlimit).2 e he).exists
  refine ⟨c,portTruncate f c,hgm c,?_,?_⟩
  · intro v q
    by_cases h : ‖f v q‖ ≤ (c : ℝ)
    · rwa [portTruncate,ite_eq_left h]
    · rw [portTruncate,ite_eq_right h,norm_zero]
      exact Nat.cast_nonneg c
  intro n
  have hi := zeroWalkCenteredStep_integrable L M K slope p rank hr forward hpos (R c) (hR c) (hR2 c)
  have hov := zeroWalkCenteredSum_secondMoment L M K slope p rank hr hb hmiss forward hpos (R c) (hR c) hi n
  simp_rw [zeroWalkCenteredSum_sub]
  refine ⟨hov.1, hov.2.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  refine le_trans ?_ hc.le
  rw [Measure.integral_compProd hi,Measure.integral_compProd (hR2 c)]
  apply integral_mono
  · exact (Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi |>.2.congr
      (Eventually.of_forall fun v => by simp [Real.norm_of_nonneg (sq_nonneg (_ : ℝ))])
  · exact (Measure.integrable_compProd_iff (hR2 c).aestronglyMeasurable).mp (hR2 c) |>.2.congr
      (Eventually.of_forall fun v => by simp [Real.norm_of_nonneg (sq_nonneg (_ : ℝ))])
  · intro v
    dsimp only [Prod.fst,Prod.snd]
    rw [zeroWalkPortMean_variance]
    exact sub_le_self _ (sq_nonneg _)

end LorentzMirror.Homogenization
