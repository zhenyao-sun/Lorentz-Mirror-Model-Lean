import LorentzMirror.Homogenization.PhysicalFluxHeadReadout

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- Original-law compact terminal head cost, controlled by the
named jump moment and transported current squared. -/
theorem rootedHeadProduct_terminal_lintegral_le (L M K h p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (rate : I) (hp : 0 < (rate : ℝ))
    (f : State d → ℂ) (ref : Port d) (hf : ∀ a, ‖f a‖ ≤ 1)
    (J : State d → RootedSignedSample b d → ℝ) (hJ : ∀ t, Measurable (J t))
    (hcov : ∀ q a, ∀ᵐ z ∂positiveObservedLaw b d p rate rank,
      J a (shiftPositiveObserved (B := B) q z) = J (shiftState (cellOffset B q) a) z)
    (i : Fin d) (a : State d) (A V : ℝ≥0∞)
    (hFourth : (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B)
      L M K h rank (.inr a) i 4 z) ∂rootedSignedLaw b d p rate) ≤ A)
    (hV : (∫⁻ z, ∑' r : Site d, positiveObservedSourceTransport (B := B) L M K h
      (fun a z => ENNReal.ofReal ((J a z)^2)) 0 r z ∂positiveObservedLaw b d p rate rank) ≤ V) :
    (∫⁻ z, ENNReal.ofReal ‖rootedHeadProduct (B := B) L M K h rank f J i (.inr a) z‖
      ∂rootedSignedLaw b d p rate) ≤
      V + (ENNReal.ofReal (rate : ℝ))^(1/2 : ℝ) * A^(1/2 : ℝ) := by
  let μ := rootedSignedLaw b d p rate
  let ν := positiveObservedLaw b d p rate rank
  let F := positiveObservedTerminalCurrentSq (B := B) L M K h J a
  let D (z : RootedSignedSample b d) :=
    ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inr a) i 2 z)
  let G (t : State d) (z : RootedSignedSample b d) := ENNReal.ofReal ((J t z)^2)
  have hG t : Measurable (G t) := ((hJ t).pow_const 2).ennreal_ofReal
  have hGc q t : ∀ᵐ z ∂ν, G t (shiftPositiveObserved (B := B) q z) =
      G (shiftState (cellOffset B q) t) z :=
    (hcov q t).mono fun _ hz => congrArg (fun x : ℝ => ENNReal.ofReal (x^2)) hz
  have hF : Measurable F := measurable_positiveObservedTerminalCurrentSq L M K h J hJ a
  have ho := observePositiveSigns_preserves (b := b) p rate rank
  have hFi : (∫⁻ z, F z ∂ν) ≤ V :=
    ((positiveObservedTerminalCurrentSq_lintegral_le (B := B) L M K h p rate rank J a).trans_eq
      (positiveObservedSourceTransport_lintegral_eq_root (B := B) L M K h p rate hp rank hr hb ref
        G hG hGc (walkCellIndex B a.1))).trans hV
  refine (lintegral_mono_ae (ae_rootedHeadProduct_terminal_le (B := B) L M K h p rank hr hb rate hp
    f ref hf J i a)).trans ?_
  change (∫⁻ z, (F ∘ observePositiveSigns rank) z + D z ∂μ) ≤ _
  rw [lintegral_add_left (hF.comp ho.measurable)]
  simp only [Function.comp_apply]
  erw [ho.lintegral_comp hF]
  exact add_le_add hFi ((rootedTerminalDeparture_secondMoment_le (B := B)
    L M K h p rank rate a i).trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hFourth (by norm_num))))

/-- Compact normalized expectations of the measurable physical
terminal head term vanish under the uniform actual source budgets. -/
theorem tendsto_rootedTerminalHeadSum_zero (L M K h p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b)
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hrate : ∀ l, (rates l : ℝ) = (ε l)^2)
    (hlim : Tendsto ε atTop (𝓝 0)) (k : Space d) (ref : Port d)
    (J : ℕ → State d → RootedSignedSample b d → ℝ) (hJ : ∀ l a, Measurable (J l a))
    (hcov : ∀ l q a, ∀ᵐ z ∂positiveObservedLaw b d p (rates l) rank,
      J l a (shiftPositiveObserved (B := B) q z) = J l (shiftState (cellOffset B q) a) z)
    (i : Fin d) (A : ℝ≥0∞) (hA : A ≠ ∞)
    (hFourth : ∀ l a, (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B)
      L M K h rank (.inr a) i 4 z) ∂rootedSignedLaw b d p (rates l)) ≤ A)
    (V : ℕ → ℝ≥0∞) (hV : Tendsto V atTop (𝓝 0))
    (hV₀ : ∀ l, (∫⁻ z, ∑' r : Site d, positiveObservedSourceTransport (B := B) L M K h
      (fun a z => ENNReal.ofReal ((J l a z)^2)) 0 r z
      ∂positiveObservedLaw b d p (rates l) rank) ≤ V l)
    (W : ℕ → Finset (State d)) (Q N : ℝ) (hQ : 0 ≤ Q) (_hN : 0 ≤ N)
    (hW : ∀ l, (ε l)^d * (W l).card ≤ N)
    (ψ : ℕ → State d → ℂ) (hψ : ∀ l a, ‖ψ l a‖ ≤ Q)
    (Z : ℕ → RootedSignedSample b d → ℂ) (hZb : ∀ l z, ‖Z l z‖ ≤ 1) :
    Tendsto (fun l => ((ε l)^d : ℝ) • ∫ z, Z l z * ∑ a ∈ W l,
      ψ l a * rootedHeadProduct (B := B) L M K h rank (midpointFourierPayoff k (ε l)) (J l) i (.inr a) z
        ∂rootedSignedLaw b d p (rates l)) atTop (𝓝 0) := by
  let μ l := rootedSignedLaw b d p (rates l)
  let F (l : ℕ) (a : State d) := rootedHeadProduct (B := B) L M K h rank
    (midpointFourierPayoff k (ε l)) (J l) i (.inr a)
  let E l := V l + (ENNReal.ofReal (rates l : ℝ))^(1/2 : ℝ) * A^(1/2 : ℝ)
  have hp l : 0 < (rates l : ℝ) := by rw [hrate]; exact pow_pos (hε l) _
  have hrate' : Tendsto (fun l => (rates l : ℝ)) atTop (𝓝 0) := by simpa only [hrate,zero_pow (by decide : (2:ℕ) ≠ 0)] using hlim.pow 2
  have he₁ : Tendsto (fun l => (ENNReal.ofReal (rates l : ℝ))^(1/2 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)]
      using (ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).continuousAt.tendsto.comp
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrate')
  have hf : A^(1/2 : ℝ) ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hA).ne
  have he₂ : Tendsto (fun l => (ENNReal.ofReal (rates l : ℝ))^(1/2 : ℝ) * A^(1/2 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using ((ENNReal.continuous_mul_const hf).tendsto 0).comp he₁
  have he : Tendsto E atTop (𝓝 0) := by simpa only [E,add_zero] using hV.add he₂
  have he' : Tendsto (fun l => N*Q*(E l).toReal) atTop (𝓝 0) := by
    have hz := ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp he).const_mul (N*Q)
    simpa only [Function.comp_def,ENNReal.toReal_zero,mul_zero] using hz
  apply squeeze_zero_norm' _ he'
  filter_upwards [he.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ∞ by simp))] with l hl
  have hF (a : State d) : Measurable (F l a) := measurable_rootedHeadProduct (B := B) L M K h rank
    (midpointFourierPayoff k (ε l)) ref (J l) (hJ l) i (.inr a)
  have hB (a : State d) : (∫ z, ‖F l a z‖ ∂μ l) ≤ (E l).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
      (hF a).norm.aestronglyMeasurable]
    exact ENNReal.toReal_mono hl.ne (rootedHeadProduct_terminal_lintegral_le (B := B)
      L M K h p rank hr hb (rates l) (hp l) (midpointFourierPayoff k (ε l)) ref
      (fun a => (norm_midpointFourierPayoff k (ε l) a).le) (J l) (hJ l) (hcov l)
      i a A (V l) (hFourth l a) (hV₀ l))
  have hpoint (z : RootedSignedSample b d) : ‖Z l z * ∑ a ∈ W l, ψ l a * F l a z‖ ≤
      ∑ a ∈ W l, Q * ‖F l a z‖ := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hZb l z)).trans ((norm_sum_le _ _).trans ?_)
    exact Finset.sum_le_sum fun a _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hψ l a) (norm_nonneg _)
  have hFint (a : State d) : Integrable (F l a) (μ l) := ⟨(hF a).aestronglyMeasurable, by
    apply (hasFiniteIntegral_iff_norm _).mpr
    exact (rootedHeadProduct_terminal_lintegral_le (B := B) L M K h p rank hr hb (rates l) (hp l)
      (midpointFourierPayoff k (ε l)) ref (fun a => (norm_midpointFourierPayoff k (ε l) a).le)
      (J l) (hJ l) (hcov l) i a A (V l) (hFourth l a) (hV₀ l)).trans_lt hl⟩
  have hInt : Integrable (fun z => ∑ a ∈ W l, Q * ‖F l a z‖) (μ l) :=
    integrable_finsetSum _ fun a _ => (hFint a).norm.const_mul Q
  have hI := norm_integral_le_of_norm_le hInt (Eventually.of_forall hpoint)
  change ‖((ε l)^d : ℝ) • ∫ z, Z l z * ∑ a ∈ W l, ψ l a * F l a z ∂μ l‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hε l).le _)]
  refine (mul_le_mul_of_nonneg_left hI (pow_nonneg (hε l).le _)).trans ?_
  rw [integral_finsetSum _ (fun a _ => (hFint a).norm.const_mul Q)]
  simp_rw [integral_const_mul]
  calc
    _ ≤ (ε l)^d * ∑ _a ∈ W l, (Q*(E l).toReal) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hB a) hQ)
        (pow_nonneg (hε l).le _)
    _ = (ε l)^d * (W l).card * Q * (E l).toReal := by rw [Finset.sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hW l) hQ) ENNReal.toReal_nonneg

end LorentzMirror.Homogenization
