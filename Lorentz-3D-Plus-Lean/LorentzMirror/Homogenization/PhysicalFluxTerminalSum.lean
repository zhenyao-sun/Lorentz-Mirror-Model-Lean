import LorentzMirror.Homogenization.PhysicalFluxTerminalCoefficient

open MeasureTheory Filter Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b d B : ℕ} [NeZero b] [NeZero B]

local instance fluxTerminalSumDartSpace : MeasurableSpace (PhysicalDart d) := ⊤
local instance fluxTerminalSumDartSingleton : MeasurableSingletonClass (PhysicalDart d) := ⟨fun _ => trivial⟩
local instance fluxTerminalSumReturnSpace : MeasurableSpace (Option (ℕ × PhysicalDart d)) := ⊤

theorem measurable_activeTerminalAffineCoefficient (L M K h : ℝ) (rank : State d → ℕ)
    (J : State d → RootedSignedSample b d → ℝ) (hJ : ∀ t, Measurable (J t))
    (i : Fin d) (a : State d) :
    Measurable (activeTerminalAffineCoefficient (B := B) L M K h rank J i a) := by
  let E (z : RootedSignedSample b d) := rootedInfiniteArrowEnd (B := B) L M K h z (.inr a)
  let C (t : PhysicalDart d) (z : RootedSignedSample b d) :=
    rootedDartPosition t i - rootedDartPosition (.inr a) i +
      t.elim (fun s => -J s (observePositiveSigns rank z)) (fun _ => 0)
  have hmE : Measurable E := (measurable_of_countable (fun (r : Option (ℕ × PhysicalDart d)) =>
    (r.map Prod.snd).getD (.inr a))).comp
    ((measurable_rootedInfiniteNamedReturn (B := B) L M K h (.inr a)).comp measurable_fst)
  have hmC (t : PhysicalDart d) : Measurable (C t) := by
    cases t with
    | inl s => exact measurable_const.add ((hJ s).neg.comp (measurable_observePositiveSigns rank))
    | inr t =>
      change Measurable (fun _ : RootedSignedSample b d =>
        rootedDartPosition (.inr t) i - rootedDartPosition (.inr a) i + 0)
      exact measurable_const
  have hm : Measurable (fun z => C (E z) z) := (measurable_from_prod_countable_right (f := Function.uncurry C) hmC).comp
    (hmE.prodMk measurable_id)
  exact hm.ite (measurableSet_rootedFluxArrowName (B := B) L M K h rank (.inr a)) measurable_const

/-- A uniform original-law square budget for the actual terminal
departure affine coefficient controls the full compact leading sum. -/
theorem tendsto_terminalAffineSum_zero
    (L M K h p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2)
    (J : ℕ → State d → RootedSignedSample b d → ℝ) (hJ : ∀ n t, Measurable (J n t))
    (Z : ℕ → RootedSignedSample b d → ℂ) (hZ : ∀ n, Measurable (Z n))
    (hZb : ∀ n z, ‖Z n z‖ ≤ 1) (k : Space d) (i : Fin d)
    (U : ℕ → ℝ≥0∞) (hU : Tendsto U atTop (𝓝 0))
    (hSq : ∀ n a, (∫⁻ z, ENNReal.ofReal ((activeTerminalAffineCoefficient (B := B)
        L M K h rank (J n) i a z)^2) ∂rootedSignedLaw b d p (rates n)) ≤ U n)
    (S : ℕ → Finset (State d)) (Q V : ℝ) (hQ : 0 ≤ Q) (_hV : 0 ≤ V)
    (hS : ∀ n, (ε n)^d * (S n).card ≤ V)
    (ψ : ℕ → State d → ℂ) (hψ : ∀ n a, ‖ψ n a‖ ≤ Q) :
    Tendsto (fun n => ((ε n)^d : ℝ) • ∑ a ∈ S n, ψ n a *
      (∫ z, Z n z * (activeTerminalAffineCoefficient (B := B) L M K h rank (J n) i a z : ℂ) *
        (rootedGroundedWalkGradient (B := B) L M K h rank (midpointFourierPayoff k (ε n))
          (.inr a) z / (ε n : ℂ)) ∂rootedSignedLaw b d p (rates n)))
      atTop (𝓝 0) := by
  let C := Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  let F (n : ℕ) (a : State d) (z : RootedSignedSample b d) :=
    (activeTerminalAffineCoefficient (B := B) L M K h rank (J n) i a z : ℂ)
  let I₀ (n : ℕ) (a : State d) :=
    ∫ z, Z n z * F n a z *
      (rootedGroundedWalkGradient (B := B) L M K h rank (midpointFourierPayoff k (ε n))
        (.inr a) z / (ε n : ℂ)) ∂rootedSignedLaw b d p (rates n)
  have hUfin : ∀ᶠ n in atTop, U n < ∞ := hU.eventually (gt_mem_nhds (by simp))
  have hI (n : ℕ) (hn : U n < ∞) (a : State d) :
      ‖I₀ n a‖ ≤ C * Real.sqrt (U n).toReal := by
    let μ := rootedSignedLaw b d p (rates n)
    have hmF : Measurable (F n a) := Complex.continuous_ofReal.measurable.comp
      (measurable_activeTerminalAffineCoefficient L M K h rank (J n) (hJ n) i a)
    have hsq : (∫⁻ z, ENNReal.ofReal (‖F n a z‖^2) ∂μ) ≤ U n := by
      simpa only [F,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hSq n a
    have hiF : MemLp (F n a) 2 μ := by
      apply (memLp_two_iff_integrable_sq_norm hmF.aestronglyMeasurable).mpr
      exact ⟨(hmF.norm.pow_const 2).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg ‖F n a z‖)).mpr
          (hsq.trans_lt hn)⟩
    have hi : (∫ z, ‖F n a z‖^2 ∂μ) ≤ (U n).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => sq_nonneg ‖F n a z‖)
        (hmF.norm.pow_const 2).aestronglyMeasurable]
      exact ENNReal.toReal_mono hn.ne hsq
    exact (rootedGroundedFourierScaledSlot_pairing_le (B := B) L M K h rank hr hb p (rates n)
      (ε n) (hε n) (hrate n) k (.inr a) (Z n) (F n a) (hZ n) (hZb n) hiF).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hi) hC)
  have hlim : Tendsto (fun n => V * Q * C * Real.sqrt (U n).toReal) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp
      ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hU)
    simpa only [Function.comp_def,ENNReal.toReal_zero,Real.sqrt_zero,mul_zero] using h.const_mul (V*Q*C)
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hUfin] with n hn
  change ‖((ε n)^d : ℝ) • ∑ a ∈ S n, ψ n a * I₀ n a‖ ≤ _
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hε n).le _)]
  calc
    _ ≤ (ε n)^d * ∑ a ∈ S n, ‖ψ n a * I₀ n a‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (hε n).le _)
    _ ≤ (ε n)^d * ∑ _a ∈ S n, (Q * (C * Real.sqrt (U n).toReal)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (hε n).le _)
      exact Finset.sum_le_sum fun a _ => (norm_mul _ _).le.trans
        (mul_le_mul (hψ n a) (hI n hn a) (norm_nonneg _) hQ)
    _ = (ε n)^d * (S n).card * (Q * (C * Real.sqrt (U n).toReal)) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (hS n) (by positivity)).trans_eq (by ring)

/-- The physical source transport budget gives a common vanishing square
bound over all terminal labels in the growing compact window. -/
theorem exists_uniform_terminalAffineCoefficient_sq_tendsto_zero
    (L M K h p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0)) (ref : Port d) (i : Fin d)
    (J : ℕ → State d → RootedSignedSample b d → ℝ) (hJ : ∀ n t, Measurable (J n t))
    (hcov : ∀ n q a, ∀ᵐ z ∂positiveObservedLaw b d p (rates n) rank,
      J n a (shiftPositiveObserved (B := B) q z) = J n (shiftState (cellOffset B q) a) z)
    (A : ℝ≥0∞) (hA : A ≠ ∞)
    (hFourth : ∀ n a, (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B)
        L M K h rank (.inr a) i 4 z) ∂rootedSignedLaw b d p (rates n)) ≤ A)
    (V : ℕ → ℝ≥0∞) (hV : Tendsto V atTop (𝓝 0))
    (hV₀ : ∀ n, (∫⁻ z, ∑' r : Site d, positiveObservedSourceTransport (B := B) L M K h
      (fun a z => ENNReal.ofReal ((J n a z)^2)) 0 r z
      ∂positiveObservedLaw b d p (rates n) rank) ≤ V n) :
    ∃ U : ℕ → ℝ≥0∞, Tendsto U atTop (𝓝 0) ∧ ∀ n a,
      (∫⁻ z, ENNReal.ofReal ((activeTerminalAffineCoefficient (B := B) L M K h rank (J n) i a z)^2)
        ∂rootedSignedLaw b d p (rates n)) ≤ U n := by
  let H (n : ℕ) := ENNReal.ofReal (rates n : ℝ) ^ (1/2 : ℝ)
  let W (n : ℕ) (t : State d) (z : RootedSignedSample b d) := ENNReal.ofReal ((J n t z)^2)
  have hW (n : ℕ) (t : State d) : Measurable (W n t) := ((hJ n t).pow_const 2).ennreal_ofReal
  have hWcov (n : ℕ) (q : Site d) (a : State d) :
      ∀ᵐ z ∂positiveObservedLaw b d p (rates n) rank,
        W n a (shiftPositiveObserved (B := B) q z) = W n (shiftState (cellOffset B q) a) z :=
    (hcov n q a).mono fun _ hz => congrArg (fun x : ℝ => ENNReal.ofReal (x^2)) hz
  have hH : Tendsto H atTop (𝓝 0) := by
    have hx := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
    simpa only [H,Function.comp_def,ENNReal.ofReal_zero,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)]
      using (ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).continuousAt.tendsto.comp hx
  have hf : A^(1/2 : ℝ) ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hA).ne
  have hX : Tendsto (fun n => 2 * H n * A^(1/2 : ℝ)) atTop (𝓝 0) := by
    have hx : Tendsto (fun n => 2 * H n) atTop (𝓝 0) := by
      simpa only [Function.comp_def,mul_zero] using
        ((ENNReal.continuous_const_mul (by norm_num : (2:ℝ≥0∞) ≠ ∞)).tendsto 0).comp hH
    simpa only [Function.comp_def,zero_mul] using ((ENNReal.continuous_mul_const hf).tendsto 0).comp hx
  have hY : Tendsto (fun n => 2 * V n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((ENNReal.continuous_const_mul (by norm_num : (2:ℝ≥0∞) ≠ ∞)).tendsto 0).comp hV
  refine ⟨fun n => 2*H n*A^(1/2 : ℝ)+2*V n, by simpa only [zero_add] using hX.add hY, ?_⟩
  intro n a
  apply uniform_terminalAffineCoefficient_sq_le (B := B) L M K h p rank hr hb (rates n) (hpos n)
    (J n) (hJ n) i a A (V n) (hFourth n a)
  exact ((positiveObservedTerminalCurrentSq_lintegral_le (B := B) L M K h p (rates n) rank (J n) a).trans_eq
    (positiveObservedSourceTransport_lintegral_eq_root (B := B) L M K h p (rates n) (hpos n)
      rank hr hb ref (W n) (hW n) (hWcov n) (walkCellIndex B a.1))).trans (hV₀ n)

end LorentzMirror.Homogenization
