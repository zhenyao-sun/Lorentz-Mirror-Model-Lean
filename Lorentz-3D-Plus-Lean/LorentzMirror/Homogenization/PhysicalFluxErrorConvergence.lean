import LorentzMirror.Homogenization.PhysicalFluxTestedError

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

theorem measurable_testedFluxRemainderEnvelope (L M K h : ℝ) (rank : State d → ℕ)
    (W : Finset (Site d)) (M₁ M₃ ε : ℝ) :
    Measurable (testedFluxRemainderEnvelope (B := B) (b := b) L M K h rank W M₁ M₃ ε) := by
  let D := fluxDartWindow W
  have hc (i : Fin d) : Measurable (testedFluxCoordinateBudget (B := B) (b := b) L M K h rank D i 4) :=
    (Finset.measurable_sum D fun a _ =>
      (measurable_rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 4).ennreal_ofReal).add
      (Finset.measurable_sum D fun a _ =>
        (measurable_rootedArrivalFluxSlotMoment (B := B) L M K h rank a i 4).ennreal_ofReal)
  have hg (i : Fin d) : Measurable (testedFluxGroundingBudget (B := B) (b := b) L M K h rank D i) :=
    (Finset.measurable_sum D fun a _ =>
      (measurable_rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 1).ennreal_ofReal.indicator
        (measurableSet_fluxGroundingDeparture L M K h rank a)).add
      (Finset.measurable_sum D fun a _ =>
        (measurable_rootedArrivalFluxSlotMoment (B := B) L M K h rank a i 1).ennreal_ofReal.indicator
          (measurableSet_fluxGroundingArrival a))
  unfold testedFluxRemainderEnvelope
  exact (measurable_const.mul (measurable_const.add
    (measurable_const.mul (Finset.measurable_sum _ fun i _ => hc i)))).add
    (measurable_const.mul (Finset.measurable_sum _ fun i _ => hg i))

theorem measurable_physicalFluxHessianEnvelope (L M K h : ℝ) (rank : State d → ℕ)
    (J : State d → RootedSignedSample b d → ℝ) (hJ : ∀ t, Measurable (J t))
    (W : Finset (Site d)) :
    Measurable (physicalFluxHessianEnvelope (B := B) L M K h rank J W) := by
  let obs := observePositiveSigns (b := b) rank
  have hobs : Measurable obs := measurable_observePositiveSigns rank
  have hs (t : State d) : Measurable (fun z => ENNReal.ofReal ((J t (obs z))^2)) :=
    (((hJ t).comp hobs).pow_const 2).ennreal_ofReal
  have hR (a : PhysicalDart d) : Measurable (RootedFluxPairing.departureCurrentSq
    (B := B) (L := L) (M := M) (K := K) (h := h) (rank := rank) J a) := by
    cases a with
    | inl t => exact hs t
    | inr t => exact (measurable_positiveObservedTerminalCurrentSq L M K h J hJ t).comp hobs
  unfold physicalFluxHessianEnvelope
  apply Measurable.add
  · apply Finset.measurable_sum _
    intro a _
    exact (measurable_const.mul (hR a)).add (Finset.measurable_sum _ fun i _ =>
      (measurable_rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 4).ennreal_ofReal)
  · apply Finset.measurable_sum _
    intro a _
    cases a with
    | inl t =>
      exact (measurable_const.mul (hs t)).add (Finset.measurable_sum _ fun i _ =>
        (measurable_rootedArrivalFluxSlotMoment (B := B) L M K h rank (.inl t) i 4).ennreal_ofReal)
    | inr t => exact measurable_const

/-- The integrated original-law test error goes to zero at the
actual source rates. This uses the same compact window for the
Taylor, grounding, and Hessian envelopes. -/
theorem tendsto_rootedFluxTestError_zero (L M K h p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (hd : 2 ≤ d)
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l)
    (hrate : ∀ l, (rates l : ℝ) = (ε l)^2) (hlim : Tendsto ε atTop (𝓝 0))
    (W : ℕ → Finset (Site d)) (V A C : ℝ≥0∞) (hV : V ≠ ∞) (hA : A ≠ ∞) (hC : C ≠ ∞)
    (hW : ∀ l, ((fluxDartWindow (W l)).card : ℝ≥0∞) * (ENNReal.ofReal (ε l))^d ≤ V)
    (M₁ M₃ Q : ℝ)
    (J : ℕ → Fin d → State d → RootedSignedSample b d → ℝ) (hJ : ∀ l i a, Measurable (J l i a))
    (hFourth : ∀ l (a : PhysicalDart d) (i : Fin d),
      (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 4 z)
        ∂rootedSignedLaw b d p (rates l)) ≤ A ∧
      (∫⁻ z, ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := B) L M K h rank a i 4 z)
        ∂rootedSignedLaw b d p (rates l)) ≤ A)
    (hcore : ∀ l i t, (∫⁻ z, ENNReal.ofReal ((J l i t z)^2)
      ∂positiveObservedLaw b d p (rates l) rank) ≤ C)
    (hterm : ∀ l i t, (∫⁻ z, positiveObservedTerminalCurrentSq (B := B) L M K h (J l i) t z
      ∂positiveObservedLaw b d p (rates l) rank) ≤ C) :
    let μ l := rootedSignedLaw b d p (rates l)
    let E l z := testedFluxRemainderEnvelope (B := B) L M K h rank (W l) M₁ M₃ (ε l) z +
      ∑ i, ((ENNReal.ofReal (ε l))^d * ENNReal.ofReal (Q*(ε l)) *
        physicalFluxHessianEnvelope (B := B) L M K h rank (J l i) (W l) z)
    Tendsto (fun l => ∫⁻ z, E l z ∂μ l) atTop (𝓝 0) := by
  intro μ E
  let D : ℝ≥0∞ := d
  let R := V * (2 + D * (D * (2*A)))
  let S := 2 * V * (A^(1/4 : ℝ) * (1 + Fintype.card (WalkCellPort d B) : ℝ≥0∞)^(3/4 : ℝ))
  let U := (2*V)*(D*C+D*A)
  have hD : D ≠ ∞ := by simp [D]
  have hR : R ≠ ∞ := ENNReal.mul_ne_top hV (ENNReal.add_ne_top.mpr
    ⟨by norm_num,ENNReal.mul_ne_top hD (ENNReal.mul_ne_top hD (ENNReal.mul_ne_top (by norm_num) hA))⟩)
  have hS : S ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hV)
    (ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hA).ne
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (ENNReal.add_ne_top.mpr ⟨by simp,ENNReal.natCast_ne_top _⟩)).ne)
  have hU : U ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hV)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hD hC,ENNReal.mul_ne_top hD hA⟩)
  let X l := ENNReal.ofReal (M₃/6) * (ENNReal.ofReal (ε l) * R) +
    ENNReal.ofReal (2*M₁) * D * ((ENNReal.ofReal (ε l))^(1/2 : ℝ) * S)
  let Y l := D * (ENNReal.ofReal (Q * ε l) * U)
  have hε' : Tendsto (fun l => ENNReal.ofReal (ε l)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  have hp : Tendsto (fun l => (ENNReal.ofReal (ε l))^(1/2 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] using
      (ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).continuousAt.tendsto.comp hε'
  have hE₁ : Tendsto (fun l => ENNReal.ofReal (ε l) * R) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using (((ENNReal.continuous_mul_const hR).tendsto 0).comp hε')
  have hE₂ : Tendsto (fun l => (ENNReal.ofReal (ε l))^(1/2 : ℝ) * S) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using (((ENNReal.continuous_mul_const hS).tendsto 0).comp hp)
  have hx₁ := ((ENNReal.continuous_const_mul (ENNReal.ofReal_ne_top (r := M₃/6))).tendsto 0).comp hE₁
  have hx₂ := ((ENNReal.continuous_const_mul (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 2*M₁)) hD)).tendsto 0).comp hE₂
  have hx : Tendsto X atTop (𝓝 0) := by
    simpa only [X,Function.comp_def,zero_mul,mul_zero,zero_add] using hx₁.add hx₂
  have hq : Tendsto (fun l => ENNReal.ofReal (Q * ε l)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlim.const_mul Q)
  have hE₃ : Tendsto (fun l => ENNReal.ofReal (Q * ε l) * U) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using (((ENNReal.continuous_mul_const hU).tendsto 0).comp hq)
  have hy : Tendsto Y atTop (𝓝 0) := by
    simpa only [Y,Function.comp_def,zero_mul,mul_zero] using
      ((ENNReal.continuous_const_mul hD).tendsto 0).comp hE₃
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_add] using hx.add hy) (Eventually.of_forall fun _ => zero_le) ?_
  refine Eventually.of_forall fun l => ?_
  let z₁ := testedFluxRemainderEnvelope (B := B) (b := b) L M K h rank (W l) M₁ M₃ (ε l)
  let z₂ i (z : RootedSignedSample b d) := ((ENNReal.ofReal (ε l))^d * ENNReal.ofReal (Q*(ε l))) *
    physicalFluxHessianEnvelope (B := B) L M K h rank (J l i) (W l) z
  have hm : Measurable z₁ := measurable_testedFluxRemainderEnvelope L M K h rank (W l) M₁ M₃ (ε l)
  have hm₂ i : Measurable (z₂ i) := measurable_const.mul
    (measurable_physicalFluxHessianEnvelope L M K h rank (J l i) (hJ l i) (W l))
  change (∫⁻ z, z₁ z + ∑ i, z₂ i z ∂μ l) ≤ X l + Y l
  rw [lintegral_add_left hm,lintegral_finsetSum _ (fun i _ => hm₂ i)]
  apply add_le_add
  · unfold X R S D
    simpa only [mul_assoc] using testedFluxRemainderEnvelope_lintegral_le (B := B) L M K h p rank hr hb (rates l)
      (hε l) (hrate l) hd (W l) V (hW l) M₁ M₃ A (hFourth l)
  · calc
      _ ≤ ∑ _i : Fin d, (ENNReal.ofReal (Q*ε l) * U) := Finset.sum_le_sum fun i _ =>
        (physicalFluxHessianEnvelope_scaled_lintegral_le (B := B) L M K h p rank (rates l)
          (J l i) (hJ l i) (W l) A C V Q (ε l) (hW l) (hFourth l) (hcore l i) (hterm l i)).trans_eq
          (by unfold U D; ac_rfl)
      _ = _ := by
        unfold Y D
        simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]

end LorentzMirror.Homogenization
