import LorentzMirror.Homogenization.PhysicalFluxHeadSelection
import LorentzMirror.Homogenization.PhysicalFluxHeadGrounding
import LorentzMirror.Homogenization.PhysicalFluxCurrentClipping

open MeasureTheory Filter Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The physical product coefficient with bounded current and
bounded relative head. Outside its valid core-to-core incidence
the cutoff coefficient is zero. -/
noncomputable def rootedShortHeadCoefficient (L M K h : ℝ) (rank : State d → ℕ)
    (a : State d) (i : Fin d) (J : RootedSignedSample b d → ℝ) (C R : ℝ)
    (z : RootedSignedSample b d) : ℝ :=
  if rootedFluxShortCoreHead (B := B) L M K h rank a R z then
    clipIncidenceCurrent C (J z) *
      clipIncidenceCurrent R (rootedCoreDepartureDisplacement (B := B) L M K h rank a i z)
  else 0

theorem measurable_rootedShortHeadCoefficient (L M K h : ℝ) (rank : State d → ℕ)
    (a : State d) (i : Fin d) (J : RootedSignedSample b d → ℝ) (hJ : Measurable J) (C R : ℝ) :
    Measurable (rootedShortHeadCoefficient (B := B) L M K h rank a i J C R) :=
  (((lipschitz_clipIncidenceCurrent C).continuous.measurable.comp hJ).mul
    ((lipschitz_clipIncidenceCurrent R).continuous.measurable.comp
      (measurable_rootedCoreDepartureDisplacement (B := B) L M K h rank a i))).ite
    (measurableSet_rootedFluxShortCoreHead (B := B) L M K h rank a R) measurable_const

/-- Removing the cutoff on a genuine physical core slot separates
the actual current approximation, the physical long-jump charge,
and the true terminal-head charge. Vacant slots contribute zero. -/
theorem ae_rootedShortHeadCoefficient_error_le (L M K h p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (rate : I) (hpos : 0 < (rate : ℝ))
    (a : State d) (i : Fin d) (J : RootedSignedSample b d → ℝ)
    (C R : ℝ) (hR : 0 ≤ R) (ref : Port d) :
    let μ := rootedSignedLaw b d p rate
    let D := rootedCoreDepartureDisplacement (B := B) (b := b) L M K h rank a i
    let v := rootedCoreDepartureVector (B := B) (b := b) L M K h rank a
    let W z := ENNReal.ofReal |J z| * ENNReal.ofReal |D z|
    ∀ᵐ z ∂μ, ENNReal.ofReal |J z*D z-rootedShortHeadCoefficient (B := B) L M K h rank a i J C R z| ≤
      ENNReal.ofReal |J z - clipIncidenceCurrent C (J z)| * ENNReal.ofReal |D z| +
      {w | R < ‖v w‖}.indicator W z +
      {w | fluxGroundingDeparture (B := B) L M K h rank (.inl a) w}.indicator W z := by
  intro μ D v W
  filter_upwards [ae_rootedFluxPairing (B := B) L M K h rank hr hb p rate hpos,
    ae_rootedFlux_terminalHead_departure (B := B) L M K h p rate hpos rank hb ref] with z hz hterminal
  by_cases hg : rootedFluxShortCoreHead (B := B) L M K h rank a R z
  · rw [rootedShortHeadCoefficient,if_pos hg]
    have hd : |D z| ≤ R := (PiLp.norm_apply_le (v z) i).trans hg.2.2
    obtain ⟨hl,hu⟩ := abs_le.mp hd
    have he : clipIncidenceCurrent R (D z) = D z := by rw [clipIncidenceCurrent,min_eq_right hu,max_eq_right hl]
    change ENNReal.ofReal |J z*D z - clipIncidenceCurrent C (J z)*clipIncidenceCurrent R (D z)| ≤ _
    rw [he,← sub_mul,abs_mul,ENNReal.ofReal_mul (abs_nonneg _)]
    exact le_trans (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_right zero_le)
  · rw [rootedShortHeadCoefficient,if_neg hg,sub_zero,abs_mul,ENNReal.ofReal_mul (abs_nonneg _)]
    change W z ≤ _
    by_cases hv : R < ‖v z‖
    · have hv' : z ∈ {w | R < ‖v w‖} := hv
      rw [Set.indicator_of_mem hv']
      exact le_trans (le_add_of_nonneg_left zero_le) (le_add_of_nonneg_right zero_le)
    · by_cases ha : rootedInfiniteArrowName (B := B) L M K h rank z (.inl a)
      · have hn : ¬ ∃ t : State d, rootedInfiniteArrowEnd (B := B) L M K h z (.inl a) = .inl t :=
          fun h => hg ⟨ha,h,le_of_not_gt hv⟩
        obtain ⟨P⟩ := hz
        let e : RootedFluxArrow (B := B) L M K h rank z :=
          ⟨⟨.inl a,((coreFluxArrow_iff (B := B) L M K h rank z a).mp ha).1⟩,ha⟩
        have ht : ∃ t : State d, P.inDart e = .inr t := by
          cases he : P.inDart e with
          | inl t => exact (hn ⟨t,(P.inDart_eq_chartEnd e).symm.trans he⟩).elim
          | inr t => exact ⟨t,rfl⟩
        obtain ⟨t,ht⟩ := ht
        have hc : z ∈ {w | fluxGroundingDeparture (B := B) L M K h rank (.inl a) w} := hterminal P e t ht
        rw [Set.indicator_of_mem hc]
        exact le_add_of_nonneg_left zero_le
      · have hd : D z = 0 := if_neg ha
        simp only [W,hd,abs_zero,ENNReal.ofReal_zero,mul_zero,zero_le]

/-- Original-law mean error for the physical head-product cutoff,
uniform in the departure cell. The three contributions have explicit
current-window, long-displacement and terminal-rate costs. -/
theorem rootedShortHeadCoefficient_lintegral_error_le (L M K h p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b) (rate : I) (hpos : 0 < (rate : ℝ))
    (a : State d) (i : Fin d) (J : RootedSignedSample b d → ℝ) (hJ : Measurable J)
    (C R : ℝ) (hR : 0 < R) (ref : Port d) (A K₂ δ : ℝ≥0∞)
    (hA : ∀ j, (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank
      (.inl a) j 4 z) ∂rootedSignedLaw b d p rate) ≤ A)
    (hK : eLpNorm J 2 (rootedSignedLaw b d p rate) ≤ K₂)
    (hδ : eLpNorm (fun z => J z - clipIncidenceCurrent C (J z)) 2 (rootedSignedLaw b d p rate) ≤ δ) :
    let μ := rootedSignedLaw b d p rate
    let D := rootedCoreDepartureDisplacement (B := B) (b := b) L M K h rank a i
    (∫⁻ z, ENNReal.ofReal |J z*D z-rootedShortHeadCoefficient (B := B) L M K h rank a i J C R z| ∂μ) ≤
      δ * (A^(1/2 : ℝ))^(1/2 : ℝ) +
      K₂ * (((ENNReal.ofReal (R^2))⁻¹) * ((d : ℝ≥0∞) * (d : ℝ≥0∞) * A))^(1/2 : ℝ) +
      K₂ * ((((1 + Fintype.card (WalkCellPort d B) : ℝ≥0∞) * ENNReal.ofReal (rate : ℝ)))^(1/2 : ℝ) *
          A^(1/2 : ℝ))^(1/2 : ℝ) := by
  intro μ D
  let v := rootedCoreDepartureVector (B := B) (b := b) L M K h rank a
  let W z := ENNReal.ofReal |J z| * ENNReal.ofReal |D z|
  let E₁ := {w : RootedSignedSample b d | R < ‖v w‖}
  let E₂ := {w : RootedSignedSample b d | fluxGroundingDeparture (B := B) L M K h rank (.inl a) w}
  let J' z := J z-clipIncidenceCurrent C (J z)
  let U z := ENNReal.ofReal |J' z| * ENNReal.ofReal |D z|
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw; infer_instance
  have hmD : Measurable D := measurable_rootedCoreDepartureDisplacement L M K h rank a i
  have hmJ' : Measurable J' := hJ.sub ((lipschitz_clipIncidenceCurrent C).continuous.measurable.comp hJ)
  have hmW : Measurable W := ((continuous_abs.measurable.comp hJ).ennreal_ofReal).mul
    ((continuous_abs.measurable.comp hmD).ennreal_ofReal)
  have hmU : Measurable U := ((continuous_abs.measurable.comp hmJ').ennreal_ofReal).mul
    ((continuous_abs.measurable.comp hmD).ennreal_ofReal)
  have hmE₁ : MeasurableSet E₁ := measurableSet_lt measurable_const
    (measurable_rootedCoreDepartureVector (B := B) L M K h rank a).norm
  have hmE₂ : MeasurableSet E₂ := measurableSet_fluxGroundingDeparture (B := B) L M K h rank (.inl a)
  have he (z : RootedSignedSample b d) : |D z|^4 =
      rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inl a) i 4 z := by
    unfold D rootedCoreDepartureDisplacement rootedInfiniteFluxSlotMoment
    split
    · rfl
    · norm_num
  have hroot (F : RootedSignedSample b d → ℝ) (hF : Measurable F) :
      (∫⁻ z, ENNReal.ofReal ((F z)^2) ∂μ)^(1/2 : ℝ) = eLpNorm F 2 μ := by
    rw [lintegral_sq_ofReal_eq_eLpNorm_sq μ F hF,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
      show ((2 : ℕ) : ℝ) * (1/2) = 1 by norm_num,ENNReal.rpow_one]
  have hU : (∫⁻ z, U z ∂μ) ≤ δ * (A^(1/2 : ℝ))^(1/2 : ℝ) := by
    have hh := lintegral_currentDisplacement_restrict_le μ Set.univ MeasurableSet.univ J' D hmJ' hmD
    simp_rw [Measure.restrict_univ,measure_univ,ENNReal.one_rpow,one_mul,hroot J' hmJ',he] at hh
    exact hh.trans (mul_le_mul' hδ (ENNReal.rpow_le_rpow (ENNReal.rpow_le_rpow (hA i) (by norm_num)) (by norm_num)))
  have hL := rootedCoreHeadProduct_long_le (B := B) L M K h p rank rate a i J hJ R hR A hA
  have hS := rootedCoreHeadProduct_grounding_le (B := B) L M K h p rank hr hb rate hpos a i J hJ A (hA i)
  dsimp only at hL hS
  rw [hroot J hJ] at hL hS
  calc
    _ ≤ ∫⁻ z, (U z + E₁.indicator W z) + E₂.indicator W z ∂μ :=
      lintegral_mono_ae (ae_rootedShortHeadCoefficient_error_le (B := B) L M K h p rank hr hb rate
        hpos a i J C R hR.le ref)
    _ = (∫⁻ z, U z ∂μ) + (∫⁻ z in E₁, W z ∂μ) + ∫⁻ z in E₂, W z ∂μ := by
      have hm : Measurable (fun z => U z + E₁.indicator W z) := hmU.add (hmW.indicator hmE₁)
      rw [lintegral_add_left hm,lintegral_add_left hmU,
        lintegral_indicator hmE₁,lintegral_indicator hmE₂]
    _ ≤ _ := add_le_add (add_le_add hU (hL.trans (mul_le_mul' hK le_rfl))) (hS.trans (mul_le_mul' hK le_rfl))


end LorentzMirror.Homogenization
