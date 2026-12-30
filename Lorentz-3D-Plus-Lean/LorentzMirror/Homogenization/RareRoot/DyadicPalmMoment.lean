import LorentzMirror.Homogenization.RareRoot.RootedChargeObservables
import LorentzMirror.Homogenization.RareRoot.SelectedRouteWindowReplay
import Mathlib.MeasureTheory.Integral.MeanInequalities

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory
open scoped Classical ENNReal unitInterval

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The measurable uniform majorant of the interrupted loads. The
factor four is the exact physical post-cut label-overlap bound. -/
noncomputable def originalWindowLoadSq (L M K h : ℝ) (corner : Site d) (W : ℕ)
    (S : Finset (Site d × Fin d)) (z : RootedSignedSample b d) : ℝ≥0∞ :=
  ENNReal.ofReal (4 * ∑ v ∈ originalPortWindow corner W,
    (routeUseCount S (selectedOriginalPortUse (B := B) L M K h (v.1,v.2,true)) (z.1.1,z.1.2.1))^2)

theorem measurable_originalWindowLoadSq (L M K h : ℝ) (corner : Site d) (W : ℕ)
    (S : Finset (Site d × Fin d)) :
    Measurable (originalWindowLoadSq (B := B) (b := b) L M K h corner W S) := by
  have hproj : Measurable (fun z : RootedSignedSample b d => (z.1.1,z.1.2.1)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp (measurable_snd.comp measurable_fst))
  exact ENNReal.measurable_ofReal.comp
    (measurable_const.mul (Finset.measurable_sum _ fun v _ =>
      (measurable_selectedOriginalPortUse_sq (NeZero.pos b) L M K h S
        (v.1,v.2,true)).comp hproj))

theorem escapingSignedPalm_originalWindowLoadSq_le
    (hb : 1 < b) (L K M : ℕ) (h p : ℝ)
    (root : State d) (hθ : environmentLaw d p {ω | Nonreturning ω root} ≠ 0)
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (w : ∀ (anchor : Site d) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (rate : I) (_ : 0 < (rate : ℝ)) (rank : State d → ℕ)
      (corner : Site d) (W : ℕ) (S : Finset (Site d × Fin d)),
      (∫⁻ z, originalWindowLoadSq (B := B) (b := b) L M K h corner W S z
        ∂escapingSignedPalm p rate root rank) ≤ ENNReal.ofReal (c * (W : ℝ)^d) := by
  let μ := originalRoutePalm (b := b) p root
  let _ : IsProbabilityMeasure μ := originalRoutePalm_probability p root hθ
  obtain ⟨c,hc,hwin⟩ := selectedOriginalPortUse_secondMoment_window hb L K M h p root hθ r hr w
  refine ⟨4*c,by positivity,fun rate hrate rank corner W S => ?_⟩
  let F (z : AnchorGeometrySample b d) := ∑ v ∈ originalPortWindow corner W,
    (routeUseCount S (selectedOriginalPortUse (B := B) L M K h (v.1,v.2,true)) z)^2
  have hF : Measurable F := Finset.measurable_sum _ fun v _ =>
    measurable_selectedOriginalPortUse_sq (Nat.zero_lt_of_lt hb) L M K h S (v.1,v.2,true)
  have hi : Integrable F μ := integrable_finsetSum _ fun v _ =>
    integrable_selectedOriginalPortUse_sq μ (Nat.zero_lt_of_lt hb) L M K h S (v.1,v.2,true)
  let f := fun z => ENNReal.ofReal (4 * F z)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (measurable_const.mul hF)
  calc
    _ = ∫⁻ z, f z ∂μ :=
      (rootedEscapingDoubleSource_originalRoutePalm_preserving p rate hrate root rank hθ).lintegral_comp hf
    _ = ENNReal.ofReal (∫ z, 4 * F z ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi.const_mul 4)
        (ae_of_all _ (fun z => mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))).symm
    _ ≤ _ := by
      rw [integral_const_mul,mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hwin corner W S) (by norm_num))

/-- Actual signed-Palm Hölder charge, with the uniform stationary
energy and the measurable original-window squared load. -/
theorem escapingSignedPalm_energy_load_sqrt_le (L M K h : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (k : Fin d → ℝ) (ε : ℝ) (r : PositiveRootSlot d)
    (hrCell : r.1 ∈ CutVolume.cellSites 0 B) (scale H : ℕ) (hscale : 0 < scale)
    (G : Set (RootedSignedSample b d)) (hGm : MeasurableSet G)
    (hG : ∀ z ∈ G, (groundedCoarseCutSlots B scale (sampleCut z.1)).card ≤ H)
    (corner : Site d) (W : ℕ) (S : Finset (Site d × Fin d)) (D : ℝ≥0∞)
    (hD : (∫⁻ z, originalWindowLoadSq (B := B) (b := b) L M K h corner W S z
      ∂escapingSignedPalm p rate r.state rank) ≤ D) :
    let E := rootedInfiniteCoarseEnergy (B := B) L M K h rank (groundedFourierPayoff k ε) scale
    (∫⁻ z, (G.indicator E z) ^ (1/2 : ℝ) *
      (originalWindowLoadSq (B := B) L M K h corner W S z) ^ (1/2 : ℝ)
      ∂escapingSignedPalm p rate r.state rank) ≤
      (ENNReal.ofReal ((24*d*H : ℝ) * (B : ℝ)^d) /
        (environmentLaw d p {ω | Nonreturning ω r.state})) ^ (1/2 : ℝ) * D ^ (1/2 : ℝ) := by
  intro E
  let μ := escapingSignedPalm (b := b) p rate r.state rank
  let Egood := G.indicator E
  let N := originalWindowLoadSq (B := B) (b := b) L M K h corner W S
  have hE : Measurable Egood := (measurable_rootedInfiniteCoarseEnergy (B := B) L M K h rank
    (groundedFourierPayoff k ε) (fun a => (groundedFourierPayoff_norm k ε a).le) scale).indicator hGm
  have hN : Measurable N := measurable_originalWindowLoadSq L M K h corner W S
  have hholder : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hpow (x : ℝ≥0∞) : (x ^ (1/2 : ℝ)) ^ (2 : ℝ) = x := by
    rw [← ENNReal.rpow_mul]
    norm_num
  have hEbound := escapingSignedPalm_coarseEnergy_le L M K h rank hr hb p rate hpos
    k ε r hrCell scale H hscale G hG
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hholder
    (f := fun z => Egood z ^ (1/2 : ℝ)) (g := fun z => N z ^ (1/2 : ℝ)) ?_ ?_).trans ?_
  · exact ((ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).measurable.comp hE).aemeasurable
  · exact ((ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).measurable.comp hN).aemeasurable
  · simp only [hpow]
    exact mul_le_mul' (ENNReal.rpow_le_rpow hEbound (by norm_num))
      (ENNReal.rpow_le_rpow hD (by norm_num))

end LorentzMirror.Homogenization
