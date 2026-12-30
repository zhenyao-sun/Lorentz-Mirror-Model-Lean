import LorentzMirror.Homogenization.RareRoot.RootedRoutePalmLimit

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal unitInterval Topology

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The actual neighboring original-anchor variation satisfies the
product of the rooted energy and physical load moment bounds on a
good event. The proof uses measurable finite rooted charges on the
same sample, so there is no measurability or limiting assumption on
the interrupted-route certificates. -/
theorem escapingSignedPalm_routeVariation_lintegral_le (L M K h : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (k : Fin d → ℝ) (ε : ℝ) (ref : Port d) (r : PositiveRootSlot d)
    (hθ : environmentLaw d p {ω | Nonreturning ω r.state} ≠ 0)
    (hrCell : r.1 ∈ CutVolume.cellSites 0 B) (scale H : ℕ) (hscale : 0 < scale)
    (G : Set (RootedSignedSample b d))
    (hfit : ∀ z ∈ G, rootedDyadicRouteGood (B := B) L M K h scale z)
    (hcap : ∀ z ∈ G, (groundedCoarseCutSlots B scale (sampleCut z.1)).card ≤ H)
    (D : ℝ≥0∞) (hD : D ≠ ⊤)
    (hload :
      let R := groundedComparisonRadius B scale
      let corner : Site d := fun _ => -(R : ℤ)
      (∫⁻ z, originalWindowLoadSq (B := B) (b := b) L M K h corner (2*R+1)
        (exclusionCubeEdges 0 (2*scale)) z ∂escapingSignedPalm p rate r.state rank) ≤ D) :
    let f := groundedFourierPayoff k ε
    let μ := escapingSignedPalm (b := b) p rate r.state rank
    let mass := ((2 : ℝ≥0∞)⁻¹)^2 *
      (environmentLaw d p {ω | Nonreturning ω r.state}) * ENNReal.ofReal (rate : ℝ)
    (∫⁻ z, if z ∈ G then ENNReal.ofReal (exclusionCubeVariation
      (fun q => rootedAnchorWalkValue (B := B) L M K h rank f ref q z) 0 (2*scale)) else 0 ∂μ) ≤
      (mass⁻¹ * ENNReal.ofReal ((6*d*H : ℝ) * (B : ℝ)^d * (rate : ℝ))) ^ (1/2 : ℝ) * D ^ (1/2 : ℝ) := by
  intro f μ mass
  let R := groundedComparisonRadius B scale
  let corner : Site d := fun _ => -(R : ℤ)
  let S := exclusionCubeEdges (0 : Site d) (2*scale)
  let load := originalWindowLoadSq (B := B) (b := b) L M K h corner (2*R+1) S
  let ν := rootedSignedLaw b d p rate
  let event := rootedDoubleSourceProjection (b := b) ⁻¹' escapingDoubleSource r.state rank
  let charge (n : ℕ) (z : RootedSignedSample b d) :=
    ENNReal.ofReal (rootedFiniteGroundedChargeAt (B := B) L M K h rank hr n f r R H z)
  let F (n : ℕ) (z : RootedSignedSample b d) := (charge n z)^ (1/2 : ℝ) * (load z)^ (1/2 : ℝ)
  let hpow (x : ℝ≥0∞) := x ^ (1/2 : ℝ)
  let ψ (x : ℝ≥0∞) := hpow (mass⁻¹ * x) * hpow D
  have hf (a : State d) : ‖f a‖ ≤ 1 := (groundedFourierPayoff_norm k ε a).le
  have hcharge (n : ℕ) : Measurable (charge n) :=
    ENNReal.measurable_ofReal.comp (measurable_rootedFiniteGroundedChargeAt L M K h rank hr n f hf r R H)
  have hmload : Measurable load := measurable_originalWindowLoadSq L M K h corner (2*R+1) S
  have hpowc : Continuous hpow := ENNReal.continuous_rpow_const
  have hF (n : ℕ) : Measurable (F n) := (hpowc.measurable.comp (hcharge n)).mul
    (hpowc.measurable.comp hmload)
  have hmass : ν event = mass := by
    unfold ν event mass
    rw [(rootedDoubleSourceProjection_preserves (b := b) p rate).measure_preimage
      (measurableSet_escapingDoubleSource r.state rank).nullMeasurableSet,
      escapingDoubleSource_mass p r.state rate hpos rank]
  have hmass0 : mass ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hθ) (ENNReal.ofReal_pos.mpr hpos).ne'
  have hchargeInt (n : ℕ) : (∫⁻ z, charge n z ∂μ) ≤ mass⁻¹ * (∫⁻ z, charge n z ∂ν) := by
    change (∫⁻ z, charge n z ∂cond ν event) ≤ _
    rw [ProbabilityTheory.cond,lintegral_smul_measure,smul_eq_mul,hmass]
    exact mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _
  have hpow2 (x : ℝ≥0∞) : (hpow x)^ (2 : ℝ) = x := by
    unfold hpow
    rw [← ENNReal.rpow_mul]
    norm_num
  have hholder : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hFF (n : ℕ) : (∫⁻ z, F n z ∂μ) ≤ ψ (∫⁻ z, charge n z ∂ν) := by
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hholder
      (f := fun z => hpow (charge n z)) (g := fun z => hpow (load z))
      (hpowc.measurable.comp (hcharge n)).aemeasurable
      (hpowc.measurable.comp hmload).aemeasurable).trans ?_
    exact (by
      simp only [hpow2]
      exact mul_le_mul' (ENNReal.rpow_le_rpow (hchargeInt n) (by norm_num))
        (ENNReal.rpow_le_rpow hload (by norm_num)))
  have hpψ : Monotone ψ := fun x y hxy =>
    mul_le_mul_left (ENNReal.rpow_le_rpow (mul_le_mul_right hxy _) (by norm_num : (0 : ℝ) ≤ 1/2)) _
  have hcψ : Continuous ψ :=
    (ENNReal.continuous_mul_const (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD)).comp
      (hpowc.comp (ENNReal.continuous_const_mul (ENNReal.inv_ne_top.mpr hmass0)))
  have hl : ψ (liminf (fun n => ∫⁻ z, charge n z ∂ν) atTop) =
      liminf (fun n => ψ (∫⁻ z, charge n z ∂ν)) atTop :=
    hpψ.map_liminf_of_continuousAt _ hcψ.continuousAt
      (isCoboundedUnder_ge_of_le atTop fun _ => le_top) (by isBoundedDefault)
  calc
    _ ≤ ∫⁻ z, liminf (fun n => F n z) atTop ∂μ := lintegral_mono_ae
      (escapingSignedPalm_ae_route_variation_le_liminf L M K h rank hr hb p rate hpos
        f hf ref r hθ hrCell scale H hscale G hfit hcap)
    _ ≤ liminf (fun n => ∫⁻ z, F n z ∂μ) atTop := lintegral_liminf_le hF
    _ ≤ liminf (fun n => ψ (∫⁻ z, charge n z ∂ν)) atTop :=
      liminf_le_liminf (Eventually.of_forall hFF) (by isBoundedDefault)
        (isCoboundedUnder_ge_of_le atTop fun _ => le_top)
    _ = ψ (liminf (fun n => ∫⁻ z, charge n z ∂ν) atTop) := hl.symm
    _ ≤ _ := hpψ (rootedFiniteGroundedChargeAt_liminf_le
      L M K h rank hr hb k ε p rate r hrCell R H)

/-- One actual (possibly final nondyadic) neighboring-scale increment.
The same good event can be used throughout a sequence of scales. -/
theorem escapingSignedPalm_anchorMean_step_lintegral_le (L M K h : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (k : Fin d → ℝ) (ε : ℝ) (ref : Port d) (r : PositiveRootSlot d)
    (hθ : environmentLaw d p {ω | Nonreturning ω r.state} ≠ 0)
    (hrCell : r.1 ∈ CutVolume.cellSites 0 B) (scale outer H : ℕ) (hscale : 0 < scale)
    (h₁ : scale ≤ outer) (h₂ : outer ≤ 2*scale)
    (G : Set (RootedSignedSample b d))
    (hfit : ∀ z ∈ G, rootedDyadicRouteGood (B := B) L M K h scale z)
    (hcap : ∀ z ∈ G, (groundedCoarseCutSlots B scale (sampleCut z.1)).card ≤ H)
    (D : ℝ≥0∞) (hD : D ≠ ⊤)
    (hload :
      let R := groundedComparisonRadius B scale
      let corner : Site d := fun _ => -(R : ℤ)
      (∫⁻ z, originalWindowLoadSq (B := B) (b := b) L M K h corner (2*R+1)
        (exclusionCubeEdges 0 (2*scale)) z ∂escapingSignedPalm p rate r.state rank) ≤ D) :
    let f := groundedFourierPayoff k ε
    let μ := escapingSignedPalm (b := b) p rate r.state rank
    (∫⁻ z, if z ∈ G then ENNReal.ofReal
      ‖rootedAnchorMean (B := B) L M K h rank f ref 0 scale z -
        rootedAnchorMean (B := B) L M K h rank f ref 0 outer z‖ else 0 ∂μ) ≤
      ENNReal.ofReal (2 * ((4*scale+1 : ℕ) : ℝ) / (((2*scale+1 : ℕ) : ℝ)^d)) *
      ((ENNReal.ofReal ((24*d*H : ℝ) * (B : ℝ)^d) /
        (environmentLaw d p {ω | Nonreturning ω r.state})) ^ (1/2 : ℝ) * D ^ (1/2 : ℝ)) := by
  intro f μ
  let C : ℝ := 2 * ((4*scale+1 : ℕ) : ℝ) / (((2*scale+1 : ℕ) : ℝ)^d)
  let var (z : RootedSignedSample b d) :=
    if z ∈ G then ENNReal.ofReal (exclusionCubeVariation
      (fun q => rootedAnchorWalkValue (B := B) L M K h rank f ref q z) 0 (2*scale)) else 0
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound := escapingSignedPalm_routeVariation_lintegral_le L M K h rank hr hb p rate hpos
    k ε ref r hθ hrCell scale H hscale G hfit hcap D hD hload
  let θ := environmentLaw d p {ω | Nonreturning ω r.state}
  let qrate := ENNReal.ofReal (rate : ℝ)
  let val : ℝ := (6*d*H : ℝ) * (B : ℝ)^d
  have hnormalize :
      ((((2 : ℝ≥0∞)⁻¹)^2 * θ * qrate)⁻¹ * ENNReal.ofReal (val * (rate : ℝ))) =
      ENNReal.ofReal ((24*d*H : ℝ) * (B : ℝ)^d) / θ := by
    have hq0 : qrate ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
    have hqf : qrate ≠ ⊤ := ENNReal.ofReal_ne_top
    have hval : 0 ≤ val := by dsimp [val]; positivity
    have h₄ : (24*d*H : ℝ) * (B : ℝ)^d = 4*val := by dsimp [val]; ring
    rw [h₄,ENNReal.ofReal_mul hval,ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inr hqf) (Or.inr hq0)]
    calc
      _ = ((((2 : ℝ≥0∞)⁻¹)^2 * θ)⁻¹ * ENNReal.ofReal val) * (qrate⁻¹ * qrate) := by
        change _ * _ * (ENNReal.ofReal val * qrate) = _
        ac_rfl
      _ = _ := by
        rw [ENNReal.inv_mul_cancel hq0 hqf,mul_one,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        have he : (((2 : ℝ≥0∞)⁻¹)^2)⁻¹ = ENNReal.ofReal 4 := by
          rw [← ENNReal.inv_pow,inv_inv]
          norm_num
        rw [he]
        ac_rfl
  change (∫⁻ z, var z ∂μ) ≤
    ((((2 : ℝ≥0∞)⁻¹)^2 * θ * qrate)⁻¹ * ENNReal.ofReal (val * (rate : ℝ))) ^ (1/2 : ℝ) *
      D ^ (1/2 : ℝ) at hbound
  rw [hnormalize] at hbound
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal C * var z ∂μ := by
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ G
      · simp only [hz,ite_true,var]
        rw [← ENNReal.ofReal_mul hC]
        apply ENNReal.ofReal_le_ofReal
        exact exclusionCubeMean_norm_sub_le_doubleVariation
          (fun q => rootedAnchorWalkValue (B := B) L M K h rank f ref q z) 0 scale outer h₁ h₂
      · simp [var,hz]
    _ = ENNReal.ofReal C * (∫⁻ z, var z ∂μ) := lintegral_const_mul' _ var ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right hbound _

end LorentzMirror.Homogenization
