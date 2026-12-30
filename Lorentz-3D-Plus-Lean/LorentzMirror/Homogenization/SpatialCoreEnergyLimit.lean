import LorentzMirror.Homogenization.SpatialCoreEnergyDisintegration
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]
variable (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)

local instance spatialInfiniteDartSpace : MeasurableSpace (PhysicalDart d) := ⊤
local instance spatialInfiniteDartSingleton : MeasurableSingletonClass (PhysicalDart d) := ⟨fun _ => trivial⟩
local instance spatialInfinitePortSetSpace : MeasurableSpace (Finset (Port d)) := ⊤

local notation "A[" z "]" => rootedInfiniteChart (B := B) L M K slope rank z

theorem measurable_rootedSpatialInfinitePrefixMean (N : ℕ) (f : State d → ℂ) (q : PhysicalDart d) :
    Measurable (fun z : RootedSignedSample b d => chartPrefixMean (A[z]) f N q) := by
  unfold chartPrefixMean
  have h := (measurable_rootedInfiniteExitPrefix (B := B) (b := b) L M K slope rank f N Prod.fst
    measurable_fst (fun _ => q) measurable_const Prod.snd measurable_snd).stronglyMeasurable
  exact (h.integral_prod_right' (ν := walkCoinLaw d)).measurable

theorem measurable_rootedSpatialInfiniteGroundedCesaroMean (N : ℕ) (f : State d → ℂ) (q : PhysicalDart d) :
    Measurable (fun z : RootedSignedSample b d => chartGroundedCesaroMean (A[z]) f N q) := by
  cases q with
  | inr q => exact measurable_const
  | inl q =>
    simpa only [chartGroundedCesaroMean,chartCesaroMean] using
      (Finset.measurable_sum (Finset.range N) fun j _ =>
        measurable_rootedSpatialInfinitePrefixMean (B := B) L M K slope rank j f (.inl q)).div_const (N : ℂ)

theorem measurable_rootedSpatialInfiniteCesaroCoreGradient (N : ℕ) (f : State d → ℂ) (a : State d) :
    Measurable (fun z : RootedSignedSample b d => chartGroundedCesaroCoreGradient (A[z]) f N a) := by
  have hh := measurable_rootedInfiniteJumpEnd (B := B) (b := b) L M K slope rank a
  have hv : Measurable (fun z : RootedSignedSample b d =>
      chartGroundedCesaroMean (A[z]) f N ((A[z]).jumpEnd a)) :=
    (measurable_from_prod_countable_left (f := fun v : RootedSignedSample b d × PhysicalDart d =>
      chartGroundedCesaroMean (A[v.1]) f N v.2)
      (measurable_rootedSpatialInfiniteGroundedCesaroMean (B := B) L M K slope rank N f)).comp
        (measurable_id.prodMk hh)
  have hu := measurable_rootedSpatialInfiniteGroundedCesaroMean (B := B) (b := b)
    L M K slope rank N f (.inl a)
  have hgate : MeasurableSet {z : RootedSignedSample b d | a.2 ∈ (A[z]).outgoing a.1} :=
    (measurable_rootedInfiniteOutgoingPortSet (B := B) L M K slope rank a.1)
      (show MeasurableSet {s : Finset (Port d) | a.2 ∈ s} from trivial)
  exact (hv.sub hu).ite hgate measurable_const

/-- Reorder the original sample to keep the independent cut field last. -/
theorem cutLastSigned_preserves (p : ℝ) (rate : I) :
    MeasurePreserving (fun z : (((Fin d × ℕ → Fin b) × (Site d → Bool × Matching d)) ×
      (State d → Bool)) × (PhysicalBond d → Bool) => ((z.1.1.1,z.1.1.2,z.2),z.1.2))
      ((((gridDigitLaw b d).prod (markedEnvironmentLaw d p)).prod (commonSignLaw d)).prod
        (latticeCutLaw d rate)) (rootedSignedLaw b d p rate) := by
  let D := gridDigitLaw b d
  let E := markedEnvironmentLaw d p
  let T := commonSignLaw d
  let U := latticeCutLaw d rate
  let _ : IsProbabilityMeasure D := by unfold D gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure E := by unfold E markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure T := by unfold T commonSignLaw; infer_instance
  let p₁ := measurePreserving_prodAssoc (D.prod E) T U
  let p₂ := (MeasurePreserving.id (D.prod E)).prod (Measure.measurePreserving_swap (μ := T) (ν := U))
  let p₃ := (measurePreserving_prodAssoc (D.prod E) U T).symm
  let p₄ := (measurePreserving_prodAssoc D E U).prod (MeasurePreserving.id T)
  exact p₄.comp (p₃.comp (p₂.comp p₁))

theorem ae_rootedSpatialCesaroCoreGradient_tendsto (hb : 1 < b) (p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (N : ℕ) (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (a : State d) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      Tendsto (fun n => chartGroundedCesaroCoreGradient
        (rootedSpatialFiniteChart (B := B) L M K slope rank hr n z) f N a) atTop
        (𝓝 (chartGroundedCesaroCoreGradient (A[z]) f N a)) := by
  let F (n : ℕ) (z : RootedSignedSample b d) := chartGroundedCesaroCoreGradient
    (rootedSpatialFiniteChart (B := B) L M K slope rank hr n z) f N a
  let G (z : RootedSignedSample b d) := chartGroundedCesaroCoreGradient (A[z]) f N a
  have hE : MeasurableSet {z | Tendsto (fun n => F n z) atTop (𝓝 (G z))} := by
    rw [show {z | Tendsto (fun n => F n z) atTop (𝓝 (G z))} =
      {z | Tendsto (fun n => F n z - G z) atTop (𝓝 0)} from by
        ext z
        exact tendsto_sub_nhds_zero_iff.symm]
    exact measurableSet_tendsto (𝓝 0) fun n =>
      (measurable_rootedSpatialCesaroCoreGradient (B := B) L M K slope rank hr n N f a).sub
        (measurable_rootedSpatialInfiniteCesaroCoreGradient (B := B) L M K slope rank N f a)
  let D := gridDigitLaw b d
  let E := markedEnvironmentLaw d p
  let T := commonSignLaw d
  let U := latticeCutLaw d rate
  have hmap := cutLastSigned_preserves (d := d) (b := b) p rate
  have hd := (Measure.quasiMeasurePreserving_fst (μ := D.prod E) (ν := T)).ae
    ((Measure.quasiMeasurePreserving_fst (μ := D) (ν := E)).ae
      (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B)))
  change ∀ᵐ z ∂rootedSignedLaw b d p rate, Tendsto (fun n => F n z) atTop (𝓝 (G z))
  rw [← hmap.map_eq]
  apply (ae_map_iff hmap.measurable.aemeasurable hE).mpr
  apply (Measure.ae_prod_iff_ae_ae (hmap.measurable hE)).mpr
  filter_upwards [hd] with z hbox
  filter_upwards [rootedSpatialCesaroCoreGradient_tendsto_exhaustion_slice (B := B) L M K slope rank hr
    z.1.1 z.1.2 z.2 rate hpos hbox f zero_le_one hf] with cut hc
  exact hc a N

theorem chartGroundedCesaroCoreGradient_normSq_le (A : PortWalkChart d)
    (f : State d → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (N : ℕ) (a : State d) :
    Complex.normSq (chartGroundedCesaroCoreGradient A f N a) ≤ 4 := by
  have hu (q : PhysicalDart d) : ‖chartGroundedCesaroMean A f N q‖ ≤ 1 := by
    cases q with
    | inl q => exact norm_chartCesaroMean_le_one A f N (.inl q) hf
    | inr _ => simp [chartGroundedCesaroMean]
  rw [← Complex.sq_norm]
  apply (pow_le_pow_left₀ (norm_nonneg _) _ 2).trans (show (2 : ℝ)^2 ≤ 4 by norm_num)
  unfold chartGroundedCesaroCoreGradient
  split
  · exact (norm_sub_le _ _).trans ((add_le_add (hu _) (hu _)).trans (by norm_num))
  · simp

/-- The positive-rate rooted energy of the actual harmonic gradient is
of order the cut rate. The finite-height limit is taken at fixed prefix
time before the latter tends to infinity. -/
theorem rootedGroundedFourierCoreGradient_lintegral_le (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (k : Space d) (ε : ℝ) (a : State d) :
    (∫⁻ z, ENNReal.ofReal (Complex.normSq (rootedGroundedWalkGradient (B := B)
      L M K slope rank (midpointFourierPayoff k ε) (.inl a) z)) ∂rootedSignedLaw b d p rate) ≤
      ENNReal.ofReal ((B : ℝ)^d * (4 * (d : ℝ) * (rate : ℝ))) := by
  let μ := rootedSignedLaw b d p rate
  letI : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw gridDigitLaw commonSignLaw; infer_instance
  let f := midpointFourierPayoff k ε
  have hf (q : State d) : ‖f q‖ ≤ 1 := (norm_midpointFourierPayoff k ε q).le
  let F (n N : ℕ) (z : RootedSignedSample b d) :=
    ENNReal.ofReal (rootedFiniteCesaroCoreEnergy (B := B) L M K slope rank hr n N k ε a z)
  let G (N : ℕ) (z : RootedSignedSample b d) :=
    ENNReal.ofReal (Complex.normSq (chartGroundedCesaroCoreGradient (A[z]) f N a))
  let H (z : RootedSignedSample b d) :=
    ENNReal.ofReal (Complex.normSq (rootedGroundedWalkGradient (B := B) L M K slope rank f (.inl a) z))
  have hG (N : ℕ) : Measurable (G N) :=
    (Complex.continuous_normSq.measurable.comp
      (measurable_rootedSpatialInfiniteCesaroCoreGradient (B := B) L M K slope rank N f a)).ennreal_ofReal
  have hfin : (∫⁻ _z, (4 : ℝ≥0∞) ∂μ) ≠ ∞ := by simp
  let ext (n : ℕ) :=
    (LorentzMirror.Affine.exteriorPortCount (cube d (B*b^n)) : ℝ) / (cube d (B*b^n)).card
  have hExt : Tendsto ext atTop (𝓝 0) :=
    (LorentzMirror.Affine.cube_exteriorPort_fraction_tendsto_zero d).comp
      (Filter.Tendsto.const_mul_atTop' (NeZero.pos B) (tendsto_pow_atTop_atTop_of_one_lt hb))
  have hGN (N : ℕ) (hN : 0 < N) :
      (∫⁻ z, G N z ∂μ) ≤ ENNReal.ofReal ((B : ℝ)^d * (4 * (d : ℝ) * (rate : ℝ) + 8 * (d : ℝ) / N)) := by
    have hfg : Tendsto (fun n => ∫⁻ z, F n N z ∂μ) atTop (𝓝 (∫⁻ z, G N z ∂μ)) := by
      apply tendsto_lintegral_of_dominated_convergence (fun _ => 4)
      · exact fun n => (measurable_rootedFiniteCesaroCoreEnergy (B := B)
          L M K slope rank hr n N k ε a).ennreal_ofReal
      · exact fun n => Eventually.of_forall fun z => by
          have h := chartGroundedCesaroCoreGradient_normSq_le
            (rootedSpatialFiniteChart (B := B) L M K slope rank hr n z) f hf N a
          simpa [F,rootedFiniteCesaroCoreEnergy] using ENNReal.ofReal_le_ofReal h
      · exact hfin
      · filter_upwards [ae_rootedSpatialCesaroCoreGradient_tendsto (B := B) L M K slope rank hr
          hb p rate hpos N f hf a] with z hz
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (Complex.continuous_normSq.continuousAt.tendsto.comp hz)
    have ht : Tendsto (fun n => ENNReal.ofReal ((B : ℝ)^d *
          (2 * (ext n + ((2*d : ℕ) : ℝ) * (rate : ℝ)) + 8 * (d : ℝ) / N))) atTop
        (𝓝 (ENNReal.ofReal ((B : ℝ)^d * (4 * (d : ℝ) * (rate : ℝ) + 8 * (d : ℝ) / N)))) := by
      apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      convert (((hExt.add_const _).const_mul 2).add_const _).const_mul ((B : ℝ)^d) using 2
      push_cast
      ring
    exact le_of_tendsto_of_tendsto hfg ht
      (Eventually.of_forall fun n => rootedFiniteCesaroCoreEnergy_lintegral_le (B := B)
        L M K slope rank hr n N hN.ne' k ε a p rate)
  have hGH : Tendsto (fun N => ∫⁻ z, G (N+1) z ∂μ) atTop (𝓝 (∫⁻ z, H z ∂μ)) := by
    apply tendsto_lintegral_of_dominated_convergence (fun _ => 4)
    · exact fun N => hG (N+1)
    · exact fun N => Eventually.of_forall fun z => by
        simpa [G] using ENNReal.ofReal_le_ofReal (chartGroundedCesaroCoreGradient_normSq_le (A[z]) f hf (N+1) a)
    · exact hfin
    · exact Eventually.of_forall fun z => ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (Complex.continuous_normSq.continuousAt.tendsto.comp
          ((chartGroundedCesaroCoreGradient_tendsto (B := B) L M K slope rank f a zero_le_one hf z).comp
            (tendsto_add_atTop_nat 1)))
  have hN : Tendsto (fun N : ℕ => ((N+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hsmall : Tendsto (fun N : ℕ => (8 * (d : ℝ)) / ((N+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using hN.inv_tendsto_atTop.const_mul (8 * (d : ℝ))
  have hupper : Tendsto (fun N : ℕ => ENNReal.ofReal ((B : ℝ)^d *
      (4 * (d : ℝ) * (rate : ℝ) + 8 * (d : ℝ) / ((N+1 : ℕ) : ℝ)))) atTop
      (𝓝 (ENNReal.ofReal ((B : ℝ)^d * (4 * (d : ℝ) * (rate : ℝ))))) := by
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    simpa only [add_zero] using (hsmall.const_add (4 * (d : ℝ) * (rate : ℝ))).const_mul ((B : ℝ)^d)
  exact le_of_tendsto_of_tendsto hGH hupper (Eventually.of_forall fun N => hGN (N+1) (Nat.succ_pos N))

end LorentzMirror.Homogenization
