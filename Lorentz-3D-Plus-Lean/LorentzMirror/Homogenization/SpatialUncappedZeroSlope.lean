import LorentzMirror.Homogenization.SpatialCappedSlopeIdentification

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology unitInterval BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B : ℕ} [NeZero b] [NeZero B]

/-- Actual zero-cut cap removal for a spatial family of physical
potentials. The integrability needed is exactly that of the true
neighboring anchor difference in the original product law. -/
theorem spatialZeroObserved_cappedAnchorIntegral_tendsto {n : ℕ} (hb : 3 ≤ b)
    (L K M : ℕ) (h p : ℝ) (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (hmiss : ∀ a : State (n+3), ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (r : ℝ≥0∞) (hrsmall : r ≤ 1/2)
    (witness : ∀ (anchor : Site (n+3)) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r)
    (i : Fin (n+3)) (τ : Measure (Space (n+3))) [IsFiniteMeasure τ]
    (ψ : Space (n+3) → ℂ) (hψ : Measurable ψ) (Mψ : ℝ) (hψb : ∀ x, ‖ψ x‖ ≤ Mψ) :
    let μ₀ := zeroObservedLaw b (n+3) p rank
    let μ := τ.prod μ₀
    let Ω := Space (n+3) × RootedZeroSignedSample b (n+3)
    ∀ (F : Ω → Site (n+3) → ℂ) (w : PhysicalDart (n+3) → Lp ℂ 2 μ),
      (∀ᵐ v ∂μ, ∀ s t, zeroOutgoing (B := B) L M K h s v.2 →
        observedZeroEndpoint (B := B) L M K h s v.2 = some (.inl t) →
        w (.inl s) v = F v t.1 - F v s.1) →
      let Δ (v : Ω) := F v (zeroObservedAnchorSite (B := B) L M K h (Port.displacement (i,true)) v.2) -
        F v (zeroObservedAnchorSite (B := B) L M K h 0 v.2)
      Integrable Δ μ →
      Tendsto (fun J => ∫ v, ψ v.1 * star (cappedZeroAnchorIntegral (B := B) L M K h i J
        (fun a => w (.inl a) v) v.2) ∂μ) atTop (𝓝 (∫ v, ψ v.1 * star (Δ v) ∂μ)) := by
  intro μ₀ μ Ω F w hw Δ hΔ
  have hb' : 1 < b := by omega
  let ν := (gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p)
  let _ : IsProbabilityMeasure (commonSignLaw (n+3)) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (gridDigitLaw b (n+3)) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw (n+3) p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (rootedZeroSignedLaw b (n+3) p) := by unfold rootedZeroSignedLaw; infer_instance
  let _ : IsProbabilityMeasure μ₀ := by unfold μ₀; exact
    (Measure.isProbabilityMeasure_map_iff (measurable_observeZeroSigns rank hr).aemeasurable).mpr inferInstance
  have hg₀ : MeasurePreserving (Prod.fst : RootedZeroSignedSample b (n+3) → AnchorGeometrySample b (n+3))
      μ₀ ν := by
    have hp : MeasurePreserving
        (Prod.fst : RootedZeroSignedSample b (n+3) → AnchorGeometrySample b (n+3))
        (rootedZeroSignedLaw b (n+3) p) ν := measurePreserving_fst
    dsimp only [μ₀]
    rw [← (observeZeroSigns_preserves (b := b) p rank hr).map_eq]
    constructor
    · exact measurable_fst
    · rw [Measure.map_map measurable_fst (measurable_observeZeroSigns rank hr)]
      exact hp.map_eq
  have ht : QuasiMeasurePreserving (Prod.snd : Ω → RootedZeroSignedSample b (n+3)) μ μ₀ :=
    Measure.quasiMeasurePreserving_snd
  have hg := hg₀.quasiMeasurePreserving.comp ht
  let E (J : ℕ) (v : Ω) :=
    (cappedOriginalAnchorWord (B := B) L M K h 0 i J v.2.1).isSome = true
  have hE (J : ℕ) : MeasurableSet {v | E J v} :=
    measurable_snd (measurableSet_cappedZeroAnchorExists (B := B) L M K h i J)
  have hcap' : ∀ᵐ v ∂μ, ∀ᶠ J in atTop, E J v := by
    filter_upwards [hg.ae (ae_selectOriginalAnchorRoute (B := B) hb L K M h p hcap hsize hpos r hrsmall witness)] with v hv
    obtain ⟨word,hword⟩ := hv 0 i
    change selectOriginalAnchorRoute (B := B) L M K h v.2.1 0 i = some word at hword
    obtain ⟨m₁,m₂,x,y,hx,hy,_⟩ :=
      (selectOriginalAnchorRoute_some_iff L M K h v.2.1 0 i word).mp hword |>.1
    filter_upwards [eventually_ge_atTop (max m₁ m₂)] with J hJ
    change (cappedOriginalAnchorWord (B := B) L M K h 0 i J v.2.1).isSome = true
    rw [cappedOriginalAnchorWord,if_pos ⟨max m₁ m₂,hJ,m₁,m₂,x,y,hx,hy,rfl⟩,hword]
    rfl
  let A (v : Ω) := ψ v.1 * star (Δ v)
  have hA : Integrable A μ := by
    have hs : Integrable (fun v => star (Δ v)) μ :=
      ⟨(continuous_star.comp_aestronglyMeasurable hΔ.aestronglyMeasurable), by
        simpa only [hasFiniteIntegral_iff_norm,norm_star] using hΔ.hasFiniteIntegral⟩
    have hI := hs.mul_bdd (hψ.comp measurable_fst).aestronglyMeasurable (c := Mψ)
      (Eventually.of_forall fun v : Ω => hψb v.1)
    simpa [A,mul_comm] using hI
  have hid (J : ℕ) : ∀ᵐ v ∂μ, ψ v.1 * star (cappedZeroAnchorIntegral (B := B) L M K h i J
      (fun a => w (.inl a) v) v.2) = {v | E J v}.indicator A v := by
    have hx : ∀ᵐ z : AnchorGeometrySample b (n+3) ∂ν,
        ∀ x, ∀ᶠ l in atTop, x ∈ digitRootBox B (anchorGeometryDigits z) l :=
      measurePreserving_fst.quasiMeasurePreserving.ae (digitRootBox_exhausts_ae (B := B) hb' (NeZero.pos B))
    have hs : ∀ᵐ z : AnchorGeometrySample b (n+3) ∂ν,
        ∀ x, (z.2 x).1 = false → (z.2 x).2 = Matching.straight (n+3) :=
      measurePreserving_snd.quasiMeasurePreserving.ae (markedEnvironmentLaw_ae_blank_straight (n+3) p)
    filter_upwards [hw,hg.ae hx,hg.ae hs,ht.ae (ae_zeroObservedEnd_reciprocal (B := B)
      L M K h rank hr p hb' hmiss)] with v hv hx hs hr'
    have he := cappedZeroAnchorIntegral_eq_increment (B := B) L M K h i J v.2 (F v)
      (fun a => w (.inl a) v) hv hx hs hr'
    rw [he]
    by_cases hm : (cappedOriginalAnchorWord (B := B) L M K h 0 i J v.2.1).isSome = true
    · have hh : v ∈ {v | E J v} := hm
      simp [hm,Set.indicator_of_mem hh,A,Δ]
    · have hh : v ∉ {v | E J v} := hm
      simp [hm,Set.indicator_of_notMem hh]
  have hd : Tendsto (fun J => ∫ v, {v | E J v}.indicator A v ∂μ) atTop (𝓝 (∫ v, A v ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun v => ‖A v‖)
    · exact fun J => hA.aestronglyMeasurable.indicator (hE J)
    · exact hA.norm
    · exact fun J => Eventually.of_forall fun v => by
        by_cases hv : v ∈ {v | E J v} <;> simp [hv]
    · filter_upwards [hcap'] with v hv
      exact tendsto_const_nhds.congr' (hv.mono fun J hJ => (Set.indicator_of_mem (show v ∈ {v | E J v} from hJ) A).symm)
  exact hd.congr fun J => integral_congr_ae (Filter.EventuallyEq.symm (hid J))

end LorentzMirror.Homogenization
