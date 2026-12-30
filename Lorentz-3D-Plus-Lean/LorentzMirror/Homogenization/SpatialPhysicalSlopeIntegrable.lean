import LorentzMirror.Homogenization.SpatialCappedRouteNorm
import LorentzMirror.Homogenization.SpatialPhysicalPotential

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology unitInterval BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B : ℕ} [NeZero b] [NeZero B]

set_option maxHeartbeats 900000 in
/-- The true neighboring anchor difference of the actual extracted
potential is integrable on every finite spatial window. All discarded
heights are paid for by the original double-exponential witness bound. -/
theorem spatialActualAnchorDifference_integrable {n : ℕ} (hb : 3 ≤ b)
    (L K M : ℕ) (h p : ℝ) (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (hmiss : ∀ a : State (n+3), ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (r : ℝ≥0∞) (hrsmall : r ≤ 1/2)
    (witness : ∀ (anchor : Site (n+3)) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r)
    (i : Fin (n+3)) (τ : Measure (Space (n+3))) [IsFiniteMeasure τ] :
    let μ₀ := zeroObservedLaw b (n+3) p rank
    let μ := τ.prod μ₀
    let Ω := Space (n+3) × RootedZeroSignedSample b (n+3)
    ∀ (F : Ω → Site (n+3) → ℂ) (w : PhysicalDart (n+3) → Lp ℂ 2 μ) (C : ℝ) (hC : 0 ≤ C),
      (∀ a, ‖w a‖ ≤ C) →
      (∀ᵐ v ∂μ, ∀ s t, zeroOutgoing (B := B) L M K h s v.2 →
        observedZeroEndpoint (B := B) L M K h s v.2 = some (.inl t) →
        w (.inl s) v = F v t.1 - F v s.1) →
      Integrable (fun v => F v (zeroObservedAnchorSite (B := B) L M K h (Port.displacement (i,true)) v.2) -
        F v (zeroObservedAnchorSite (B := B) L M K h 0 v.2)) μ := by
  intro μ₀ μ Ω F w C hC hw hF
  let Δ (v : Ω) := F v (zeroObservedAnchorSite (B := B) L M K h (Port.displacement (i,true)) v.2) -
    F v (zeroObservedAnchorSite (B := B) L M K h 0 v.2)
  change Integrable Δ μ
  have hb' : 1 < b := by omega
  let ν := (gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p)
  let _ : IsProbabilityMeasure (commonSignLaw (n+3)) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (gridDigitLaw b (n+3)) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw (n+3) p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (rootedZeroSignedLaw b (n+3) p) := by unfold rootedZeroSignedLaw; infer_instance
  let _ : IsProbabilityMeasure μ₀ := by
    unfold μ₀
    exact (Measure.isProbabilityMeasure_map_iff (measurable_observeZeroSigns rank hr).aemeasurable).mpr inferInstance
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
  let A₀ (j : ℕ) : Set (RootedZeroSignedSample b (n+3)) := Prod.fst ⁻¹' neighborAnchorHeightSlice (B := B) (b := b) L M K h 0 i j
  let A (j : ℕ) : Set Ω := Prod.snd ⁻¹' A₀ j
  have hA₀ (j : ℕ) : MeasurableSet (A₀ j) := measurable_fst
    (measurableSet_neighborAnchorHeightSlice (B := B) (b := b) L M K h 0 i j)
  have hA (j : ℕ) : MeasurableSet (A j) := measurable_snd (hA₀ j)
  have hAt (j : ℕ) : μ₀ (A₀ (j+1)) ≤ 8*r^(2^j : ℕ) := by
    have hp := rootedGeometry_preserves (b := b) (d := n+3) p (0 : I)
    let E := neighborAnchorHeightSlice (B := B) (b := b) L M K h (0 : Site (n+3)) i (j+1)
    have hE := measurableSet_neighborAnchorHeightSlice (B := B) (b := b) L M K h (0 : Site (n+3)) i (j+1)
    have heq : μ₀ (A₀ (j+1)) = (rootedSignedLaw b (n+3) p (0 : I)) (forgetRootedCuts ⁻¹' E) := by
      change μ₀ (Prod.fst ⁻¹' E) = _
      calc
        _ = ν E := by rw [← hg₀.map_eq,Measure.map_apply hg₀.measurable hE]
        _ = _ := by unfold ν; rw [← hp.map_eq,Measure.map_apply hp.measurable hE]
    rw [heq]
    exact actualNeighborAnchorHeightSlice_le (B := B) hb' L K M h p (0 : I) 0 i j r hrsmall witness
  have heX : ∀ᵐ z : AnchorGeometrySample b (n+3) ∂ν,
      ∀ x, ∀ᶠ l in atTop, x ∈ digitRootBox B (anchorGeometryDigits z) l :=
    measurePreserving_fst.quasiMeasurePreserving.ae (digitRootBox_exhausts_ae (B := B) hb' (NeZero.pos B))
  have heS : ∀ᵐ z : AnchorGeometrySample b (n+3) ∂ν,
      ∀ x, (z.2 x).1 = false → (z.2 x).2 = Matching.straight (n+3) :=
    measurePreserving_snd.quasiMeasurePreserving.ae (markedEnvironmentLaw_ae_blank_straight (n+3) p)
  let G (J : ℕ) (v : Ω) := cappedZeroAnchorIntegral (B := B) L M K h i J (fun a => w (.inl a) v) v.2
  have hG (J : ℕ) : AEStronglyMeasurable (G J) μ := by
    let W := (finite_cappedOriginalAnchorWords (B := B) (b := b) L M K h 0 i J).toFinset
    let V (word : OriginalRouteWord (n+3)) (a : OriginalRouteLetter (n+3)) (t : Bool) (v : Ω) :=
      cappedLetterCoefficient a t ((cappedAnchorLetterPartition (B := B) L M K h 0 i J word a).zero
        (B := B) L M K h v.2) * w (cappedLetterSlot B a t) v
    have hV (word : OriginalRouteWord (n+3)) (a : OriginalRouteLetter (n+3)) (t : Bool) :
        AEStronglyMeasurable (V word a t) μ := by
      have hm : Measurable (fun v : Ω => cappedLetterCoefficient a t
          ((cappedAnchorLetterPartition (B := B) L M K h 0 i J word a).zero (B := B) L M K h v.2)) :=
        ((measurable_of_finite (cappedLetterCoefficient a t)).comp
        ((cappedAnchorLetterPartition (B := B) (b := b) L M K h 0 i J word a).measurable_zero
          (B := B) L M K h)).comp measurable_snd
      exact hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
    have hh (v : Ω) : G J v =
        ∑ word ∈ W, ∑ l : Fin word.length, (V word word[l] true v + V word word[l] false v) :=
      cappedZeroAnchorIntegral_eq_finite_letter_sum (B := B) L M K h i J (fun a => w a v) v.2
    rw [funext hh]
    apply Finset.aestronglyMeasurable_fun_sum
    intro word _
    exact Finset.aestronglyMeasurable_fun_sum _ fun l _ => (hV word word[l] true).add (hV word word[l] false)
  have hroute : ∀ᵐ v ∂μ, ∃ J, v ∈ A J ∧ ∀ l ≥ J, G l v = Δ v := by
    filter_upwards [hg.ae (ae_selectOriginalAnchorRoute (B := B) hb L K M h p hcap hsize hpos r hrsmall witness),
      hg.ae heX,hg.ae heS,hF,ht.ae (ae_zeroObservedEnd_reciprocal (B := B)
        L M K h rank hr p hb' hmiss)] with v hv hX hS hF hr'
    obtain ⟨word,hword⟩ := hv 0 i
    change selectOriginalAnchorRoute (B := B) L M K h v.2.1 0 i = some word at hword
    obtain ⟨m₁,m₂,x,y,hx,hy,_⟩ := (selectOriginalAnchorRoute_some_iff L M K h v.2.1 0 i word).mp hword |>.1
    refine ⟨max m₁ m₂,⟨m₁,m₂,x,y,hx,hy,rfl⟩,fun l hl => ?_⟩
    have he := cappedZeroAnchorIntegral_eq_increment (B := B) L M K h i l v.2 (F v)
      (fun a => w (.inl a) v) hF hX hS hr'
    have hcap : cappedOriginalAnchorWord (B := B) L M K h 0 i l v.2.1 = some word := by
      rw [cappedOriginalAnchorWord,if_pos ⟨max m₁ m₂,hl,m₁,m₂,x,y,hx,hy,rfl⟩,hword]
    simpa [G,Δ,hcap] using he
  have hΔm : AEStronglyMeasurable Δ μ := aestronglyMeasurable_of_tendsto_ae atTop hG (hroute.mono fun v ⟨J,_,hJ⟩ =>
    tendsto_const_nhds.congr' ((eventually_ge_atTop J).mono fun l hl => (hJ l hl).symm))
  let g (v : Ω) (a : State (n+3)) := 2 * ‖w (.inl a) v‖
  have hgM (a : State (n+3)) : AEStronglyMeasurable (fun v => g v a) μ :=
    (Lp.aestronglyMeasurable (w (.inl a))).norm.const_mul _
  let C' := ENNReal.ofReal (2 * C)
  have hgN (a : State (n+3)) : eLpNorm (fun v => g v a) 2 μ ≤ C' := by
    have h := Lp.memLp (w (.inl a))
    have he : eLpNorm (fun v => ‖w (.inl a) v‖) 2 μ = eLpNorm (w (.inl a)) 2 μ :=
      eLpNorm_norm _ (Lp.aestronglyMeasurable (w (.inl a)))
    have hN : eLpNorm (w (.inl a)) 2 μ ≤ ENNReal.ofReal C := by
      apply (ENNReal.toReal_le_toReal h.eLpNorm_ne_top ENNReal.ofReal_ne_top).mp
      rw [← Lp.norm_def,ENNReal.toReal_ofReal hC]
      exact hw _
    calc
      _ ≤ ENNReal.ofReal 2 * eLpNorm (fun v => ‖w (.inl a) v‖) 2 μ := by
        change eLpNorm ((2 : ℝ) • (fun v => ‖w (.inl a) v‖)) 2 μ ≤ _
        have h₂ : ‖(2 : ℝ)‖ₑ = ENNReal.ofReal 2 := by rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (by norm_num)]
        rw [← h₂]; exact eLpNorm_const_smul_le
      _ ≤ C' := by rw [he,show C' = ENNReal.ofReal 2 * ENNReal.ofReal C from ENNReal.ofReal_mul (by norm_num)]; gcongr
  have hcost : ∀ᵐ v ∂μ, ∃ J, v ∈ A J ∧
      |‖Δ v‖| ≤ (anchorWindowSites B (0 : Site (n+3)) (2*b^J)).card *
        ∑ x ∈ anchorWindowSites B (0 : Site (n+3)) (2*b^J), ∑ a : Port (n+3), |g v (x,a)| := by
    filter_upwards [hroute] with v hv
    obtain ⟨J,hJ,hGJ⟩ := hv
    refine ⟨J,hJ,?_⟩
    have hh := norm_cappedZeroAnchorIntegral_le_window (B := B) L M K h i J (fun a => w (.inl a) v) v.2
    have he : G J v = Δ v := hGJ J le_rfl
    change ‖G J v‖ ≤ _ at hh
    rw [he] at hh
    have hg0 (a : State (n+3)) : |g v a| = 2*‖w (.inl a) v‖ := abs_of_nonneg (by unfold g; positivity)
    simp only [abs_of_nonneg (norm_nonneg _),hg0,← Finset.mul_sum]
    exact hh.trans_eq (by ring)
  have hfin : HasFiniteIntegral Δ μ := by
    rw [hasFiniteIntegral_iff_norm]
    have hh := lintegral_ancestorRoute_expense_le (B := B) μ (0 : Site (n+3)) (fun j => 2*b^j) A hA g hgM C' hgN
      (fun v => ‖Δ v‖) hcost
    simp only [abs_of_nonneg (norm_nonneg _)] at hh
    refine hh.trans_lt ?_
    let X := (2 : ℝ≥0∞)^(2*(n+3))
    let Y := C' * (τ univ)^(1/2 : ℝ)
    let K (j : ℕ) : ℝ≥0∞ := ((((2*b^j+1)^(n+3)*B^(n+3) : ℕ) : ℝ≥0∞)^2) *
      (Fintype.card (Port (n+3)) : ℝ≥0∞) * Y * (μ₀ (A₀ j))^(1/2 : ℝ)
    have hY : Y < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _))
    have hp (j : ℕ) : μ (A j) = τ univ * μ₀ (A₀ j) := by
      rw [show A j = univ ×ˢ A₀ j from Set.univ_prod.symm,Measure.prod_prod]
    have hD (j : ℕ) :
        (((2*(2*b^j)+1)^(n+3) * B^(n+3) : ℕ) : ℝ≥0∞)^2 ≤
          X * ((((2*b^j+1)^(n+3) * B^(n+3) : ℕ) : ℝ≥0∞)^2) := by
      have hn : 2*(2*b^j)+1 ≤ 2*(2*b^j+1) := by omega
      have hs : (2*(2*b^j)+1)^(n+3)*B^(n+3) ≤ 2^(n+3)*((2*b^j+1)^(n+3)*B^(n+3)) := by
        have hh := pow_le_pow_left' hn (n+3)
        rw [mul_pow] at hh
        exact (Nat.mul_le_mul_right _ hh).trans_eq (Nat.mul_assoc _ _ _)
      have hc : (((2*(2*b^j)+1)^(n+3) * B^(n+3) : ℕ) : ℝ≥0∞) ≤
          (2 : ℝ≥0∞)^(n+3) * ((((2*b^j+1)^(n+3) * B^(n+3) : ℕ) : ℝ≥0∞)) := by exact_mod_cast hs
      exact (pow_le_pow_left' hc 2).trans_eq (by rw [mul_pow,← pow_mul,mul_comm (n+3) 2])
    refine (ENNReal.tsum_le_tsum (g := fun j => X*K j) (fun j => ?_)).trans_lt ?_
    · rw [hp,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
      have hh := mul_le_mul' (mul_le_mul' (mul_le_mul' (hD j)
        (le_refl (Fintype.card (Port (n+3)) : ℝ≥0∞))) (le_refl C'))
        (le_refl ((τ univ)^(1/2 : ℝ) * (μ₀ (A₀ j))^(1/2 : ℝ)))
      simpa only [K,Y,mul_assoc] using hh
    · rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num))
        (originalAncestor_expenseBudget_lt_top (B := B) (d := n+3) (b := b) μ₀ A₀ (by omega)
          8 Y r (by norm_num) hY hrsmall hAt)
  exact ⟨hΔm,hfin⟩

end LorentzMirror.Homogenization
