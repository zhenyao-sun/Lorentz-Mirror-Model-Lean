import LorentzMirror.Homogenization.PhysicalFluxHeadUntruncation

open MeasureTheory Filter Set
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B n : ℕ} [NeZero b] [NeZero B]

/-- Integrate the error of changing the truncated coefficient on the
compact physical head sum. The same original head and departure
anchor are used throughout. -/
theorem physicalFlux_normalizedHeadCoefficient_error_le
    (L M K h p : ℝ) (rank : State (n+3) → ℕ) (rate : I)
    (ε : ℝ) (k : Space (n+3)) (ref : Port (n+3))
    (a : State (n+3)) (T : Finset (Site (n+3))) (V E : ℝ≥0∞)
    (hT : (ENNReal.ofReal ε)^(n+3) * (T.card : ℝ≥0∞) ≤ V)
    (F G : Site (n+3) → RootedSignedSample b (n+3) → ℝ)
    (hF : ∀ q, Measurable (F q)) (hG : ∀ q, Measurable (G q))
    (hE : ∀ q ∈ T, (∫⁻ z, ENNReal.ofReal |F q z-G q z| ∂rootedSignedLaw b (n+3) p rate) ≤ E) :
    let μ := rootedSignedLaw b (n+3) p rate
    let f := midpointFourierPayoff k ε
    let U := spatialAnchorValue (B := B) L M K h rank f ref
    let Y q := rootedFluxCoreHeadValue (B := B) L M K h rank f (shiftState (cellOffset B q) a)
    let S (H : Site (n+3) → RootedSignedSample b (n+3) → ℝ) :=
      ∫⁻ z, (ENNReal.ofReal ε)^(n+3) *
        ∑ q ∈ T, ENNReal.ofReal ‖(H q z : ℂ) * (Y q z-U q z)‖ ∂μ
    S F ≤ S G + 2*V*E := by
  intro μ f U Y S
  have hU (q : Site (n+3)) (z : RootedSignedSample b (n+3)) : ‖U q z‖ ≤ 1 :=
    norm_spatialAnchorValue_le (B := B) L M K h rank f ref q (fun z => (norm_midpointFourierPayoff k ε z).le) z
  have hY (q : Site (n+3)) (z : RootedSignedSample b (n+3)) : ‖Y q z‖ ≤ 1 := by
    dsimp only [Y,rootedFluxCoreHeadValue]
    cases rootedInfiniteArrowEnd (B := B) L M K h z (.inl (shiftState (cellOffset B q) a)) with
    | inl t => exact norm_chartWalkMean_le _ _ _ zero_le_one (fun z => (norm_midpointFourierPayoff k ε z).le)
    | inr t => simp [chartGroundedWalkMean]
  have hmU (q : Site (n+3)) : Measurable (U q) :=
    measurable_spatialAnchorValue (B := B) L M K h rank f ref q
  have hmY (q : Site (n+3)) : Measurable (Y q) :=
    measurable_rootedFluxCoreHeadValue (B := B) L M K h rank f (shiftState (cellOffset B q) a) ref
  let g (q : Site (n+3)) (z : RootedSignedSample b (n+3)) := ENNReal.ofReal ‖(G q z : ℂ)*(Y q z-U q z)‖
  let e (q : Site (n+3)) (z : RootedSignedSample b (n+3)) := ENNReal.ofReal |F q z-G q z|
  let c := (ENNReal.ofReal ε)^(n+3)
  have hmg (q : Site (n+3)) : Measurable (g q) :=
    ((Complex.continuous_ofReal.measurable.comp (hG q)).mul ((hmY q).sub (hmU q))).norm.ennreal_ofReal
  have hme (q : Site (n+3)) : Measurable (e q) :=
    (continuous_abs.measurable.comp ((hF q).sub (hG q))).ennreal_ofReal
  have hpoint (q : Site (n+3)) (z : RootedSignedSample b (n+3)) :
      ENNReal.ofReal ‖(F q z : ℂ) * (Y q z-U q z)‖ ≤ g q z + 2*e q z := by
    have hd : ‖Y q z-U q z‖ ≤ 2 := by
      calc
        _ ≤ ‖Y q z‖+‖U q z‖ := norm_sub_le _ _
        _ ≤ 1+1 := add_le_add (hY q z) (hU q z)
        _ = _ := by norm_num
    have h := norm_add_le ((G q z : ℂ)*(Y q z-U q z)) (((F q z : ℂ)-(G q z : ℂ))*(Y q z-U q z))
    have he : ((G q z : ℂ)*(Y q z-U q z)) + (((F q z : ℂ)-(G q z : ℂ))*(Y q z-U q z)) =
        (F q z : ℂ)*(Y q z-U q z) := by ring
    rw [he] at h
    have ht' : ‖((F q z : ℂ)-(G q z : ℂ))*(Y q z-U q z)‖ ≤ 2 * |F q z-G q z| := by
      rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
    have ht := h.trans (add_le_add le_rfl ht')
    have hh := ENNReal.ofReal_le_ofReal ht
    rw [ENNReal.ofReal_add (norm_nonneg _) (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] at hh
    exact hh
  calc
    _ ≤ ∫⁻ z, c * ∑ q ∈ T, (g q z + 2*e q z) ∂μ := lintegral_mono
      fun z => mul_le_mul' le_rfl (Finset.sum_le_sum fun q _ => hpoint q z)
    _ = S G + (2*c) * ∑ q ∈ T, ∫⁻ z, e q z ∂μ := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,mul_add,← mul_assoc]
      change (∫⁻ z, c * (∑ q ∈ T, g q z) + c * 2 * ∑ q ∈ T, e q z ∂μ) = _
      have hm₁ : Measurable (fun z => c * ∑ q ∈ T, g q z) :=
        measurable_const.mul (Finset.measurable_sum _ fun q _ => hmg q)
      rw [lintegral_add_left hm₁,lintegral_const_mul _ (Finset.measurable_sum _ fun q _ => hme q),
        lintegral_finsetSum _ (fun q _ => hme q),mul_comm c 2]
    _ ≤ _ := by
      apply add_le_add_right
      calc
        _ ≤ 2*c*∑ _q ∈ T, E := mul_le_mul' le_rfl (Finset.sum_le_sum hE)
        _ = 2*(c*(T.card : ℝ≥0∞))*E := by simp only [Finset.sum_const,nsmul_eq_mul]; ac_rfl
        _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl hT) le_rfl

/-- Replace the actual grounded head by the departure-cell anchor in
the full normalized current-displacement sum. The two cutoffs are
removed after the original cut-rate limit, with only the true
uniform clipping and physical jump-moment bounds. -/
theorem physicalFlux_fullHead_replacement_tendsto
    (L K M : ℕ) (h p : ℝ) (rank : State (n+3) → ℕ)
    (hi : Function.Injective rank) (hb : 3 ≤ b)
    (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (hw : ∀ (a : Site (n+3)) (m : ℕ), FullBoxWitnessBound a B b m p L K M h r)
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hrate : ∀ j, (rates j : ℝ) = (ε j)^2)
    (hlim : Tendsto ε atTop (𝓝 0)) (k : Space (n+3)) (ref : Port (n+3))
    (a : State (n+3)) (i : Fin (n+3))
    (T : ℕ → Finset (Site (n+3))) (V : ℝ≥0∞) (hV : V ≠ ∞)
    (hT : ∀ j, (ENNReal.ofReal (ε j))^(n+3) * ((T j).card : ℝ≥0∞) ≤ V)
    (J : ℕ → State (n+3) → RootedSignedSample b (n+3) → ℝ) (hJ : ∀ j t, Measurable (J j t))
    (A K₂ : ℝ≥0∞) (hA : A ≠ ∞) (hK : K₂ ≠ ∞)
    (hmom : ∀ j t u, (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank
      (.inl t) u 4 z) ∂rootedSignedLaw b (n+3) p (rates j)) ≤ A)
    (hcur : ∀ j t, eLpNorm (J j t) 2 (rootedSignedLaw b (n+3) p (rates j)) ≤ K₂)
    (clip : ℕ → ℝ) (hclip : ∀ l, 0 ≤ clip l) (δ : ℕ → ℝ≥0∞) (hδ : Tendsto δ atTop (𝓝 0))
    (herr : ∀ j l t, eLpNorm (fun z => J j t z-clipIncidenceCurrent (clip l) (J j t z)) 2
      (rootedSignedLaw b (n+3) p (rates j)) ≤ δ l) :
    let U j := spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k (ε j)) ref
    let a' q := shiftState (cellOffset B q) a
    let Y j q := rootedFluxCoreHeadValue (B := B) L M K h rank (midpointFourierPayoff k (ε j)) (a' q)
    let F j q z := J j (a' q) z *
      rootedCoreDepartureDisplacement (B := B) L M K h rank (a' q) i z
    Tendsto (fun j => ∫⁻ z, (ENNReal.ofReal (ε j))^(n+3) *
      ∑ q ∈ T j, ENNReal.ofReal ‖(F j q z : ℂ) * (Y j q z-U j q z)‖
      ∂rootedSignedLaw b (n+3) p (rates j)) atTop (𝓝 0) := by
  intro U a' Y F
  let μ j := rootedSignedLaw b (n+3) p (rates j)
  have hp (j : ℕ) : 0 < (rates j : ℝ) := by rw [hrate]; exact pow_pos (hε j) 2
  have hb' : 1 < b := by omega
  have hrate' : Tendsto (fun j => (rates j : ℝ)) atTop (𝓝 0) := by
    simpa only [hrate,zero_pow (by decide : (2:ℕ) ≠ 0)] using hlim.pow 2
  have hA₂ : A^(1/2 : ℝ) ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hA).ne
  have hA₄ : (A^(1/2 : ℝ))^(1/2 : ℝ) ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hA₂).ne
  let X l := δ l * (A^(1/2 : ℝ))^(1/2 : ℝ)
  let c : ℝ≥0∞ := ((n+3 : ℕ) : ℝ≥0∞) * ((n+3 : ℕ) : ℝ≥0∞) * A
  let Yerr (m : ℕ) := K₂ * (((ENNReal.ofReal ((m : ℝ)^2))⁻¹) * c)^(1/2 : ℝ)
  let Q : ℝ≥0∞ := 1 + Fintype.card (WalkCellPort (n+3) B)
  let Werr j := K₂ * ((Q * ENNReal.ofReal (rates j : ℝ))^(1/2 : ℝ) * A^(1/2 : ℝ))^(1/2 : ℝ)
  have hx : Tendsto X atTop (𝓝 0) := by
    simpa only [X,Function.comp_def,zero_mul] using ((ENNReal.continuous_mul_const hA₄).tendsto 0).comp hδ
  have hc : c ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)) hA
  have hy : Tendsto Yerr atTop (𝓝 0) := by
    have ht : Tendsto (fun m : ℕ => (ENNReal.ofReal ((m : ℝ)^2))⁻¹) atTop (𝓝 0) := by
      have h := (ENNReal.continuous_rpow_const (y := (2:ℝ))).continuousAt.tendsto.comp
        ENNReal.tendsto_inv_nat_nhds_zero
      simpa only [ENNReal.ofReal_pow (Nat.cast_nonneg _),ENNReal.ofReal_natCast,ENNReal.inv_pow,
        zero_pow (by decide : (2:ℕ) ≠ 0),Function.comp_def,ENNReal.rpow_ofNat] using h
    have ht' := ((ENNReal.continuous_mul_const hc).tendsto 0).comp ht
    simp only [Function.comp_def,zero_mul] at ht'
    have ht'' := (ENNReal.continuous_rpow_const (y := (1/2:ℝ))).continuousAt.tendsto.comp ht'
    simp only [Function.comp_def,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] at ht''
    simpa only [Yerr,Function.comp_def,mul_zero] using ((ENNReal.continuous_const_mul hK).tendsto 0).comp ht''
  have hz : Tendsto Werr atTop (𝓝 0) := by
    have hQ : Q ≠ ∞ := ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.natCast_ne_top _⟩
    have ht : Tendsto (fun j => ENNReal.ofReal (rates j : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrate'
    have h₁ := ((ENNReal.continuous_const_mul hQ).tendsto 0).comp ht
    simp only [Function.comp_def,mul_zero] at h₁
    have h₂ := (ENNReal.continuous_rpow_const (y := (1/2:ℝ))).continuousAt.tendsto.comp h₁
    simp only [Function.comp_def,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] at h₂
    have h₃ := ((ENNReal.continuous_mul_const hA₂).tendsto 0).comp h₂
    simp only [Function.comp_def,zero_mul] at h₃
    have h₄ := (ENNReal.continuous_rpow_const (y := (1/2:ℝ))).continuousAt.tendsto.comp h₃
    simp only [Function.comp_def,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] at h₄
    simpa only [Werr,Function.comp_def,mul_zero] using ((ENNReal.continuous_const_mul hK).tendsto 0).comp h₄
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ξ hξ
  let L₀ := 2*V
  have hL₀ : L₀ ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hV
  have hhalf : 0 < ξ/2 := ENNReal.div_pos hξ.ne' (by norm_num)
  have ht := ((ENNReal.continuous_const_mul hL₀).tendsto 0).comp ENNReal.tendsto_inv_nat_nhds_zero
  simp only [Function.comp_def,mul_zero] at ht
  obtain ⟨s,hs,hs'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ENNReal.tendsto_nhds_zero.mp ht (ξ/2) hhalf)).exists
  let η := ((s : ℝ≥0∞)⁻¹)
  have hη : 0 < η := ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hsmall : 0 < η/4 := ENNReal.div_pos hη.ne' (by norm_num)
  obtain ⟨l,hl⟩ := (ENNReal.tendsto_nhds_zero.mp hx (η/4) hsmall).exists
  obtain ⟨m,hm,hm'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ENNReal.tendsto_nhds_zero.mp hy (η/4) hsmall)).exists
  let R : ℝ := m
  have hR : 0 < R := Nat.cast_pos.mpr hm
  let H (j : ℕ) (q : Site (n+3)) (z : RootedSignedSample b (n+3)) :=
    rootedShortHeadCoefficient (B := B) L M K h rank (a' q) i (J j (a' q)) (clip l) R z
  let G (j : ℕ) (q : Site (n+3)) (z : RootedSignedSample b (n+3)) : ℂ :=
    (clipIncidenceCurrent (clip l) (J j (a' q) z) *
      clipIncidenceCurrent R (rootedCoreDepartureDisplacement (B := B) L M K h rank (a' q) i z) : ℝ)
  have hG (j q z) : ‖G j q z‖ ≤ clip l * R := by
    simp only [G,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (abs_clipIncidenceCurrent_le (hclip l) _) (abs_clipIncidenceCurrent_le hR.le _)
      (abs_nonneg _) (hclip l)
  have hmG (j q) : Measurable (G j q) := Complex.continuous_ofReal.measurable.comp
    (((lipschitz_clipIncidenceCurrent (clip l)).continuous.measurable.comp (hJ j (a' q))).mul
      ((lipschitz_clipIncidenceCurrent R).continuous.measurable.comp
        (measurable_rootedCoreDepartureDisplacement (B := B) L M K h rank (a' q) i)))
  have hmF (j q) : Measurable (F j q) := (hJ j (a' q)).mul
    (measurable_rootedCoreDepartureDisplacement (B := B) L M K h rank (a' q) i)
  have hmH (j q) : Measurable (H j q) :=
    measurable_rootedShortHeadCoefficient (B := B) L M K h rank (a' q) i (J j (a' q)) (hJ j (a' q)) (clip l) R
  have ht := physicalFlux_actualShortHead_replacement_tendsto (B := B) L K M h p rank hi
    hb hcap hsize hpos r hr hw rates ε hε hrate hlim k ref a R hR.le T (clip l*R)
    (mul_nonneg (hclip l) hR.le) V hV hT G hG hmG
  have hcut (j q z) : (if rootedFluxShortCoreHead (B := B) L M K h rank (a' q) R z then G j q z else 0) =
      (H j q z : ℂ) := by by_cases h' : rootedFluxShortCoreHead (B := B) L M K h rank (a' q) R z <;>
        simp [H,G,rootedShortHeadCoefficient,h']
  have ht' : Tendsto (fun j => ∫⁻ z, (ENNReal.ofReal (ε j))^(n+3) *
      ∑ q ∈ T j, ENNReal.ofReal ‖(H j q z : ℂ)*(Y j q z - U j q z)‖ ∂μ j) atTop (𝓝 0) := by
    refine ht.congr fun j => ?_
    apply lintegral_congr
    intro z
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    change ENNReal.ofReal ‖(if rootedFluxShortCoreHead (B := B) L M K h rank (a' q) R z then G j q z else 0) *
      (Y j q z-U j q z)‖ = _
    rw [hcut]
  filter_upwards [ENNReal.tendsto_nhds_zero.mp ht' (ξ/2) hhalf,ENNReal.tendsto_nhds_zero.mp hz (η/4) hsmall]
    with j hj hj'
  have hres (q : Site (n+3)) : (∫⁻ z, ENNReal.ofReal |F j q z-H j q z| ∂μ j) ≤ η := by
    have h := rootedShortHeadCoefficient_lintegral_error_le (B := B) L M K h p rank hi hb' (rates j) (hp j)
      (a' q) i (J j (a' q)) (hJ j (a' q)) (clip l) R hR ref A K₂ (δ l)
      (hmom j (a' q)) (hcur j (a' q)) (herr j l (a' q))
    refine h.trans ((add_le_add (add_le_add hl hm') hj').trans ?_)
    calc
      _ ≤ η/4 + η/4 + (η/4 + η/4) := by
        rw [add_assoc,add_assoc]
        exact add_le_add le_rfl (add_le_add le_rfl (le_add_of_nonneg_right zero_le))
      _ = η := by
        have hq : η/4 + η/4 = η/2 := by
          have h4 : (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * 2⁻¹ := by
            simpa only [show (2 : ℝ≥0∞)*2 = 4 by norm_num] using
              (ENNReal.mul_inv (a := (2 : ℝ≥0∞)) (b := (2 : ℝ≥0∞)) (by simp) (by simp))
          simp only [div_eq_mul_inv,h4,← mul_add,ENNReal.inv_two_add_inv_two,mul_one]
        rw [hq,ENNReal.add_halves]
  have h := physicalFlux_normalizedHeadCoefficient_error_le (B := B) L M K h p rank (rates j)
    (ε j) k ref a (T j) V η (hT j) (F j) (H j) (hmF j) (hmH j) (fun q _ => hres q)
  exact h.trans ((add_le_add hj hs').trans (ENNReal.add_halves ξ).le)


end LorentzMirror.Homogenization
