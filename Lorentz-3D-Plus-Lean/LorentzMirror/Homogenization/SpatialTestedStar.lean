import LorentzMirror.Homogenization.RefinedDeparturePairing
import LorentzMirror.Homogenization.PositiveObservedGradientShift
import LorentzMirror.Homogenization.PositiveObservedTerminalCharge

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators Topology unitInterval InnerProductSpace

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]
variable {P A : Type*} [Fintype P] [Fintype A]
variable [MeasurableSpace A] [MeasurableSingletonClass A]

set_option maxHeartbeats 1200000 in
/-- Every bounded physical cylinder test and original multiplier
sees a grounded-star defect of order `ε`, uniformly in the spatial cell. -/
theorem norm_spatialDepartureStar_pairing_le
    (D : DeparturePartition b d P A) (L M K slope : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2)
    (k : Space d) (Z : RootedSignedSample b d → ℂ)
    (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1)
    (x : Space d) (y : AmbientCell d B) (port : Port d)
    (c : A → ℂ) (C : ℝ) (hC : 0 ≤ C) (hc : ∀ i, ‖c i‖ ≤ C) :
    ‖∑ a : Port d, ∑ i, c i * spatialDepartureAtomExpectation (B := B)
      D L M K slope rank p rate ε k (.inl (walkCellState 0 (y,a))) Z (x,i)‖ ≤
      C * (Fintype.card (WalkCellPort d B) : ℝ) * ε := by
  let μ := rootedSignedLaw b d p rate
  let ν := positiveObservedLaw b d p rate rank
  let q : Site d := fun i => ⌊x i / (ε * B)⌋
  let T : RootedSignedSample b d → RootedSignedSample b d := shiftPositiveObserved (B := B) q ∘ observePositiveSigns rank
  let W (a : Port d) (z : RootedSignedSample b d) :=
    positiveObservedGradient (B := B) L M K slope (midpointFourierPayoff k ε)
      (.inl (walkCellState 0 (y,a))) z / (ε : ℂ)
  let V (a : Port d) (z : RootedSignedSample b d) :=
    rootedGroundedWalkGradient (B := B) L M K slope rank (midpointFourierPayoff k ε)
      (shiftDart (cellOffset B q) (.inl (walkCellState 0 (y,a)))) z / (ε : ℂ)
  let F z := c (D.positive (B := B) L M K slope (T z))
  let phase := Complex.exp ((ε * ⟪k, realSite (cellOffset B q)⟫_ℝ : ℝ) * Complex.I)
  have hphase : ‖phase‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hpos : 0 < (rate : ℝ) := by rw [hrate]; positivity
  have hT : MeasurePreserving T μ ν :=
    (shiftPositiveObserved_preserves (B := B) p rate hpos hb q rank hr).comp
      (observePositiveSigns_preserves (b := b) p rate rank)
  have hshift (a : Port d) : ∀ᵐ z ∂μ, V a z = phase * W a (T z) := by
    filter_upwards [(observePositiveSigns_preserves (b := b) p rate rank).quasiMeasurePreserving.ae
      (ae_positiveObservedScaledFourierSlot_shift (B := B) L M K slope p rate hpos rank hr hb q k ε
        (walkCellState 0 (y,a)))] with z hz
    change positiveObservedGradient (B := B) L M K slope (midpointFourierPayoff k ε)
      (.inl (shiftState (cellOffset B q) (walkCellState 0 (y,a))))
      (observePositiveSigns rank z) / (ε : ℂ) = _ at hz
    rw [positiveObservedGradient_pullback] at hz
    exact hz
  have hW (a : Port d) : Measurable (W a) :=
    (measurable_positiveObservedGradient (B := B) L M K slope
      (midpointFourierPayoff k ε) (.inl (walkCellState 0 (y,a)))).div_const _
  have hF : Measurable F := (measurable_of_finite c).comp
    ((D.measurable_positive (B := B) L M K slope).comp hT.measurable)
  have hWb (a : Port d) (z : RootedSignedSample b d) : ‖W a z‖ ≤ 2 / ε := by
    dsimp only [W]
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hε.le]
    apply div_le_div_of_nonneg_right _ hε.le
    let S := reportedWalkChart (positiveObservedReport (B := B) L M K slope z)
    have hbound (v : PhysicalDart d) :
        ‖chartGroundedWalkMean S (midpointFourierPayoff k ε) v‖ ≤ 1 := by
      cases v with
      | inl u =>
        exact norm_chartWalkMean_le S (.inl u) _ zero_le_one
          (fun t => (norm_midpointFourierPayoff k ε t).le)
      | inr u => simp [chartGroundedWalkMean]
    let u := walkCellState 0 (y,a)
    change ‖if u.2 ∈ S.outgoing u.1 then chartGroundedWalkMean S (midpointFourierPayoff k ε)
      (S.jumpEnd u) - chartGroundedWalkMean S (midpointFourierPayoff k ε) (.inl u) else 0‖ ≤ 2
    split
    · exact (norm_sub_le _ _).trans ((add_le_add (hbound (S.jumpEnd u)) (hbound (.inl u))).trans_eq
        (by norm_num))
    · simp
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw; infer_instance
  have hI (a : Port d) : Integrable (fun z => Z z * F z * (phase * W a (T z))) μ := by
    refine Integrable.of_bound ((hZ.mul hF).mul (measurable_const.mul
      ((hW a).comp hT.measurable))).aestronglyMeasurable (C * (2 / ε)) ?_
    refine Eventually.of_forall fun z => ?_
    rw [norm_mul,norm_mul,norm_mul,hphase,one_mul]
    exact mul_le_mul ((mul_le_mul_of_nonneg_right (hZb z) (norm_nonneg _)).trans
      (by simpa only [one_mul] using hc (D.positive (B := B) L M K slope (T z))))
      (hWb a (T z)) (norm_nonneg _) hC
  have hpair (a : Port d) :
      (∑ i, c i * spatialDepartureAtomExpectation (B := B) D L M K slope rank p rate ε
        k (.inl (walkCellState 0 (y,a))) Z (x,i)) =
        ∫ z, Z z * F z * (phase * W a (T z)) ∂μ := by
    rw [spatialDepartureAtomExpectation_pairing (B := B) D L M K slope rank p rate ε hε k
      (.inl (walkCellState 0 (y,a))) Z hZ hZb x c]
    apply integral_congr_ae
    filter_upwards [hshift a] with z hz
    exact congrArg (fun t => Z z * F z * t) hz
  have hstar :
      (∫⁻ z, ENNReal.ofReal ‖∑ a : Port d, W a z‖ ∂ν) ≤
        (ENNReal.ofReal ε)⁻¹ * ((Fintype.card (WalkCellPort d B) : ℝ≥0∞) *
          ENNReal.ofReal (rate : ℝ)) := by
    exact (lintegral_mono fun z => Finset.single_le_sum
      (f := fun u : AmbientCell d B => ENNReal.ofReal ‖∑ a : Port d,
        positiveObservedGradient (B := B) L M K slope (midpointFourierPayoff k ε)
          (.inl (walkCellState 0 (u,a))) z / (ε : ℂ)‖)
      (fun _ _ => zero_le) (Finset.mem_univ y)).trans
      (positiveObservedScaledStar_lintegral_le (B := B) L M K slope p rate hpos rank hr hb
        port (midpointFourierPayoff k ε) (fun t => (norm_midpointFourierPayoff k ε t).le) ε hε)
  simp_rw [hpair]
  rw [← integral_finsetSum _ (fun a _ => hI a)]
  let G z := ∑ a : Port d, Z z * F z * (phase * W a (T z))
  have hG : Integrable G μ := integrable_finsetSum _ fun a _ => hI a
  have hpoint (z : RootedSignedSample b d) : ‖G z‖ ≤ C * ‖∑ a : Port d, W a (T z)‖ := by
    simp only [G, ← Finset.mul_sum, norm_mul,hphase,one_mul]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (hZb z) (norm_nonneg _)).trans
        (by simpa only [one_mul] using hc (D.positive (B := B) L M K slope (T z))))
      (norm_nonneg _)
  have hmeas : Measurable (fun z => ENNReal.ofReal ‖∑ a : Port d, W a z‖) :=
    (Finset.measurable_fun_sum _ fun a _ => hW a).norm.ennreal_ofReal
  have hnorm : ENNReal.ofReal ‖∫ z, G z ∂μ‖ ≤ ENNReal.ofReal C *
      ((ENNReal.ofReal ε)⁻¹ * ((Fintype.card (WalkCellPort d B) : ℝ≥0∞) *
        ENNReal.ofReal (rate : ℝ))) := by
    refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm G)).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hG.norm (Eventually.of_forall fun _ => norm_nonneg _)]
    refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hpoint z)).trans ?_
    simp_rw [ENNReal.ofReal_mul hC]
    change (∫⁻ z, ENNReal.ofReal C * ((fun v => ENNReal.ofReal ‖∑ a : Port d, W a v‖) ∘ T) z ∂μ) ≤ _
    rw [lintegral_const_mul _ (hmeas.comp hT.measurable)]
    change ENNReal.ofReal C * (∫⁻ z, ENNReal.ofReal ‖∑ a : Port d, W a (T z)‖ ∂μ) ≤ _
    rw [hT.lintegral_comp hmeas]
    gcongr
  have hscale : (ENNReal.ofReal ε)⁻¹ * ((Fintype.card (WalkCellPort d B) : ℝ≥0∞) *
      ENNReal.ofReal (rate : ℝ)) =
      ENNReal.ofReal ((Fintype.card (WalkCellPort d B) : ℝ) * ε) := by
    rw [hrate, pow_two, ENNReal.ofReal_mul hε.le, ← mul_assoc,
      mul_comm (ENNReal.ofReal ε)⁻¹ _, mul_assoc,
      ← mul_assoc (ENNReal.ofReal ε)⁻¹ (ENNReal.ofReal ε),
      ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  rw [hscale, ← ENNReal.ofReal_mul hC, ← mul_assoc] at hnorm
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hnorm


variable {PP AA : ℕ → Type*} [∀ m, Fintype (PP m)] [∀ m, Fintype (AA m)]
variable [∀ m, MeasurableSpace (AA m)] [∀ m, MeasurableSingletonClass (AA m)]

set_option maxHeartbeats 1200000 in
/-- The ground-terminal defect vanishes in all fixed coarse cylinder
tests of the simultaneously extracted physical star. -/
theorem refinedDeparture_tested_star_eq_zero
    (D : ∀ m, DeparturePartition b d (PP m) (AA m)) (j : ℕ)
    (forget : ∀ m, j ≤ m → AA m → AA j) (L M K slope : ℝ)
    (hplus : ∀ m (h : j ≤ m) z, forget m h ((D m).positive (B := B) L M K slope z) =
      (D j).positive (B := B) L M K slope z)
    (hzero : ∀ m (h : j ≤ m) z, forget m h ((D m).zero (B := B) L M K slope z) =
      (D j).zero (B := B) L M K slope z)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2) (hεlim : Tendsto ε atTop (𝓝 0))
    (r m : ℕ → ℕ) (hr' : StrictMono r) (hm : StrictMono m)
    (hnull : Tendsto (fun n => (D (m n)).discardedMass (B := B) L M K slope rank p (rates (r n)))
      atTop (𝓝 0))
    (τ : Measure (Space d)) [IsFiniteMeasure τ] (y : AmbientCell d B) (port : Port d)
    (k : Space d) (Z : ℕ → RootedSignedSample b d → ℂ)
    (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1) :
    let μ₀ := zeroObservedLaw b d p rank
    let slot (a : Port d) : PhysicalDart d := .inl (walkCellState 0 (y,a))
    let W a n := normalizedDepartureSlotField (B := B) (D (m n)) L M K slope rank p
      (rates (r n)) (ε (r n)) k (slot a) (Z (r n))
    ∀ (w : Port d → Lp ℂ 2 (τ.prod μ₀)),
      (∀ a (g : Lp ℂ 2 (τ.prod μ₀)), Tendsto (fun n => ∫ v, star (W a n v) * g v ∂τ.prod μ₀)
        atTop (𝓝 (inner ℂ (w a) g))) →
      ∀ (ψ : Space d → ℂ) (hψ : Measurable ψ) (Mψ : ℝ) (hψb : ∀ x, ‖ψ x‖ ≤ Mψ)
        (c : AA j → ℂ) (C : ℝ) (hC : 0 ≤ C) (hc : ∀ i, ‖c i‖ ≤ C),
      (∑ a : Port d, ∫ v, star (w a v) *
        (ψ v.1 * c ((D j).zero (B := B) L M K slope v.2)) ∂τ.prod μ₀) = 0 := by
  intro μ₀ slot W w hw ψ hψ Mψ hψb c C hC hc
  let F a n x := ψ x * star (∑ i, star (c i) * spatialDepartureAtomExpectation (B := B)
    (D j) L M K slope rank p (rates (r n)) (ε (r n)) k (slot a) (Z (r n)) (x,i))
  have htest (a : Port d) := refinedDeparture_tested_limit (B := B) D j forget L M K slope
    hplus hzero rank hr hb p rates ε hε hrate r m hm hnull τ k (slot a) Z hZ hZb
    (w a) (hw a) ψ hψ Mψ hψb c C hC hc
  have hsum := tendsto_finsetSum Finset.univ fun a _ => htest a
  have hF (a : Port d) (n : ℕ) : Integrable (F a n) τ := by
    let Atom (x : Space d) (i : AA j) := spatialDepartureAtomExpectation (B := B)
      (D j) L M K slope rank p (rates (r n)) (ε (r n)) k (slot a) (Z (r n)) (x,i)
    have hA (i : AA j) : Measurable (fun x => Atom x i) :=
      (measurable_spatialDepartureAtomExpectation (B := B) (D j) L M K slope rank p
        (rates (r n)) (ε (r n)) k (slot a) (Z (r n))).comp (measurable_id.prodMk measurable_const)
    have hmeas : Measurable (F a n) := hψ.mul (Complex.continuous_conj.measurable.comp
      (Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (hA i)))
    let E := Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (Mψ * (Fintype.card (AA j) * (C * E))) ?_
    refine Eventually.of_forall fun x => ?_
    change ‖ψ x * star (∑ i, star (c i) * Atom x i)‖ ≤ _
    rw [norm_mul,norm_star]
    refine mul_le_mul (hψb x) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hψb x))
    calc
      _ ≤ ∑ i, ‖star (c i) * Atom x i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : AA j, C * E := Finset.sum_le_sum fun i _ => by
        rw [norm_mul,norm_star]
        exact mul_le_mul (hc i)
          (norm_spatialDepartureAtomExpectation_le (B := B) (D j) L M K slope rank hr hb p
            (rates (r n)) (ε (r n)) (hε (r n)) (hrate (r n)) k (slot a) (Z (r n))
            (hZ (r n)) (hZb (r n)) (x,i)) (norm_nonneg _) hC
      _ = _ := by simp
  have hvanish : Tendsto (fun n => ∑ a : Port d, ∫ x, F a n x ∂τ) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n =>
      (Mψ * ((C * (Fintype.card (WalkCellPort d B) : ℝ)) * ε (r n))) * τ.real univ)
    · apply Eventually.of_forall
      intro n
      rw [← integral_finsetSum _ (fun a _ => hF a n)]
      apply norm_integral_le_of_norm_le_const
      apply Eventually.of_forall
      intro x
      change ‖∑ a : Port d, ψ x * star (∑ i, star (c i) * spatialDepartureAtomExpectation
        (B := B) (D j) L M K slope rank p (rates (r n)) (ε (r n)) k (slot a) (Z (r n)) (x,i))‖ ≤ _
      rw [← Finset.mul_sum, ← star_sum, norm_mul,norm_star]
      exact mul_le_mul (hψb x)
        (norm_spatialDepartureStar_pairing_le (B := B) (D j) L M K slope rank hr hb p (rates (r n))
          (ε (r n)) (hε (r n)) (hrate (r n)) k (Z (r n)) (hZ (r n)) (hZb (r n)) x y port
          (fun i => star (c i)) C hC (fun i => by simpa only [norm_star] using hc i))
        (norm_nonneg _) ((norm_nonneg _).trans (hψb x))
    · have ht : Tendsto (fun n => ε (r n)) atTop (𝓝 0) := hεlim.comp hr'.tendsto_atTop
      have ht' := ((ht.const_mul (C * (Fintype.card (WalkCellPort d B) : ℝ))).const_mul Mψ)
      simpa only [mul_zero,zero_mul] using ht'.mul_const (τ.real univ)
  exact tendsto_nhds_unique hsum hvanish
end LorentzMirror.Homogenization
