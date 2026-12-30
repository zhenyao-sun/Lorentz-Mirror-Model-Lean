import LorentzMirror.Homogenization.RootedWitnessCurrentBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Moments.CutVolume LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- Finite-volume rooted resolvents belong to the actual rooted
square-integrable space even before a uniform bound in box size. -/
theorem rootedFiniteResolventAt_memLp
    (n L K M : ℕ) (slope : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : State d) (i : Fin d) (p : ℝ) (rate : I) :
    MemLp (rootedFiniteResolventAt (B := B) L M K slope rank hr n a i)
      2 (rootedSignedLaw b d p rate) := by
  have h := rootedIncidenceCurrentError_eLpNorm_le_report (B := B) (b := b)
    n (NeZero.pos b) L K M slope rank hr a i 0 (fun _ => 0) (le_refl (0 : ℝ)) p rate
  have hclip (x : ℝ) : clipIncidenceCurrent 0 x = 0 := by
    unfold clipIncidenceCurrent
    simp
  simp only [hclip,sub_zero] at h
  exact h.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))

theorem rootedError_norm_eq_root_meanSquare {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hf : Measurable f) (hi : Integrable (fun x => (f x)^2) μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (∫ x, (f x)^2 ∂μ) ^ (1/2 : ℝ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => sq_nonneg _)]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  apply lintegral_congr
  intro x
  rw [ENNReal.rpow_ofNat,Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

/-- At every fixed positive cut rate, the clipped finite physical
window converges in square mean to its actual infinite window. -/
theorem rootedClippedPolynomialAt_eLpNorm
    (L K M : ℕ) (slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) (a : State d) (i : Fin d)
    (N : ℕ) (coeff : ℕ → ℝ) (clip : ℝ) (hclip : 0 ≤ clip) :
    let P n := clipIncidenceCurrent clip ∘ rootedFinitePolynomialAt (B := B) (b := b)
      L M K slope rank hr n a i N coeff
    let R := clipIncidenceCurrent clip ∘ rootedInfinitePolynomialAt (B := B) (b := b)
      L M K slope rank a i N coeff
    Tendsto (fun n => eLpNorm (P n - R) 2 (rootedSignedLaw b d p rate)) atTop (𝓝 0) := by
  intro P R
  let μ := rootedSignedLaw b d p rate
  let : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw; infer_instance
  have hmP n : Measurable (P n) := (lipschitz_clipIncidenceCurrent clip).continuous.measurable.comp
    (measurable_rootedFinitePolynomialAt (B := B) L M K slope rank hr n a i N coeff)
  have hmR : Measurable R := (lipschitz_clipIncidenceCurrent clip).continuous.measurable.comp
    (measurable_rootedInfinitePolynomialAt (B := B) L M K slope rank a i N coeff)
  have hi n : Integrable (fun z => (P n z - R z)^2) μ := by
    apply Integrable.of_bound ((hmP n).sub hmR |>.pow_const 2).aestronglyMeasurable ((2*clip)^2)
    apply Eventually.of_forall
    intro z
    change ‖(P n z - R z)^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _), ← sq_abs (P n z - R z)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    calc
      _ ≤ |P n z| + |R z| := by simpa [sub_eq_add_neg] using abs_add_le (P n z) (-R z)
      _ ≤ clip + clip := add_le_add (abs_clipIncidenceCurrent_le hclip _) (abs_clipIncidenceCurrent_le hclip _)
      _ = _ := (two_mul _).symm
  have hs := rootedClippedPolynomialAt_meanSquare (B := B)
    L M K slope rank hr hb p rate hpos a i N coeff hclip
  have ht := (ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).tendsto
    (ENNReal.ofReal (0 : ℝ))
  have ht' := ht.comp (ENNReal.tendsto_ofReal hs)
  simp only [ENNReal.ofReal_zero,ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1/2 : ℝ))] at ht'
  exact ht'.congr (fun n => (rootedError_norm_eq_root_meanSquare μ (P n - R)
    ((hmP n).sub hmR) (hi n)).symm)

/-- At a strictly positive rate, uniform arbitrarily small actual
polynomial-window errors give strong (L^2) convergence of the
physical finite resolvents themselves. -/
theorem rootedFiniteResolventAt_tendsto_of_small_windows
    (L K M : ℕ) (slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) (a : State d) (i : Fin d)
    (hwindow : ∀ ε : ℝ≥0∞, 0 < ε → ∃ (N : ℕ) (coeff : ℕ → ℝ) (clip : ℝ), 0 ≤ clip ∧
      ∀ᶠ n in atTop, eLpNorm (fun z => rootedFiniteResolventAt (B := B)
        L M K slope rank hr n a i z - clipIncidenceCurrent clip
          (rootedFinitePolynomialAt (B := B) L M K slope rank hr n a i N coeff z))
        2 (rootedSignedLaw b d p rate) ≤ ε) :
    ∃ j : Lp ℝ 2 (rootedSignedLaw b d p rate),
      Tendsto (fun n => (rootedFiniteResolventAt_memLp (B := B) (b := b) n L K M slope rank hr a i p rate).toLp _)
        atTop (𝓝 j) := by
  let μ := rootedSignedLaw b d p rate
  let : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw; infer_instance
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let J n := rootedFiniteResolventAt (B := B) (b := b) L M K slope rank hr n a i
  have hJ (n : ℕ) : MemLp (J n) 2 μ := rootedFiniteResolventAt_memLp (B := B) (b := b) n L K M slope rank hr a i p rate
  let j n := (hJ n).toLp (J n)
  suffices CauchySeq j by exact cauchySeq_tendsto_of_complete this
  apply (Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm j).mpr
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  let δ := min ε 1 / 4
  have hδ : 0 < δ := ENNReal.div_pos (lt_min hε zero_lt_one).ne' (by norm_num)
  have h4 : δ + δ + (δ + δ) ≤ ε := by
    have hδ' : δ * 4 = min ε 1 := ENNReal.div_mul_cancel (by norm_num) (by norm_num)
    calc
      _ = δ * 4 := by ring
      _ = min ε 1 := hδ'
      _ ≤ ε := min_le_left _ _
  obtain ⟨N, coeff, clip, hclip, hw⟩ := hwindow δ hδ
  let P n := clipIncidenceCurrent clip ∘ rootedFinitePolynomialAt (B := B) (b := b)
    L M K slope rank hr n a i N coeff
  let R := clipIncidenceCurrent clip ∘ rootedInfinitePolynomialAt (B := B) (b := b)
    L M K slope rank a i N coeff
  have hconv := rootedClippedPolynomialAt_eLpNorm (B := B) L K M slope
    rank hr hb p rate hpos a i N coeff clip hclip
  have hnear : ∀ᶠ n in atTop, eLpNorm (J n - R) 2 μ ≤ δ + δ := by
    filter_upwards [hw, ENNReal.tendsto_nhds_zero.mp hconv δ hδ] with n h₁ h₂
    rw [← sub_add_sub_cancel (J n) (P n) R]
    exact (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (add_le_add h₁ h₂)
  have hevent := hnear.prod_mk hnear
  rw [prod_atTop_atTop_eq] at hevent
  filter_upwards [hevent] with pair hp
  rcases pair with ⟨n,m⟩
  have heq := (MemLp.coeFn_toLp (hJ n)).sub (MemLp.coeFn_toLp (hJ m))
  rw [eLpNorm_congr_ae heq, ← sub_sub_sub_cancel_right (J n) (J m) R]
  exact (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
    ((add_le_add hp.1 hp.2).trans h4)

/-- A uniform finite-box approximation budget applies to the actual
positive-rate rooted current and its infinite physical window. -/
theorem rootedResolventAt_window_error
    (L K M : ℕ) (slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) (a : State d) (i : Fin d)
    (N : ℕ) (coeff : ℕ → ℝ) (clip : ℝ) (hclip : 0 ≤ clip) (δ : ℝ≥0∞)
    (J : Lp ℝ 2 (rootedSignedLaw b d p rate))
    (hJ : Tendsto (fun n => (rootedFiniteResolventAt_memLp (B := B) (b := b)
      n L K M slope rank hr a i p rate).toLp _) atTop (𝓝 J))
    (hwindow : ∀ᶠ n in atTop, eLpNorm (fun z => rootedFiniteResolventAt (B := B)
      L M K slope rank hr n a i z - clipIncidenceCurrent clip
        (rootedFinitePolynomialAt (B := B) L M K slope rank hr n a i N coeff z))
      2 (rootedSignedLaw b d p rate) ≤ δ) :
    eLpNorm ((J : _ → ℝ) - clipIncidenceCurrent clip ∘
        rootedInfinitePolynomialAt (B := B) L M K slope rank a i N coeff)
      2 (rootedSignedLaw b d p rate) ≤ δ := by
  let μ := rootedSignedLaw b d p rate
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let F n := rootedFiniteResolventAt (B := B) (b := b) L M K slope rank hr n a i
  let P n := clipIncidenceCurrent clip ∘ rootedFinitePolynomialAt (B := B) (b := b)
    L M K slope rank hr n a i N coeff
  let R := clipIncidenceCurrent clip ∘ rootedInfinitePolynomialAt (B := B) (b := b)
    L M K slope rank a i N coeff
  have hPT := rootedClippedPolynomialAt_eLpNorm (B := B) L K M slope rank hr hb p rate hpos
    a i N coeff clip hclip
  have hFT : Tendsto (fun n => eLpNorm ((J : _ → ℝ) - F n) 2 μ) atTop (𝓝 0) := by
    let f n := (rootedFiniteResolventAt_memLp (B := B) (b := b) n L K M slope rank hr a i p rate).toLp (F n)
    apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' f J).mp hJ).congr
    intro n
    rw [← eLpNorm_neg ((J : _ → ℝ) - F n),neg_sub]
    exact eLpNorm_congr_ae ((MemLp.coeFn_toLp (rootedFiniteResolventAt_memLp
      (B := B) n L K M slope rank hr a i p rate)).sub EventuallyEq.rfl)
  have hlim : Tendsto (fun n => eLpNorm ((J : _ → ℝ) - F n) 2 μ +
      (δ + eLpNorm (P n - R) 2 μ)) atTop (𝓝 δ) := by
    simpa only [zero_add,add_zero] using hFT.add (tendsto_const_nhds.add hPT)
  apply ge_of_tendsto hlim
  filter_upwards [hwindow] with n hn
  change eLpNorm ((J : _ → ℝ) - R) 2 μ ≤ _
  rw [show (J : _ → ℝ) - R = ((J : _ → ℝ) - F n) + ((F n - P n) + (P n - R)) by abel]
  refine (eLpNorm_add_le (by norm_num)).trans (add_le_add le_rfl ?_)
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add hn le_rfl)

/-- All three contributions to the witness window can be made
arbitrarily small simultaneously at a fixed elementary cell size. -/
theorem exists_rootedWindowBudget_le (C A F Y D : ℝ) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ t ε clip : ℝ, 1 ≤ t ∧ 0 < ε ∧ 0 < clip ∧
      (ENNReal.ofReal C * ENNReal.ofReal
        (4 * (A*t^(-(2/15) : ℝ))^2 + 16 * D * ε^2 * F +
          2 * clip^(-(1/8) : ℝ) * Y)) ^ (1/2 : ℝ) ≤ δ := by
  have h1 := tendsto_rpow_neg_atTop (show 0 < (2/15 : ℝ) by norm_num)
  have h2 := tendsto_rpow_neg_atTop (show 0 < (1 : ℝ) by norm_num)
  have h3 := tendsto_rpow_neg_atTop (show 0 < (1/8 : ℝ) by norm_num)
  have hA : Tendsto (fun t : ℝ => 4*(A*t^(-(2/15):ℝ))^2) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((h1.const_mul A).pow 2).const_mul (4 : ℝ)
  have hF : Tendsto (fun t : ℝ => 16*D*(t^(-(1:ℝ)))^2*F) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul,zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((h2.pow 2).const_mul (16*D)).mul_const F
  have hY : Tendsto (fun t : ℝ => 2*t^(-(1/8:ℝ))*Y) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (h3.const_mul (2 : ℝ)).mul_const Y
  have h := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal ((hA.add hF).add hY))
    (Or.inr (ENNReal.ofReal_ne_top : ENNReal.ofReal C ≠ ∞))
  have hd := (ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).tendsto
    (ENNReal.ofReal C * ENNReal.ofReal ((0:ℝ)+0+0))
  have hbudget := hd.comp h
  simp only [add_zero,ENNReal.ofReal_zero,mul_zero,
    ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1/2 : ℝ))] at hbudget
  obtain ⟨t,ht,hw⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (ENNReal.tendsto_nhds_zero.mp hbudget δ hδ)).exists
  exact ⟨t,t^(-(1:ℝ)),t,ht,Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) _,
    zero_lt_one.trans_le ht,hw⟩

/-- Strong convergence of the actual finite resolvents at a fixed
positive cut rate under the original uniform witness estimate. -/
theorem rootedFiniteResolventAt_tendsto_of_fullBoxWitness
    (n B b : ℕ) [NeZero B] [NeZero b] (p : ℝ) (hp : 0 < density p)
    (hB : 6 ≤ B) (hb : 16 * (3^(n+3) + 2) ≤ b)
    (L K M N : ℕ) (hbudget : 2*(n+3)*N + (2*(M+1))*K ≤ B/3+1)
    (slope c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c + Real.log ((((3*b)^(n+3)+1)^(3^(n+3)) : ℕ) : ℝ) ≤
      (flagLowerMass (n+3) p).toReal * N)
    (hK : K < B) (hs : 2 * ((n+3 : ℕ) : ℝ) < slope)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (rate : I) (hpos : 0 < (rate : ℝ)) (a : State (n+3)) (i : Fin (n+3))
    (hwitness : ∀ top, FullBoxWitnessBound (d := n+3)
      (fun _ => -((B*b^top/2 : ℕ) : ℤ)) B b top p L K M slope
      (ENNReal.ofReal (Real.exp (-κ)))) :
    let face := B^((n+3)-1) - 2 * (K * B^((n+3)-2))
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let Q : ℝ := 8 * (L : ℝ) + 128 * ((n+3 : ℕ) : ℝ)^2 * L * (L+1)^2 / slope^2
    let C : ℝ := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2
    η < 1 → 0 < face → 16 * C * (10 * Q + 20) ≤ face →
    ∃ j : Lp ℝ 2 (rootedSignedLaw b (n+3) p rate),
      Tendsto (fun top => (rootedFiniteResolventAt_memLp (B := B) (b := b) top L K M slope rank hr a i p rate).toLp _)
        atTop (𝓝 j) := by
  intro face η Q C hη hface hcoercive
  obtain ⟨A,F,Y,_,_,_,hwindow⟩ := rootedCurrent_window_of_fullBoxWitness n B b p hp hB hb
    L K M N hbudget slope c κ hc hκ hsmall hcost hK hs transverse hne rank hr hη hface hcoercive
  have hb' : 1 < b := by
    have := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))
    omega
  apply rootedFiniteResolventAt_tendsto_of_small_windows (B := B) L K M slope rank hr hb' p rate hpos a i
  intro ε hε
  obtain ⟨t,tol,clip,ht,htol,hclip,hsmall⟩ :=
    exists_rootedWindowBudget_le (2*(B : ℝ)^(n+3)) A F Y ((n+3 : ℕ) : ℝ) hε
  obtain ⟨order,horder⟩ := hwindow t tol clip ht htol hclip
  exact ⟨order,integratedHeatCoeff t,clip,hclip.le,
    Eventually.of_forall fun top => (horder top rate a i (hwitness top)).trans hsmall⟩

/-- The actual finite coordinate forcing is square integrable on
the rooted law at every finite height. -/
theorem rootedFiniteForcingAt_memLp
    (top L K M : ℕ) (slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (x : Site d) (i : Fin d) (p : ℝ) (rate : I) :
    MemLp (rootedFiniteForcingAt (B := B) L M K slope rank hr top x i)
      2 (rootedSignedLaw b d p rate) := by
  have he : rootedFiniteForcingAt (B := B) L M K slope rank hr top x i =
      -(∑ a : Port d, rootedFiniteResolventAt (B := B) (b := b) L M K slope rank hr top (x,a) i) := by
    funext z
    simpa only [Pi.neg_apply,Finset.sum_apply] using
      (rootedFiniteResolvent_divergence (B := B) L M K slope rank hr top x i z).symm
  rw [he]
  exact (memLp_finsetSum' Finset.univ fun a _ =>
    rootedFiniteResolventAt_memLp (B := B) (b := b) top L K M slope rank hr (x,a) i p rate).neg

/-- Strong limits of the named outward currents also determine the
strong limit of the exact finite physical divergence source. -/
theorem rootedFiniteForcingAt_tendsto_of_current
    (L K M : ℕ) (slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (x : Site d) (i : Fin d) (p : ℝ) (rate : I)
    (J : Port d → Lp ℝ 2 (rootedSignedLaw b d p rate))
    (hJ : ∀ a, Tendsto (fun top =>
      (rootedFiniteResolventAt_memLp (B := B) (b := b) top L K M slope rank hr (x,a) i p rate).toLp _)
      atTop (𝓝 (J a))) :
    Tendsto (fun top => (rootedFiniteForcingAt_memLp (B := B) (b := b) top L K M slope rank hr x i p rate).toLp _)
      atTop (𝓝 (-(∑ a, J a))) := by
  let μ := rootedSignedLaw b d p rate
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let Jn (top : ℕ) (a : Port d) := (rootedFiniteResolventAt_memLp (B := B) (b := b)
    top L K M slope rank hr (x,a) i p rate).toLp _
  let Fn (top : ℕ) := (rootedFiniteForcingAt_memLp (B := B) (b := b)
    top L K M slope rank hr x i p rate).toLp _
  have eq (top : ℕ) : -(∑ a, Jn top a) = Fn top := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_neg (∑ a, Jn top a),Lp.coeFn_fun_finsetSum Finset.univ (Jn top),
      ae_all_iff.mpr (fun a : Port d => MemLp.coeFn_toLp (rootedFiniteResolventAt_memLp (B := B) (b := b)
        top L K M slope rank hr (x,a) i p rate)),
      MemLp.coeFn_toLp (rootedFiniteForcingAt_memLp (B := B) (b := b) top L K M slope rank hr x i p rate)]
      with z hn hs hj hf
    calc
      _ = -(∑ a, Jn top a z) := hn.trans (congrArg Neg.neg hs)
      _ = -(∑ a : Port d, rootedFiniteResolventAt (B := B) L M K slope rank hr top (x,a) i z) :=
        congrArg Neg.neg (Finset.sum_congr rfl (fun a _ => hj a))
      _ = _ := (rootedFiniteResolvent_divergence (B := B) L M K slope rank hr top x i z).trans hf.symm
  exact ((tendsto_finsetSum Finset.univ (fun a _ => hJ a)).neg).congr eq

end LorentzMirror.Homogenization
