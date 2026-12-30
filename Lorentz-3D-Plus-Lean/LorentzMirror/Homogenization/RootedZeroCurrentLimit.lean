import LorentzMirror.Homogenization.RootedZeroCurrentLaw
import LorentzMirror.Homogenization.RootedCurrentConvergence

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention
open scoped unitInterval

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The pairwise (L^2) distance between two actual clipped finite
windows converges to the distance on the joint uncut path law. -/
theorem rootedZeroWindow_dist_tendsto
    (L K M : ℕ) (slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (hmiss : ∀ a : State d,
      ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
        (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (a : State d) (i : Fin d) (order : Bool → ℕ) (coeff : Bool → ℕ → ℝ)
    (clip : Bool → ℝ) (hclip : ∀ j, 0 ≤ clip j) :
    let F (n : ℕ) (j : Bool) := clipIncidenceCurrent (clip j) ∘
      rootedFinitePolynomialAt (B := B) (b := b) L M K slope rank hr n a i (order j) (coeff j)
    let G (j : Bool) := clipIncidenceCurrent (clip j) ∘
      rootedZeroPolynomialAt (B := B) (b := b) L M K slope rank a i (order j) (coeff j)
    Tendsto (fun n => eLpNorm (F n false - F n true) 2 (rootedSignedLaw b d p 0)) atTop
      (𝓝 (eLpNorm (G false - G true) 2 (rootedZeroSignedLaw b d p))) := by
  intro F G
  let μ := rootedSignedLaw b d p 0
  let ν := rootedZeroSignedLaw b d p
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν rootedZeroSignedLaw; infer_instance
  let test (u : Bool → ℝ) :=
    (clipIncidenceCurrent (clip false) (u false) - clipIncidenceCurrent (clip true) (u true))^2
  have hc (j : Bool) := (lipschitz_clipIncidenceCurrent (clip j)).continuous.measurable
  have ht : Measurable test :=
    (((hc false).comp (measurable_pi_apply false)).sub
      ((hc true).comp (measurable_pi_apply true))).pow_const _
  have hbound (u : Bool → ℝ) : ‖test u‖ ≤ (clip false + clip true)^2 := by
    rw [Real.norm_eq_abs]
    unfold test
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    calc
      _ ≤ |clipIncidenceCurrent (clip false) (u false)| + |clipIncidenceCurrent (clip true) (u true)| := by
        simpa only [sub_eq_add_neg,abs_neg] using
          abs_add_le (clipIncidenceCurrent (clip false) (u false)) (-clipIncidenceCurrent (clip true) (u true))
      _ ≤ _ := add_le_add (abs_clipIncidenceCurrent_le (hclip _) _) (abs_clipIncidenceCurrent_le (hclip _) _)
  have hf n j : Measurable (F n j) := (hc j).comp
    (measurable_rootedFinitePolynomialAt (B := B) (b := b) L M K slope rank hr n a i (order j) (coeff j))
  have hg j : Measurable (G j) := (hc j).comp
    (measurable_rootedZeroPolynomialAt (B := B) (b := b) L M K slope rank hr a i (order j) (coeff j))
  have hFi n : Integrable (fun z => ((F n false - F n true) z)^2) μ :=
    Integrable.of_bound (((hf n false).sub (hf n true)).pow_const 2).aestronglyMeasurable _
      (Eventually.of_forall fun z => hbound (fun j =>
        rootedFinitePolynomialAt (B := B) (b := b) L M K slope rank hr n a i (order j) (coeff j) z))
  have hGi : Integrable (fun z => ((G false - G true) z)^2) ν :=
    Integrable.of_bound (((hg false).sub (hg true)).pow_const 2).aestronglyMeasurable _
      (Eventually.of_forall fun z => hbound (fun j =>
        rootedZeroPolynomialAt (B := B) (b := b) L M K slope rank a i (order j) (coeff j) z))
  have h := rootedZeroWindows_integral_tendsto (B := B) L M K slope rank hr hb p hmiss
    (fun _ : Bool => a) (fun _ => i) order coeff test ht _ hbound
  change Tendsto (fun n => ∫ z, ((F n false - F n true) z)^2 ∂μ) atTop
    (𝓝 (∫ z, ((G false - G true) z)^2 ∂ν)) at h
  have ht' := (ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).tendsto
    (ENNReal.ofReal (∫ z, ((G false - G true) z)^2 ∂ν))
  have hh := ht'.comp (ENNReal.tendsto_ofReal h)
  rw [rootedError_norm_eq_root_meanSquare ν _ ((hg false).sub (hg true)) hGi]
  exact hh.congr (fun n => (rootedError_norm_eq_root_meanSquare μ _ ((hf n false).sub (hf n true)) (hFi n)).symm)

/-- The zero-cut local polynomial approximants define the actual
square-integrable zero-cut coordinate current. -/
theorem rootedZeroCurrent_exists
    (L K M : ℕ) (slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (hmiss : ∀ a : State d,
      ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
        (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (a : State d) (i : Fin d) (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ)
    (clip : ℕ → ℝ) (hclip : ∀ j, 0 ≤ clip j)
    (error : ℕ → ℝ≥0∞) (herror : Tendsto error atTop (𝓝 0))
    (hwindow : ∀ j, ∀ᶠ n in atTop,
      eLpNorm (fun z => rootedFiniteResolventAt (B := B) L M K slope rank hr n a i z -
        clipIncidenceCurrent (clip j)
          (rootedFinitePolynomialAt (B := B) (b := b) L M K slope rank hr n a i (order j) (coeff j) z))
        2 (rootedSignedLaw b d p 0) ≤ error j) :
    ∃ J : Lp ℝ 2 (rootedZeroSignedLaw b d p),
      Tendsto (fun j => eLpNorm ((clipIncidenceCurrent (clip j) ∘
        rootedZeroPolynomialAt (B := B) (b := b) L M K slope rank a i (order j) (coeff j)) - (J : _ → ℝ))
        2 (rootedZeroSignedLaw b d p)) atTop (𝓝 0) := by
  let μ := rootedSignedLaw b d p 0
  let ν := rootedZeroSignedLaw b d p
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν rootedZeroSignedLaw; infer_instance
  let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let F n j := clipIncidenceCurrent (clip j) ∘
    rootedFinitePolynomialAt (B := B) (b := b) L M K slope rank hr n a i (order j) (coeff j)
  let G j := clipIncidenceCurrent (clip j) ∘
    rootedZeroPolynomialAt (B := B) (b := b) L M K slope rank a i (order j) (coeff j)
  let R n := rootedFiniteResolventAt (B := B) (b := b) L M K slope rank hr n a i
  have hm j : Measurable (G j) := (lipschitz_clipIncidenceCurrent (clip j)).continuous.measurable.comp
    (measurable_rootedZeroPolynomialAt (B := B) (b := b) L M K slope rank hr a i (order j) (coeff j))
  have hLp j : MemLp (G j) 2 ν := MemLp.of_bound (hm j).aestronglyMeasurable (clip j)
    (Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs,G,Function.comp_apply] using abs_clipIncidenceCurrent_le (hclip j)
        (rootedZeroPolynomialAt (B := B) (b := b) L M K slope rank a i (order j) (coeff j) z))
  have hpair (j l : ℕ) : eLpNorm (G j - G l) 2 ν ≤ error j + error l := by
    let ix (k : Bool) := if k then l else j
    have hg := rootedZeroWindow_dist_tendsto (B := B) L K M slope rank hr hb p hmiss a i
       (order ∘ ix) (coeff ∘ ix) (clip ∘ ix) (fun b => hclip (ix b))
    change Tendsto (fun n => eLpNorm (F n j - F n l) 2 μ) atTop
       (𝓝 (eLpNorm (G j - G l) 2 ν)) at hg
    apply le_of_tendsto hg
    filter_upwards [hwindow j,hwindow l] with n hj hl
    change eLpNorm (R n - F n j) 2 μ ≤ error j at hj
    change eLpNorm (R n - F n l) 2 μ ≤ error l at hl
    rw [show F n j - F n l = (R n - F n l) - (R n - F n j) by abel,add_comm]
    exact (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (add_le_add hl hj)
  let g j : Lp ℝ 2 ν := (hLp j).toLp (G j)
  have hcmp (j l : ℕ) :
      eLpNorm ((g j : _ → ℝ) - (g l : _ → ℝ)) 2 ν ≤ error j + error l := by
    rw [eLpNorm_congr_ae ((MemLp.coeFn_toLp (hLp j)).sub (MemLp.coeFn_toLp (hLp l)))]
    exact hpair j l
  have hC : CauchySeq g := by
    apply (Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm g).mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun pair => hcmp pair.1 pair.2)
    rw [← prod_atTop_atTop_eq]
    simpa only [Function.comp_apply,add_zero] using
      (herror.comp tendsto_fst).add (herror.comp tendsto_snd)
  obtain ⟨j,hj⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨j,((Lp.tendsto_Lp_iff_tendsto_eLpNorm' g j).mp hj).congr fun k => ?_⟩
  exact eLpNorm_congr_ae ((MemLp.coeFn_toLp (hLp k)).sub EventuallyEq.rfl)

/-- At the same physical scales as the positive-rate currents, the
uniform report estimates and the joint zero-cut sign law determine
a square-integrable current of the original uncut network. -/
theorem rootedZeroCurrent_windows_of_fullBoxWitness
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
    (hwitness : ∀ top, FullBoxWitnessBound (d := n+3)
      (fun _ => -((B*b^top/2 : ℕ) : ℤ)) B b top p L K M slope
      (ENNReal.ofReal (Real.exp (-κ)))) :
    let face := B^((n+3)-1) - 2 * (K * B^((n+3)-2))
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let Q : ℝ := 8 * (L : ℝ) + 128 * ((n+3 : ℕ) : ℝ)^2 * L * (L+1)^2 / slope^2
    let C : ℝ := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2
    η < 1 → 0 < face → 16 * C * (10 * Q + 20) ≤ face →
    ∃ (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ) (δ : ℕ → ℝ≥0∞),
      (∀ j, 0 ≤ clip j) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ (rate : I) (a : State (n+3)) (i : Fin (n+3)) j, ∀ᶠ top in atTop,
        eLpNorm (fun z => rootedFiniteResolventAt (B := B) L M K slope rank hr top a i z -
          clipIncidenceCurrent (clip j) (rootedFinitePolynomialAt (B := B) (b := b)
            L M K slope rank hr top a i (order j) (coeff j) z))
          2 (rootedSignedLaw b (n+3) p rate) ≤ δ j := by
  intro face η Q C hη hface hcoercive
  obtain ⟨A,F,Y,_,_,_,hwindow⟩ := rootedCurrent_window_of_fullBoxWitness n B b p hp hB hb
    L K M N hbudget slope c κ hc hκ hsmall hcost hK hs transverse hne rank hr hη hface hcoercive
  let δ (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / ((k : ℝ)+1))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [δ,one_div,ENNReal.ofReal_zero,Pi.inv_apply] using
      ENNReal.tendsto_ofReal h.inv_tendsto_atTop
  have hchoose (k : ℕ) : ∃ (m : ℕ) (f : ℕ → ℝ) (R : ℝ), 0 ≤ R ∧
      ∀ (rate : I) (a : State (n+3)) (i : Fin (n+3)), ∀ᶠ top in atTop, eLpNorm (fun z => rootedFiniteResolventAt (B := B)
        L M K slope rank hr top a i z -
          clipIncidenceCurrent R (rootedFinitePolynomialAt (B := B) (b := b) L M K slope rank hr top a i m f z))
        2 (rootedSignedLaw b (n+3) p rate) ≤ δ k := by
    have hdpos : 0 < δ k := ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨t,tol,R,ht,htol,hR,ha⟩ :=
      exists_rootedWindowBudget_le (2*(B : ℝ)^(n+3)) A F Y ((n+3 : ℕ) : ℝ) hdpos
    obtain ⟨order,horder⟩ := hwindow t tol R ht htol hR
    exact ⟨order,integratedHeatCoeff t,R,hR.le,
      fun rate a i => Eventually.of_forall fun top => (horder top rate a i (hwitness top)).trans ha⟩
  choose order coeff clip hclip he using hchoose
  exact ⟨order,coeff,clip,δ,hclip,hδ,fun rate a i j => he j rate a i⟩

theorem rootedZeroCurrent_exists_of_fullBoxWitness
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
    (a : State (n+3)) (i : Fin (n+3))
    (hwitness : ∀ top, FullBoxWitnessBound (d := n+3)
      (fun _ => -((B*b^top/2 : ℕ) : ℤ)) B b top p L K M slope
      (ENNReal.ofReal (Real.exp (-κ)))) :
    let face := B^((n+3)-1) - 2 * (K * B^((n+3)-2))
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let Q : ℝ := 8 * (L : ℝ) + 128 * ((n+3 : ℕ) : ℝ)^2 * L * (L+1)^2 / slope^2
    let C : ℝ := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2
    η < 1 → 0 < face → 16 * C * (10 * Q + 20) ≤ face →
    ∃ (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ)
      (J : Lp ℝ 2 (rootedZeroSignedLaw b (n+3) p)),
        (∀ j, 0 ≤ clip j) ∧
        Tendsto (fun j => eLpNorm ((clipIncidenceCurrent (clip j) ∘
          rootedZeroPolynomialAt (B := B) (b := b) L M K slope rank a i (order j) (coeff j)) -
          (J : _ → ℝ)) 2 (rootedZeroSignedLaw b (n+3) p)) atTop (𝓝 0) := by
  intro face η Q C hη hface hcoercive
  obtain ⟨order,coeff,clip,δ,hclip,hδ,hwindow⟩ :=
    rootedZeroCurrent_windows_of_fullBoxWitness n B b p hp hB hb L K M N hbudget slope c κ
      hc hκ hsmall hcost hK hs transverse hne rank hr hwitness hη hface hcoercive
  have hb' : 1 < b := by
    have := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))
    omega
  obtain ⟨J,hJ⟩ := rootedZeroCurrent_exists (B := B) L K M slope rank hr hb' p
    (fun q => rootedZeroCutMiss_measure_zero_of_witness p hp hB hb (by omega)
      transverse hne L K M N hbudget slope c κ hc hκ hsmall hcost hwitness q)
    a i order coeff clip hclip δ hδ (hwindow 0 a i)
  exact ⟨order,coeff,clip,J,hclip,hJ⟩

end LorentzMirror.Homogenization
