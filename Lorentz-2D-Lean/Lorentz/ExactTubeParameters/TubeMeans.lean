module

public import Lorentz.ExactTubeParameters.UniformPropagation
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.ExactTubeParameters

open Classical MeasureTheory Lorentz.Geometry Lorentz.RectangleElongation Lorentz.LocalCounts

/-- The seed is taken at a fixed smaller relative scale. Its positive
mean and geometric gap are the only seed extraction inputs. -/
structure TiltedSeedInputAt (q : ℝ) (hq : 0 < q ∧ q < 1) (u : ℕ) (c d maxHeight m α : ℝ) where
  box : ProjectedBox
  radius : ℕ
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  bounded : bound ≤ 100*scale u
  enclosed : 2*bound ≤ radius
  box_bounds : BoxBounds box bound
  height_lower : d*scale u ≤ boxHeight box
  height_upper : boxHeight box ≤ maxHeight*scale u
  gap_lower : d*scale u ≤ boxWidth box-boxHeight box
  mean_lower : c*κ q hq u ≤ boxMean q hq (square 0 radius) (risingAxis m α) box

abbrev TiltedSeedInput (q : ℝ) (hq : 0 < q ∧ q < 1) (u : ℕ) (c d m α : ℝ) :=
  TiltedSeedInputAt q hq u c d (1/100000000) m α

theorem TiltedSeedInputAt.weakenHeight {q : ℝ} {hq : 0 < q ∧ q < 1} {u : ℕ}
    {c d H H' m α : ℝ} (S : TiltedSeedInputAt q hq u c d H m α) (h : H ≤ H') :
    Nonempty (TiltedSeedInputAt q hq u c d H' m α) :=
  ⟨⟨S.box,S.radius,S.bound,S.bound_nonneg,S.bounded,S.enclosed,S.box_bounds,S.height_lower,
    S.height_upper.trans (mul_le_mul_of_nonneg_right h (scale_pos u).le),S.gap_lower,S.mean_lower⟩⟩

/-- The common projected means in the two exact 02i tubes follow from
the same seed and a uniformly fixed iteration. -/
theorem exists_tube_means_at (q : ℝ) (hq : 0 < q ∧ q < 1) (p b : ℕ) (hb : 2 ≤ b)
    (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ (out threshold : ℝ) (radiusFactor : ℕ), 0 < out ∧ 0 < threshold ∧
      ∀ (u : ℕ) (m α : ℝ), b+3 ≤ u → 0 ≤ m → m ≤ 1 → 1/2 ≤ α → α ≤ 1 →
        α^2+(m*α)^2=1 → RegularAt q hq p u → threshold ≤ κ q hq u →
        TiltedSeedInputAt q hq u c d (tubeRatio b/20) m α →
        (out*κ q hq u ≤ boxMean q hq (square 0 (radiusFactor*2^u))
          (risingAxis m α) (risingBox (tubeAt u b) α)) ∧
        (3/5 ≤ m → out*κ q hq u ≤ boxMean q hq (square 0 (radiusFactor*2^u))
          (fallingAxis m α) (fallingBox (tubeAt u b) m α)) := by
  let L := tubeRatio b
  have hL : 0 < L := tubeRatio_pos b
  have hL₁ : L ≤ 1 := tubeRatio_le_one hb
  let δ := min d (L/20)
  have hδ : 0 < δ := lt_min hd (by positivity)
  obtain ⟨out,K0,R,ho,hK0,hR,hProp⟩ :=
    exists_uniform_seed_propagation_at q hq p δ 100 c hδ (by norm_num) hc
  refine ⟨out,K0,R,ho,hK0,?_⟩
  intro u m α hu hm hm₁ hα hα₁ hUnit hReg hLarge S
  have hs : 20 ≤ tubeAt u b := tubeAt_large hu
  have hs₀ : 0 ≤ tubeAt u b := by omega
  have hscale : (tubeAt u b : ℝ) = L*scale u := tubeAt_scale (by omega)
  have hsUpper : (tubeAt u b : ℝ) ≤ scale u := by
    rw [hscale]
    exact mul_le_of_le_one_left (scale_pos u).le hL₁
  have hsu := scale_pos u
  have hδd : δ ≤ d := min_le_left _ _
  have hδ₁ : δ ≤ L/20 := min_le_right _ _
  have hSide (T : ProjectedBox) (hT : TubeBoxSize (tubeAt u b) T) :
      BoxBounds T (100*scale u) ∧ δ*scale u ≤ boxWidth T ∧ boxWidth T ≤ 100*scale u ∧
        δ*scale u ≤ boxHeight T-boxHeight S.box := by
    obtain ⟨hwL,hwR,hH,hB⟩ := hT
    have hδs : δ*scale u ≤ (tubeAt u b : ℝ)/20 := by
      rw [hscale]
      simpa only [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right hδ₁ hsu.le
    have hHeight : boxHeight S.box ≤ (tubeAt u b : ℝ)/20 := by
      rw [hscale]
      simpa only [L,div_mul_eq_mul_div] using S.height_upper
    have hS : 0 ≤ (tubeAt u b : ℝ) := by exact_mod_cast hs₀
    exact ⟨hB.mono (by linarith only [hsUpper]),
      by linarith only [hwL,hδs,hS],by linarith only [hwR,hsUpper],
      by linarith only [hH,hδs,hHeight]⟩
  have hH := (mul_le_mul_of_nonneg_right hδd hsu.le).trans S.height_lower
  have hG := (mul_le_mul_of_nonneg_right hδd hsu.le).trans S.gap_lower
  obtain ⟨hB,hWL,hWR,hTH⟩ := hSide _ (rising_box_size hs₀ hα hα₁)
  refine ⟨hProp u S.radius S.box _ (risingAxis m α) S.bound hReg hLarge hUnit S.bound_nonneg
    S.bounded S.enclosed S.box_bounds hB hH hG hWL hWR hTH S.mean_lower,?_⟩
  intro hSteep
  obtain ⟨hB',hWL',hWR',hTH'⟩ := hSide _ (falling_box_size hs₀ hSteep hm₁ hα hα₁)
  have hUnit' : (fallingAxis m α).1.1^2+(fallingAxis m α).1.2^2=1 := by
    dsimp [fallingAxis]
    nlinarith only [hUnit]
  have hRot : rotateSeed (risingAxis m α) = fallingAxis m α := by
    simp [rotateSeed,risingAxis,fallingAxis,neg_mul]
  have hMean := mean_projected_rotate S.radius (risingAxis m α) S.box q hq
  rw [hRot] at hMean
  have hInput : c*κ q hq u ≤ boxMean q hq (square 0 S.radius) (fallingAxis m α) S.box :=
    S.mean_lower.trans_eq hMean.symm
  exact hProp u S.radius S.box _ (fallingAxis m α) S.bound hReg hLarge hUnit' S.bound_nonneg
    S.bounded S.enclosed S.box_bounds hB' hH hG hWL' hWR' hTH' hInput

theorem exists_tube_means (q : ℝ) (hq : 0 < q ∧ q < 1) (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ (out threshold : ℝ) (radiusFactor : ℕ), 0 < out ∧ 0 < threshold ∧
      ∀ (u : ℕ) (m α : ℝ), 27 ≤ u → 0 ≤ m → m ≤ 1 → 1/2 ≤ α → α ≤ 1 →
        α^2+(m*α)^2=1 → RegularOne (κ q hq) u → threshold ≤ κ q hq u →
        TiltedSeedInput q hq u c d m α →
        (out*κ q hq u ≤ boxMean q hq (square 0 (radiusFactor*2^u))
          (risingAxis m α) (risingBox (tubeS u) α)) ∧
        (3/5 ≤ m → out*κ q hq u ≤ boxMean q hq (square 0 (radiusFactor*2^u))
          (fallingAxis m α) (fallingBox (tubeS u) m α)) := by
  obtain ⟨out,L,R,ho,hL,h⟩ := exists_tube_means_at q hq 1 24 (by decide) c d hc hd
  refine ⟨out,L,R,ho,hL,?_⟩
  intro u m α hu hm hm₁ hα hα₁ hUnit hReg hLarge S
  obtain ⟨S'⟩ := S.weakenHeight (show (1/100000000 : ℝ) ≤ tubeRatio 24/20 by norm_num [tubeRatio,scale])
  exact h u m α (by omega) hm hm₁ hα hα₁ hUnit
    (by simpa only [Nat.cast_one] using regularAt_one_of_regularOne q hq u hReg) hLarge S'

private theorem exp_small {x : ℝ} (h : 16 ≤ x) : Real.exp (-x) ≤ 1/16 := by
  rw [Real.exp_neg,one_div]
  exact inv_anti₀ (by norm_num : 0 < (16 : ℝ)) (by linarith only [h,Real.add_one_le_exp x])

/-- The initial axial box obtained from the exact prolonged supplies.
The two slope cases differ only in the selected top edge. -/
noncomputable def axialTop (s : ℤ) (m : ℝ) : ℤ := if m ≤ 3/5 then 15*s else 11*s

theorem axialTop_bounds {s : ℤ} (hs : 0 ≤ s) (m : ℝ) : 11*s ≤ axialTop s m ∧ axialTop s m ≤ 15*s := by
  unfold axialTop
  split <;> omega

/-- A linear mean in the actual axial rectangle follows from the two
projected means, the checked steep surgery and the dyadic long cap. -/
theorem exists_axial_seed_mean_at (q : ℝ) (hq : 0 < q ∧ q < 1) (p b : ℕ) (hb : 2 ≤ b)
    (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ output threshold : ℝ, 0 < output ∧ 0 < threshold ∧
      ∀ (u : ℕ) (m α : ℝ), b+3 ≤ u → 0 ≤ m → m ≤ 1 → 1/2 ≤ α → α ≤ 1 →
        α^2+(m*α)^2=1 → RegularAt q hq p u → threshold ≤ κ q hq u →
        TiltedSeedInputAt q hq u c d (tubeRatio b/20) m α →
        let s := tubeAt u b
        let top := axialTop s m
        output*κ q hq u ≤ boxMean q hq (axialRectangle 0 (20*s) (-s) top) axialDirection (axialSeedBox s top) := by
  obtain ⟨e,L,R,he,hL,hTube⟩ := exists_tube_means_at q hq p b hb c d hc hd
  let A := 1+(Fintype.card PackingExits.GridIndex : ℝ)*scale (p*b)
  let D := 2*A+5
  let F := (finiteEnergy q).toReal
  let output := min (e/16) (e^2/(512*F*D))
  let threshold := max L (max (24576/e) (3072/A))
  have hA : 0 < A := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (Nat.cast_nonneg _) (scale_pos _).le)
  have hD : 0 < D := by dsimp [D]; linarith
  have hF : 0 < F := by
    dsimp [F]
    unfold finiteEnergy
    have hp := lt_min (sub_pos.mpr hq.2) (half_pos hq.1)
    rw [ENNReal.toReal_inv,ENNReal.toReal_ofReal hp.le]
    exact inv_pos.mpr hp
  have ho : 0 < output := lt_min (by linarith) (by positivity)
  refine ⟨output,threshold,ho,hL.trans_le (le_max_left _ _),?_⟩
  intro u m α hu hm hm₁ hα hα₁ hUnit hReg hLarge S
  let K := κ q hq u
  let T := e*K
  let M := A*K
  let J : ℕ := ⌊T/4⌋₊
  let U : ℕ := ⌈2*M⌉₊
  let s := tubeAt u b
  let w := u-b
  let W := square 0 (R*2^u)
  have hK : 1 ≤ K := one_le_κ q hq u
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hTlarge : 24576 ≤ T := by
    have h := (div_le_iff₀ he).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hLarge))
    simpa only [T,K,mul_comm] using h
  have hMlarge : 3072 ≤ M := by
    have h := (div_le_iff₀ hA).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hLarge))
    simpa only [M,K,mul_comm] using h
  obtain ⟨hJupper,hJlower⟩ := floor_left_count (c := e) (K := K) (by linarith only [hTlarge])
  change 4*(J : ℝ) ≤ T at hJupper
  change T/8 ≤ (J : ℝ) at hJlower
  have hJ : (J : ℝ) ≤ T/2 := by linarith only [hJupper,hTlarge]
  have hExpT := exp_small (show 16 ≤ T/1536 by linarith only [hTlarge])
  have hExpM := exp_small (show 16 ≤ M/192 by linarith only [hMlarge])
  obtain ⟨hUp,hUcap⟩ := regular_cap_rounding hA.le hK
  have hs := tubeAt_large hu
  obtain ⟨hRise,hFall⟩ := hTube u m α hu hm hm₁ hα hα₁ hUnit hReg
    ((le_max_left _ _).trans hLarge) S
  change output*K ≤ boxMean q hq (axialRectangle 0 (20*s) (-s) (axialTop s m))
    axialDirection (axialSeedBox s (axialTop s m))
  by_cases hSlope : m ≤ 3/5
  · rw [axialTop,ite_eq_left hSlope]
    have h := projected_shallow_axial_mean hs hm hSlope hα hα₁ hUnit q hq J T hJ hRise
    rw [neg_div] at h
    have hMass : 1/2 ≤ 1-Real.exp (-(T/1536)) := by linarith only [hExpT]
    have hh := mul_le_mul hJlower hMass (by norm_num) (by positivity)
    have hout := mul_le_mul_of_nonneg_right (show output ≤ e/16 from min_le_left _ _) hKp.le
    have hh' : e/16*K ≤ (J : ℝ)*(1-Real.exp (-(T/1536))) := by
      convert hh using 1
      dsimp [T]
      ring
    exact hout.trans (hh'.trans h)
  · rw [axialTop,ite_eq_right hSlope]
    have hReg' := hReg w (Nat.sub_le _ _)
    rw [show u-w = b by dsimp [w]; omega,← Nat.cast_mul,Real.rpow_natCast] at hReg'
    have hCap : (Fintype.card PackingExits.GridIndex : ℝ)*κ q hq w ≤ M := by
      refine (mul_le_mul_of_nonneg_left hReg' (Nat.cast_nonneg _)).trans ?_
      dsimp [M,A,K,scale]
      nlinarith only [hKp]
    have h := projected_steep_axial_mean w (le_of_lt (lt_of_not_ge hSlope)) hm₁ hα hα₁ hUnit
      q hq J U T M hCap hUp hJ hs hRise (hFall (le_of_lt (lt_of_not_ge hSlope)))
    simp only [neg_div] at h
    have hMass : 1/2 ≤ 1-2*Real.exp (-(T/1536))-Real.exp (-(M/192)) := by
      linarith only [hExpT,hExpM]
    have hSq := pow_le_pow_left₀ (show 0 ≤ T/8 by dsimp [T]; positivity) hJlower 2
    have hNumer := mul_le_mul hSq hMass (by norm_num) (sq_nonneg (J : ℝ))
    have hUpper : (U : ℝ)+2 ≤ D*K := by
      change (U : ℝ)+4 ≤ D*K at hUcap
      linarith only [hUcap]
    let X := boxMean q hq (axialRectangle 0 (20*s) (-s) (11*s)) axialDirection (axialSeedBox s (11*s))
    have hX : 0 ≤ X := integral_nonneg fun _ ↦ Nat.cast_nonneg _
    have h' : (e^2*K^2)/128 ≤ 4*F*((U : ℝ)+2)*X := by
      have h'' := hNumer.trans h
      change _ ≤ 4*F*((U : ℝ)+2)*X at h''
      convert h'' using 1
      dsimp [T]
      ring
    have h'' := h'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hUpper (by positivity : 0 ≤ 4*F)) hX)
    have hh : e^2/(512*F*D)*K ≤ X := by
      apply (le_of_mul_le_mul_left ?_ (show 0 < 4*F*(D*K) by positivity))
      calc
        4*F*(D*K)*(e^2/(512*F*D)*K) = e^2*K^2/128 := by field_simp; ring
        _ ≤ 4*F*(D*K)*X := h''
    exact (mul_le_mul_of_nonneg_right (show output ≤ e^2/(512*F*D) from min_le_right _ _) hKp.le).trans hh

/-- The original regular-scale interface is the specialization at the
fixed crossbar deficit and exponent one. -/
theorem exists_axial_seed_mean (q : ℝ) (hq : 0 < q ∧ q < 1) (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ output threshold : ℝ, 0 < output ∧ 0 < threshold ∧
      ∀ (u : ℕ) (m α : ℝ), 27 ≤ u → 0 ≤ m → m ≤ 1 → 1/2 ≤ α → α ≤ 1 →
        α^2+(m*α)^2=1 → RegularOne (κ q hq) u → threshold ≤ κ q hq u →
        TiltedSeedInput q hq u c d m α →
        let s := tubeS u
        let top := axialTop s m
        output*κ q hq u ≤ boxMean q hq (axialRectangle 0 (20*s) (-s) top) axialDirection (axialSeedBox s top) := by
  obtain ⟨out,L,ho,hL,h⟩ := exists_axial_seed_mean_at q hq 1 24 (by decide) c d hc hd
  refine ⟨out,L,ho,hL,?_⟩
  intro u m α hu hm hm₁ hα hα₁ hUnit hReg hLarge S
  obtain ⟨S'⟩ := S.weakenHeight (show (1/100000000 : ℝ) ≤ tubeRatio 24/20 by norm_num [tubeRatio,scale])
  exact h u m α (by omega) hm hm₁ hα hα₁ hUnit
    (by simpa only [Nat.cast_one] using regularAt_one_of_regularOne q hq u hReg) hLarge S'

end Lorentz.ExactTubeParameters
