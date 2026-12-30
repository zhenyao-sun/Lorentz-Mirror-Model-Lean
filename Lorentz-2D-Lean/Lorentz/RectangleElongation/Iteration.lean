module

public import Lorentz.RectangleElongation.LayoutMean

@[expose] public section

namespace Lorentz.RectangleElongation

open Classical MeasureTheory Lorentz.Geometry Lorentz.LocalCounts Lorentz.Surgery

/-- Each step advances the right gate and adds two physical lattice
units on each transverse side. The guard band is accumulated explicitly. -/
def steppedBox (base : ProjectedBox) (advance : ℝ) (i : ℕ) : ProjectedBox :=
  ⟨base.left,base.right+advance*i,base.bottom-2*i,base.top+2*i⟩

/-- A fixed-width transverse strip is centered in the overlap. The
right arm may be a shortened, translated copy of the seed. -/
noncomputable def elongationStep (base : ProjectedBox) (advance rightWidth transverseWidth span : ℝ)
    (i : ℕ) (hWidth : 0 < transverseWidth) (hSpan : 0 < span)
    (hAdvance : 0 ≤ advance)
    (hRight : rightWidth ≤ base.right-base.left)
    (hMargin : 2*(span+1) ≤ rightWidth-advance-transverseWidth) : Layout := by
  let R := steppedBox base advance (i+1)
  let stop := (steppedBox base advance i).right
  let start := R.right-rightWidth
  let center := (stop+start)/2
  have hAdvance' : R.right = stop+advance := by
    simp [R,stop,steppedBox,Nat.cast_succ, mul_add,add_assoc]
  refine ⟨R,stop,start,center-transverseWidth/2,center+transverseWidth/2,
    (steppedBox base advance i).bottom,(steppedBox base advance i).top,span,?_ ,?_ ,?_ ,?_ ,?_ ,
    hSpan,?_ ,?_⟩
  · have hi : 0 ≤ advance*(i : ℝ) := by positivity
    dsimp [R, start, steppedBox]
    push_cast
    nlinarith only [hi,hRight,hAdvance]
  · linarith only [hAdvance',hAdvance]
  · linarith only [hWidth]
  · dsimp [center,start]
    linarith only [hMargin,hAdvance']
  · dsimp [center,start]
    linarith only [hMargin,hAdvance']
  · simp [R,steppedBox,Nat.cast_succ]
    linarith
  · simp [R,steppedBox,Nat.cast_succ]
    linarith

theorem elongationStep_leftSeed (base : ProjectedBox) (advance w t r : ℝ) (i : ℕ)
    (ht : 0 < t) (hr : 0 < r) (he : 0 ≤ advance)
    (hw : w ≤ base.right-base.left) (hm : 2*(r+1) ≤ w-advance-t) :
    (elongationStep base advance w t r i ht hr he hw hm).leftSeed = steppedBox base advance i := rfl

/-- A number of steps independent of the lattice scale reaches the
prescribed width, when the step is a fixed positive fraction of that
scale. -/
theorem fixed_steps_reach_width (fraction target : ℝ) (hf : 0 < fraction) (_ht : 0 ≤ target) :
    ∃ N : ℕ, ∀ (scale : ℝ) (base : ProjectedBox),
      0 ≤ scale → base.left ≤ base.right →
      target * scale ≤ (steppedBox base (fraction*scale) N).right - base.left := by
  refine ⟨⌈target/fraction⌉₊,fun scale base hs hbase ↦ ?_⟩
  have hc : target/fraction ≤ (⌈target/fraction⌉₊ : ℝ) := Nat.le_ceil _
  have h := (div_le_iff₀ hf).mp hc
  have hs' := mul_le_mul_of_nonneg_right h hs
  change target * scale ≤ (base.right + fraction*scale*(⌈target/fraction⌉₊ : ℝ)) - base.left
  nlinarith only [hs',hbase]

theorem steppedBox_height (base : ProjectedBox) (advance : ℝ) (N : ℕ) :
    (steppedBox base advance N).top - (steppedBox base advance N).bottom =
      base.top - base.bottom + 4 * N := by
  simp only [steppedBox]
  ring

noncomputable def elongationFactor (d D F : ℝ) : ℝ :=
  min (1/32) (d^2 / (512*F^2*D^2))

theorem elongationFactor_pos {d D F : ℝ} (hd : 0 < d) (hD : 0 < D) (hF : 0 < F) :
    0 < elongationFactor d D F :=
  lt_min (by norm_num) (by positivity)

/-- Convert the checked cubic inequality into a uniform linear factor
when the input crossing count is allowed to decrease between steps. -/
theorem extend_linear_lower {d D F K c : ℝ} {kL kR kV U : ℕ}
    (hK : 0 < K) (hd : 0 < d) (hD : 0 < D) (hF : 0 < F) (hc : 0 ≤ c)
    (hLeft : c*K/8 ≤ kL) (hRight : d*K ≤ kR) (hVertical : d*K ≤ kV)
    (hCap : (U : ℝ)+4 ≤ D*K) :
    (c * elongationFactor d D F) * K ≤
      min ((kL : ℝ)/4) ((kL : ℝ)*kR*kV / (16*F^2*(2*((U : ℝ)+4))^2)) := by
  have hDen : 0 < 16*F^2*(2*((U : ℝ)+4))^2 := by positivity
  have hDen' : 0 < 512*F^2*D^2 := by positivity
  have hDenBound : 16*F^2*(2*((U : ℝ)+4))^2 ≤ 64*F^2*D^2*K^2 := by
    have hsq : ((U : ℝ)+4)^2 ≤ (D*K)^2 := by
      have hp := mul_nonneg (sub_nonneg.mpr hCap)
        (show 0 ≤ D*K+((U : ℝ)+4) by positivity)
      nlinarith only [hp]
    have hp := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 64*F^2 by positivity)
    nlinarith only [hp]
  have hMany : c*K/8*(d*K)*(d*K) ≤ (kL : ℝ)*kR*kV := by
    exact mul_le_mul (mul_le_mul hLeft hRight (by positivity) (by positivity)) hVertical
      (by positivity) (by positivity)
  refine le_min ?_ ?_
  · have he := min_le_left (1/32 : ℝ) (d^2/(512*F^2*D^2))
    have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hc) hK.le
    change c * elongationFactor d D F * K ≤ c*(1/32)*K at hp
    exact hp.trans (by linarith only [hLeft])
  · have he : elongationFactor d D F ≤ d^2/(512*F^2*D^2) := min_le_right _ _
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hc) hK.le) ?_
    apply (le_div_iff₀ hDen).mpr
    calc
      _ ≤ (c*(d^2/(512*F^2*D^2))*K) * (64*F^2*D^2*K^2) :=
        mul_le_mul_of_nonneg_left hDenBound (by positivity)
      _ = c*K/8*(d*K)*(d*K) := by
        field_simp
        ring
      _ ≤ _ := hMany

/-- Rounding a left count down to an integer costs at most a factor of
two above the fixed lower threshold. -/
theorem floor_left_count {c K : ℝ} (h : 8 ≤ c*K) :
    let k : ℕ := ⌊c*K/4⌋₊
    (4*(k : ℝ) ≤ c*K) ∧ (c*K/8 ≤ k) := by
  have hnon : 0 ≤ c*K/4 := by linarith
  have hlo := Nat.floor_le hnon
  have hhi := Nat.lt_floor_add_one (c*K/4)
  exact ⟨by linarith,by linarith⟩

/-- Iterate the proved finite-field rectangle surgery a fixed number of
times. The initial rectangle supplies the first left mean. Subsequent
left means are exactly the outputs of the preceding steps. -/
theorem iterate_rectangle_mean (base : ProjectedBox) (advance w t r : ℝ)
    (ht : 0 < t) (hr : 0 < r) (he : 0 ≤ advance)
    (hw : w ≤ base.right-base.left) (hm : 2*(r+1) ≤ w-advance-t)
    (W : Finset Vertex) (axis : SeedData) (hUnit : axis.1.1^2+axis.1.2^2 = 1)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (N : ℕ) (K c d D M : ℝ)
    (hK : 0 < K) (hc : 0 < c) (hd : 0 < d) (hD : 0 < D)
    (hM : 0 ≤ M) (kR kV U : ℕ) (hU : 2*M ≤ U) (hCap : (U : ℝ)+4 ≤ D*K)
    (hR : d*K ≤ kR) (hV : d*K ≤ kV)
    (hInitial : c*K ≤ ∫ ω, ((crossingStarts (boxCut W axis base)
      (LeftGate axis base) (RightGate axis base) ω).card : ℝ) ∂iidLaw q hq)
    (hScale : 8 ≤ (c * elongationFactor d D (finiteEnergy q).toReal ^ N) * K)
    (hSide : ∀ i < N, let L := elongationStep base advance w t r i ht hr he hw hm
      (2*(kR : ℝ) ≤ ∫ ω, ((L.rightCrossings W axis ω).card : ℝ) ∂iidLaw q hq) ∧
      (2*(kV : ℝ) ≤ ∫ ω, ((L.transverseCrossings W axis ω).card : ℝ) ∂iidLaw q hq) ∧
      (∫ ω, (longCount (boxCut W axis L.whole) Set.univ r ω : ℝ) ∂iidLaw q hq) ≤ M)
    (hBudget : ∀ i < N,
      let k := ⌊(c*elongationFactor d D (finiteEnergy q).toReal^i)*K/4⌋₊
      Real.exp (-(4*(k : ℝ))/1536) + Real.exp (-(2*(kR : ℝ))/1536) +
        Real.exp (-(2*(kV : ℝ))/1536) + Real.exp (-M/192) ≤ 1/4) :
    let R := steppedBox base advance N
    (c * elongationFactor d D (finiteEnergy q).toReal ^ N) * K ≤
      ∫ ω, ((crossingStarts (boxCut W axis R)
        (LeftGate axis R) (RightGate axis R) ω).card : ℝ) ∂iidLaw q hq := by
  let F := (finiteEnergy q).toReal
  let eta := elongationFactor d D F
  have hF : 0 < F := by
    unfold F finiteEnergy
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (le_min
      (sub_nonneg.mpr hq.2.le) (div_nonneg hq.1.le (by norm_num)))]
    exact inv_pos.mpr (lt_min (sub_pos.mpr hq.2) (half_pos hq.1))
  have hEta : 0 < eta := elongationFactor_pos hd hD hF
  have hEta₁ : eta ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let mean (i : ℕ) := ∫ ω, ((crossingStarts (boxCut W axis (steppedBox base advance i))
      (LeftGate axis (steppedBox base advance i)) (RightGate axis (steppedBox base advance i)) ω).card : ℝ)
        ∂iidLaw q hq
  have hp (i : ℕ) (hi : i ≤ N) : (c * eta^i) * K ≤ mean i := by
    induction i with
    | zero =>
      have hz : steppedBox base advance 0 = base := by
        cases base
        simp [steppedBox]
      have hm := congrArg (fun R : ProjectedBox ↦
        ∫ ω, ((crossingStarts (boxCut W axis R) (LeftGate axis R) (RightGate axis R) ω).card : ℝ)
          ∂iidLaw q hq) hz
      change mean 0 = _ at hm
      rw [hm,pow_zero,mul_one]
      exact hInitial
    | succ i ih =>
      have hiN : i < N := hi
      let L := elongationStep base advance w t r i ht hr he hw hm
      let k := ⌊(c*eta^i)*K/4⌋₊
      have hs : 8 ≤ (c*eta^i)*K := by
        have hm := pow_le_pow_of_le_one hEta.le hEta₁ hiN.le
        exact hScale.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hc.le) hK.le)
      obtain ⟨hf₁,hf₂⟩ := floor_left_count hs
      have hfLeft : 4*(k : ℝ) ≤ mean i := hf₁.trans (ih hiN.le)
      obtain ⟨hRMean,hVMean,hLong⟩ := hSide i hiN
      have hLMean : 4*(k : ℝ) ≤
          ∫ ω, ((L.leftCrossings W axis ω).card : ℝ) ∂iidLaw q hq := by
        exact hfLeft
      have hStep := L.iid_mean_step W axis hUnit q hq k kR kV U M hM hU
        hLMean hRMean hVMean hLong (hBudget i hiN)
      have hLower := extend_linear_lower hK hd hD hF
        (show 0 ≤ c*eta^i by positivity) hf₂ hR hV hCap
      have h := hLower.trans hStep
      change (c*eta^i)*eta*K ≤ mean (i+1) at h
      simpa only [pow_succ,mul_assoc] using h
  exact hp N le_rfl


end Lorentz.RectangleElongation
