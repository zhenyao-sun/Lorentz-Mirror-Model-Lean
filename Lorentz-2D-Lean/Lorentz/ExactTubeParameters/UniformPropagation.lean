module

public import Lorentz.ExactTubeParameters.Ambient
public import Lorentz.ExactTubeParameters.ScaleBounds
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.ExactTubeParameters

open Classical MeasureTheory Lorentz.Geometry Lorentz.RectangleElongation Lorentz.LocalCounts
  Lorentz.ForwardPacking Lorentz.PackingExits

noncomputable def boxMean (q : ℝ) (hq : 0 < q ∧ q < 1) (W : Finset Vertex)
    (axis : SeedData) (R : ProjectedBox) : ℝ :=
  ∫ ω, ((crossingStarts (boxCut W axis R) (LeftGate axis R) (RightGate axis R) ω).card : ℝ) ∂iidLaw q hq

theorem boxMean_congr_window (q : ℝ) (hq : 0 < q ∧ q < 1) (W V : Finset Vertex)
    (axis : SeedData) (R : ProjectedBox) (h : boxCut W axis R = boxCut V axis R) :
    boxMean q hq W axis R = boxMean q hq V axis R := by
  unfold boxMean
  exact integral_congr_ae (ae_of_all _ fun ω ↦
    congrArg (fun n : ℕ ↦ (n : ℝ)) (projected_count_congr_ambient h ω))

/-- A proportional seed gap and target height margin yield uniform bounds
at all large regular scales. All layout, rounding, ambient, and long-count
requirements are discharged by the common parameters. -/
theorem exists_uniform_seed_propagation_at
    (q : ℝ) (hq : 0 < q ∧ q < 1) (exponent : ℕ) (δ C c : ℝ)
    (hδ : 0 < δ) (hC : 0 < C) (hc : 0 < c) :
    ∃ (output threshold : ℝ) (radiusFactor : ℕ), 0 < output ∧ 0 < threshold ∧ 0 < radiusFactor ∧
      ∀ (u sourceRadius : ℕ) (S T : ProjectedBox) (axis : SeedData) (sourceBound : ℝ),
        RegularAt q hq exponent u → threshold ≤ κ q hq u →
        axis.1.1^2+axis.1.2^2=1 →
        0 ≤ sourceBound → sourceBound ≤ C*scale u → 2*sourceBound ≤ sourceRadius →
        BoxBounds S sourceBound → BoxBounds T (C*scale u) →
        δ*scale u ≤ boxHeight S → δ*scale u ≤ boxWidth S-boxHeight S →
        δ*scale u ≤ boxWidth T → boxWidth T ≤ C*scale u →
        δ*scale u ≤ boxHeight T-boxHeight S →
        c*κ q hq u ≤ boxMean q hq (square 0 sourceRadius) axis S →
        output*κ q hq u ≤ boxMean q hq (square 0 (radiusFactor*2^u)) axis T := by
  obtain ⟨N,hN⟩ := fixed_steps_reach_placed_target δ C hδ
  obtain ⟨b,hb⟩ := exists_fixed_span_deficit δ hδ
  let big := 10*((N : ℝ)+2)*(C+1)
  let R : ℕ := ⌈6*big⌉₊
  let B : ℕ := R*2^b
  let A := ((Fintype.card (DyadicGrid B) : ℕ) : ℝ)*scale (exponent*b)
  let η := elongationFactor (c/8) (2*A+5) (finiteEnergy q).toReal
  let output := c*η^N
  have hBig : 0 < big := by dsimp [big]; positivity
  have hBigC : C ≤ big := by
    have h := mul_nonneg (Nat.cast_nonneg N) (show 0 ≤ C+1 by positivity)
    dsimp [big]
    nlinarith only [h,hC]
  have hR : 6*big ≤ (R : ℝ) := Nat.le_ceil _
  have hRp : 0 < R := Nat.cast_pos.mp ((mul_pos (by norm_num) hBig).trans_le hR)
  have hBp : 0 < B := by dsimp [B]; positivity
  have hFin : Nonempty (DyadicGrid B) :=
    ⟨(⟨0,by omega⟩,⟨0,by omega⟩)⟩
  have hA : 0 < A := mul_pos (by exact_mod_cast Fintype.card_pos) (scale_pos _)
  have hFE : 0 < (finiteEnergy q).toReal := by
    have hp := lt_min (sub_pos.mpr hq.2) (half_pos hq.1)
    unfold finiteEnergy
    rw [ENNReal.toReal_inv,ENNReal.toReal_ofReal hp.le]
    exact inv_pos.mpr hp
  have hη : 0 < η := elongationFactor_pos (by linarith) (by linarith) hFE
  have hout : 0 < output := mul_pos hc (pow_pos hη _)
  obtain ⟨n0,hn0⟩ := pow_unbounded_of_one_lt ((24+4*(N : ℝ))/δ)
    (by norm_num : (1 : ℝ) < 2)
  let n := max n0 b
  let K0 := 723*(1+(smallPackingCap : ℝ))*scale n+1
  let threshold := max K0 (max (49152/output) (max (98304/c) (3072/A)))
  have hK0 : 0 < K0 := by
    have hp := scale_pos n
    dsimp [K0]
    positivity
  refine ⟨output,threshold,R,hout,hK0.trans_le (le_max_left _ _),hRp,?_⟩
  intro u sourceRadius S T axis sourceBound hReg hThreshold hUnit hSB hSBC hr hS hT
    hH hGap hTW hTW' hTH hInitial
  have hn : n ≤ u := fine_index_of_kappa q hq u n ((le_max_left _ _).trans hThreshold)
  have hbu : b ≤ u := (le_max_right _ _).trans hn
  have h0u : n0 ≤ u := (le_max_left _ _).trans hn
  have hScale := scale_one_le u
  have hs := scale_pos u
  have hFine : 24+4*(N : ℝ) ≤ δ*scale u := by
    have hf := (div_lt_iff₀ hδ).mp hn0
    have hp : scale n0 ≤ scale u := pow_le_pow_right₀ (by norm_num) h0u
    exact (le_of_lt (by simpa [scale,mul_comm] using hf)).trans (mul_le_mul_of_nonneg_left hp hδ.le)
  have hTall : 1 < boxHeight S := by linarith only [hFine,hH,show 0 ≤ (N : ℝ) from Nat.cast_nonneg N]
  have hGapFine : 20+4*(N : ℝ) ≤ boxWidth S-boxHeight S := by linarith only [hFine,hGap]
  have hSwidth : S.left ≤ S.right := by
    dsimp [boxWidth,boxHeight] at hH hGap
    linarith only [hH,hGap,mul_pos hδ hs]
  have hTwidth : T.left+1 < T.right := by unfold boxWidth at hTW; linarith only [hTW,hFine,show 0 ≤ (N : ℝ) from Nat.cast_nonneg N]
  have hFitW := hN (scale u) S T hScale hSwidth hGap hTW'
  have hFitH : S.top-S.bottom+4+4*(N : ℝ)+4 ≤ T.top-T.bottom := by
    unfold boxHeight at hTH
    linarith only [hTH,hFine]
  let radius : ℕ := R*2^u
  let H := C*scale u
  let J := big*scale u
  have hJ : 0 ≤ J := mul_nonneg hBig.le hs.le
  have hHJ : H ≤ J := mul_le_mul_of_nonneg_right hBigC hs.le
  have hRad : 6*J ≤ (radius : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hR hs.le
    simpa only [radius,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,J,scale,mul_assoc] using h
  have hRadCut : 2*sourceBound ≤ (radius : ℝ) := by linarith only [hRad,hHJ,hSBC,hJ]
  have hInitial' : c*κ q hq u ≤ boxMean q hq (square 0 radius) axis S :=
    hInitial.trans_eq (boxMean_congr_window q hq _ _ axis S (boxCut_square_eq hUnit hS hSB hr hRadCut))
  have hSpan : 4*((2^(u-b) : ℕ) : ℝ) ≤ ((S.right-S.left)-(S.top-S.bottom))/8 := by
    have h := hb u hbu
    have hh := h.trans (div_le_div_of_nonneg_right hGap (by norm_num : 0 ≤ (8 : ℝ)))
    simpa only [boxWidth,boxHeight,scale,Nat.cast_pow,Nat.cast_ofNat] using hh
  have hRadius : radius ≤ 8*(2^(u-b)*B) := by
    have hp : (2 : ℕ)^(u-b)*2^b = 2^u := by rw [← pow_add,Nat.sub_add_cancel hbu]
    dsimp [radius,B]
    rw [show (2 : ℕ)^(u-b)*(R*2^b) = R*(2^(u-b)*2^b) by ac_rfl,hp]
    omega
  have hTall' : 0 ≤ boxHeight S := (lt_trans zero_lt_one hTall).le
  have hGap' : 0 ≤ boxWidth S-boxHeight S := (mul_pos hδ hs).le.trans hGap
  have hWork := placed_work_bounds S H (mul_nonneg hC.le hs.le) (hS.mono hSBC) hTall' hGap' N
  have hWorkJ : 10*((N : ℝ)+2)*(H+1) ≤ J := by
    have hscale := mul_le_mul_of_nonneg_left (show H+1 ≤ (C+1)*scale u by
      dsimp [H]; nlinarith only [hScale]) (show 0 ≤ 10*((N : ℝ)+2) by positivity)
    dsimp [J,big]
    nlinarith only [hscale]
  obtain ⟨_,_,_,_,_,hDims⟩ := elongation_dimensions S N hTall hGapFine
  have hAR (i : ℕ) (hi : i < N) (v : Vertex) (hv : placementFits (shiftedBox axis v S)
      (placedRightTarget S i)) :
      boxCut (square 0 radius) axis (shiftedBox axis v S) =
        boxCut (square v radius) axis (shiftedBox axis v S) := by
    have ht : BoxBounds (placedRightTarget S i) J := ((hWork.2 i hi).1).mono hWorkJ
    have hvWidth : (placedRightTarget S i).left ≤ (placedRightTarget S i).right := by
      have h := (hDims i hi).2.2.1
      change (placedRightTarget S i).left+1 < (placedRightTarget S i).right at h
      linarith
    exact ambient_of_placement_bounds axis hUnit S _ H J hJ radius (by linarith only [hRad,hHJ])
      (hS.mono hSBC) ht hvWidth v hv
  have hAV (i : ℕ) (hi : i < N) (v : Vertex) (hv : placementFits (shiftedBox (rotateSeed axis) v S)
      (transverseBox (placedTransverseTarget S i))) :
      boxCut (square 0 radius) (rotateSeed axis) (shiftedBox (rotateSeed axis) v S) =
        boxCut (square v radius) (rotateSeed axis) (shiftedBox (rotateSeed axis) v S) := by
    have ht : BoxBounds (transverseBox (placedTransverseTarget S i)) J :=
      (((hWork.2 i hi).2).mono hWorkJ).transverse
    have hvWidth : (transverseBox (placedTransverseTarget S i)).left ≤
        (transverseBox (placedTransverseTarget S i)).right := by
      have h := (hDims i hi).2.2.2.2.2
      change (placedTransverseTarget S i).bottom+1 < (placedTransverseTarget S i).top at h
      dsimp [transverseBox]
      linarith
    have hu : (rotateSeed axis).1.1^2+(rotateSeed axis).1.2^2=1 := by
      dsimp [rotateSeed]
      nlinarith only [hUnit]
    exact ambient_of_placement_bounds _ hu S _ H J hJ radius (by linarith only [hRad,hHJ])
      (hS.mono hSBC) ht hvWidth v hv
  have hTail₀ : 49152 ≤ output*κ q hq u := by
    have h := (div_le_iff₀ hout).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hThreshold))
    simpa only [mul_comm] using h
  have hTail₁ : 98304 ≤ c*κ q hq u := by
    have h := (div_le_iff₀ hc).mp ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hThreshold)))
    simpa only [mul_comm] using h
  have hTail₂ : 3072 ≤ A*κ q hq u := by
    have h := (div_le_iff₀ hA).mp ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hThreshold)))
    simpa only [mul_comm] using h
  have h := mean_target_of_regular_seed S T N hTall hGapFine axis hUnit radius (square 0 radius)
    q hq (u-b) u B exponent c hc (Nat.sub_le _ _) hBp hReg
    hSpan hRadius hInitial' hAR hAV hTwidth hFitW hFitH (by
      intro v
      dsimp only
      intro hl hr hb ht
      exact ambient_of_placement_bounds axis hUnit _ T J H (mul_nonneg hC.le hs.le) radius
        (by linarith only [hRad,hHJ]) (hWork.1.mono hWorkJ) hT (by linarith only [hTwidth])
        v ⟨hl,hr,hb,ht⟩)
  dsimp only at h
  have hFactor : ((Fintype.card (DyadicGrid B) : ℕ) : ℝ) *
      (2 : ℝ)^((exponent : ℝ)*((u-(u-b) : ℕ) : ℝ)) = A := by
    rw [show u-(u-b) = b by omega,← Nat.cast_mul,Real.rpow_natCast]
    rfl
  rw [hFactor] at h
  exact h hTail₀ hTail₁ hTail₂

/-- The exponent-one version used at the original regular scales. -/
theorem exists_uniform_seed_propagation
    (q : ℝ) (hq : 0 < q ∧ q < 1) (δ C c : ℝ)
    (hδ : 0 < δ) (hC : 0 < C) (hc : 0 < c) :
    ∃ (output threshold : ℝ) (radiusFactor : ℕ), 0 < output ∧ 0 < threshold ∧ 0 < radiusFactor ∧
      ∀ (u sourceRadius : ℕ) (S T : ProjectedBox) (axis : SeedData) (sourceBound : ℝ),
        RegularOne (κ q hq) u → threshold ≤ κ q hq u →
        axis.1.1^2+axis.1.2^2=1 →
        0 ≤ sourceBound → sourceBound ≤ C*scale u → 2*sourceBound ≤ sourceRadius →
        BoxBounds S sourceBound → BoxBounds T (C*scale u) →
        δ*scale u ≤ boxHeight S → δ*scale u ≤ boxWidth S-boxHeight S →
        δ*scale u ≤ boxWidth T → boxWidth T ≤ C*scale u →
        δ*scale u ≤ boxHeight T-boxHeight S →
        c*κ q hq u ≤ boxMean q hq (square 0 sourceRadius) axis S →
        output*κ q hq u ≤ boxMean q hq (square 0 (radiusFactor*2^u)) axis T := by
  obtain ⟨out,L,R,ho,hL,hR,h⟩ := exists_uniform_seed_propagation_at q hq 1 δ C c hδ hC hc
  refine ⟨out,L,R,ho,hL,hR,?_⟩
  intro u sourceRadius S T axis sourceBound hReg
  exact h u sourceRadius S T axis sourceBound (by simpa only [Nat.cast_one] using regularAt_one_of_regularOne q hq u hReg)

end Lorentz.ExactTubeParameters
