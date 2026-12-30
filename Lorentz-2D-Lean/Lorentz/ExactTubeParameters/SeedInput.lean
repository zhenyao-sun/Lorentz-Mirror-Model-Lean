module

public import Lorentz.ExactTubeParameters.SourceEnvelope
public import Lorentz.ExactTubeParameters.TubeMeans
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.ExactTubeParameters

open Classical MeasureTheory Lorentz.Geometry Lorentz.RectangleElongation

def physicalSeedBox (a : SeedData) : ProjectedBox := ⟨a.2.1.1,a.2.1.2,a.2.2.1,a.2.2.2⟩

noncomputable def physicalGapFractionAt (δ : ℝ) (b : ℕ) : ℝ :=
  min (δ/24) (δ^2/48)/scale b

theorem physicalGapFractionAt_pos {δ : ℝ} (hδ : 0 < δ) (b : ℕ) : 0 < physicalGapFractionAt δ b :=
  div_pos (lt_min (by linarith) (by positivity)) (scale_pos _)

noncomputable def physicalGapFraction (δ : ℝ) : ℝ := physicalGapFractionAt δ 60

theorem physicalGapFraction_pos {δ : ℝ} (hδ : 0 < δ) : 0 < physicalGapFraction δ :=
  physicalGapFractionAt_pos hδ 60

/-- Translate the checked first-octant seed interface to the input of
the physical rectangle iteration. A positive through mean locates the
four projected lines without requiring a separate center hypothesis. -/
theorem tiltedSeedInput_of_first_octant_at (q : ℝ) (hq : 0 < q ∧ q < 1)
    (u b : ℕ) (hu : b ≤ u) (δ c maxHeight : ℝ) (hδ : 0 < δ) (hc : 0 < c)
    (hBox : 172 ≤ 100*scale b) (hRatioHeight : 44 ≤ maxHeight*scale b) (a : SeedData) (m : ℝ)
    (hdir : a.1.2 = m*a.1.1) (hUnit : a.1.1^2+a.1.2^2=1)
    (hHeight₀ : δ/24*scale (u-b) ≤ seedHeight a)
    (hHeight₁ : seedHeight a ≤ 44*scale (u-b))
    (hWidth₁ : seedWidth a ≤ 44*scale (u-b))
    (hAspect : (1+δ/2)*seedHeight a ≤ seedWidth a)
    (hMean : c*κ q hq u ≤ ∫ ω, ((seedCrossings (square 0 (64*2^(u-b)))
      (0,0) 1 0 a ω).card : ℝ) ∂iidLaw q hq) :
    Nonempty (TiltedSeedInputAt q hq u c (physicalGapFractionAt δ b) maxHeight m a.1.1) := by
  let w := u-b
  let S := physicalSeedBox a
  let axis := risingAxis m a.1.1
  let r : ℕ := 64*2^w
  let R : ℕ := 400*2^w
  let B := 172*scale w
  have hW : boxWidth S = seedWidth a := rfl
  have hH : boxHeight S = seedHeight a := rfl
  have hCut : boxTemplate axis S = a := by
    rcases a with ⟨⟨x,y⟩,⟨l,r⟩,b,t⟩
    simp only [boxTemplate,axis,risingAxis,S,physicalSeedBox] at hdir ⊢
    rw [hdir]
  have hAxis : axis.1.1^2+axis.1.2^2=1 := by
    change a.1.1^2+(m*a.1.1)^2=1
    rwa [← hdir]
  have hMean' : c*κ q hq u ≤ boxMean q hq (square 0 r) axis S := by
    refine hMean.trans_eq (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
    have h := projected_crossing_card (square 0 r) axis S ω
    rw [hCut] at h
    exact congrArg (fun n : ℕ ↦ (n : ℝ)) h.symm
  have hP : 0 < boxMean q hq (square 0 r) axis S :=
    (mul_pos hc (zero_lt_one.trans_le (one_le_κ q hq u))).trans_le hMean'
  have hB : BoxBounds S (2*(r : ℝ)+44*scale w) :=
    box_bounds_of_positive_mean q hq r axis S hAxis (44*scale w)
      (by simpa only [hW] using hWidth₁) (by simpa only [hH] using hHeight₁) hP
  have hB' : BoxBounds S B := by
    have h : 2*(r : ℝ)+44*scale w = B := by dsimp [r,scale,B]; push_cast; ring
    rwa [h] at hB
  have hr : r ≤ R := Nat.mul_le_mul_right _ (by norm_num)
  have hMean'' := hMean'.trans (boxMean_window_mono q hq (square_mono 0 hr) axis S)
  have hRatio := scale_deficit hu
  change scale w*scale b = scale u at hRatio
  have hScale := scale_pos w
  have hBound : B ≤ 100*scale u := by
    rw [← hRatio]
    have hm := mul_le_mul_of_nonneg_left
      hBox hScale.le
    dsimp [B]
    nlinarith only [hm]
  have hRad : 2*B ≤ (R : ℝ) := by
    dsimp [B,R,scale]
    push_cast
    have hp : (0 : ℝ) < (2 : ℝ)^w := hScale
    linarith only [hp]
  have hHeightUpper : boxHeight S ≤ maxHeight*scale u := by
    rw [hH,← hRatio]
    have hm := mul_le_mul_of_nonneg_left
      hRatioHeight hScale.le
    exact (show seedHeight a ≤ 44*scale w from hHeight₁).trans (by nlinarith only [hm])
  have hL : physicalGapFractionAt δ b * scale u = min (δ/24) (δ^2/48)*scale w := by
    rw [← hRatio]
    unfold physicalGapFractionAt
    field_simp [ne_of_gt (scale_pos b)]
  have hAspectGap : δ^2/48*scale w ≤ seedWidth a-seedHeight a := by
    have h := mul_le_mul_of_nonneg_left hHeight₀ (show 0 ≤ δ/2 by linarith)
    nlinarith only [h,hAspect]
  refine ⟨⟨S,R,B,(mul_pos (by norm_num) hScale).le,hBound,hRad,hB',?_,hHeightUpper,?_,hMean''⟩⟩
  · rw [hL,hH]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hScale.le).trans hHeight₀
  · rw [hL,hW,hH]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hScale.le).trans hAspectGap

/-- The original crossbar-scale specialization. -/
theorem tiltedSeedInput_of_first_octant (q : ℝ) (hq : 0 < q ∧ q < 1)
    (u : ℕ) (hu : 60 ≤ u) (δ c : ℝ) (hδ : 0 < δ) (hc : 0 < c) (a : SeedData) (m : ℝ)
    (hdir : a.1.2 = m*a.1.1) (hUnit : a.1.1^2+a.1.2^2=1)
    (hHeight₀ : δ/24*scale (u-60) ≤ seedHeight a)
    (hHeight₁ : seedHeight a ≤ 44*scale (u-60))
    (hWidth₁ : seedWidth a ≤ 44*scale (u-60))
    (hAspect : (1+δ/2)*seedHeight a ≤ seedWidth a)
    (hMean : c*κ q hq u ≤ ∫ ω, ((seedCrossings (square 0 (64*2^(u-60)))
      (0,0) 1 0 a ω).card : ℝ) ∂iidLaw q hq) :
    Nonempty (TiltedSeedInput q hq u c (physicalGapFraction δ) m a.1.1) := by
  exact tiltedSeedInput_of_first_octant_at q hq u 60 hu δ c (1/100000000) hδ hc
    (by norm_num [scale]) (by norm_num [scale]) a m hdir hUnit hHeight₀ hHeight₁ hWidth₁ hAspect hMean

end Lorentz.ExactTubeParameters
