module

public import Lorentz.ExactTubeParameters
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.AllScaleAxialSupply

open Classical MeasureTheory Lorentz.Geometry Lorentz.RectangleElongation Lorentz.ExactTubeParameters
  Lorentz.LocalCounts Lorentz.PackingExits

private theorem seed_height_budget (b : ℕ) :
    44 ≤ (tubeRatio b/20)*scale (b+12) := by
  rw [scale_add]
  unfold tubeRatio
  have he : 4/scale b/20*(scale b*scale 12) = scale 12/5 := by
    field_simp [ne_of_gt (scale_pos b)]
    ring
  rw [he]
  norm_num [scale]

/-- The seed lives twelve more dyadic steps below the axial tube. The
backward comparison supplies this initial seed at arbitrary indices. -/
theorem exists_tilted_seed_for_tube (q : ℝ) (hq : 0 < q ∧ q < 1)
    (D : ℝ) (hback : Lorentz.ArmCollisionSums.BackwardPackingBound q hq D) (b : ℕ) :
    ∃ c d L : ℝ, 0 < c ∧ 0 < d ∧ 0 < L ∧
      ∀ u : ℕ, L ≤ κ q hq u → ∃ m α : ℝ, 0 ≤ m ∧ m ≤ 1 ∧ 1/2 ≤ α ∧ α ≤ 1 ∧
        α^2+(m*α)^2=1 ∧ Nonempty (TiltedSeedInputAt q hq u c d (tubeRatio b/20) m α) := by
  let B := b+12
  obtain ⟨c,δ,hc,hδ,h⟩ := exists_scaled_first_octant_seed_of_backwardPackingBound q hq D hback B
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/δ) (by norm_num : (1 : ℝ) < 2)
  let N := max (n+B) (B+5)
  let L₀ := 723*(1+(smallPackingCap : ℝ))*scale N+1
  let L₁ := ((4*seedDeficitCost B : ℕ) : ℝ)
  let L := max L₀ L₁
  have hp := scale_pos N
  have hL₀ : 0 < L₀ := by dsimp [L₀]; positivity
  refine ⟨c,physicalGapFractionAt δ B,L,hc,physicalGapFractionAt_pos hδ B,
    hL₀.trans_le (le_max_left _ _),?_⟩
  intro u hLarge
  have hN : N ≤ u := fine_index_of_kappa q hq u N ((le_max_left _ _).trans hLarge)
  have hu : B+5 ≤ u := (le_max_right _ _).trans hN
  have hn' : n ≤ u-B := by have := (le_max_left (n+B) (B+5)).trans hN; omega
  have hFine : 1/(2 : ℝ)^(u-B) ≤ δ := by
    have h := (div_lt_iff₀ hδ).mp hn
    have h' : (2 : ℝ)^n ≤ (2 : ℝ)^(u-B) := pow_le_pow_right₀ (by norm_num) hn'
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [mul_comm] using h.le.trans (mul_le_mul_of_nonneg_right h' hδ.le)
  obtain ⟨a,m,hα,hα₁,hm,hm₁,hdir,hUnit,hHlo,hHhi,_,hWidth,hAspect,hMean⟩ :=
    h u hu hFine ((le_max_right _ _).trans hLarge)
  have hm0 := hMean 0
  have hz : (0 : Vertex).toPoint = (0,0) := by
    change ((↑(0 : ℤ) : ℝ), (↑(0 : ℤ) : ℝ)) = (0,0)
    simp
  rw [hz] at hm0
  have hAxisUnit : a.1.1^2+(m*a.1.1)^2 = 1 := by rw [← hdir]; exact hUnit
  have hBox : 172 ≤ 100*scale B := by
    have h : scale 12 ≤ scale B := pow_le_pow_right₀ (by norm_num) (by dsimp [B]; omega)
    norm_num [scale] at h ⊢
    nlinarith only [h]
  exact ⟨m,a.1.1,hm,hm₁,hα,hα₁,hAxisUnit,
    tiltedSeedInput_of_first_octant_at q hq u B (by omega) δ c (tubeRatio b/20)
      hδ hc hBox (seed_height_budget b) a m hdir hUnit hHlo hHhi hWidth hAspect hm0⟩

/-- There is one uniform mean coefficient for every translated box with
the given positive relative width and height bounds, at every index
above a packing-mean threshold. The axial input is prepared at a fixed
finer scale so its height fits the requested boxes. -/
theorem exists_all_index_axial_means (q : ℝ) (hq : 0 < q ∧ q < 1)
    (δ C : ℝ) (hδ : 0 < δ) (hC : 0 < C) :
    ∃ (out threshold : ℝ) (R : ℕ), 0 < out ∧ 0 < threshold ∧ 0 < R ∧
      ∀ (u : ℕ) (T : ProjectedBox), threshold ≤ κ q hq u →
        BoxBounds T (C*scale u) →
        δ*scale u ≤ boxWidth T → δ*scale u ≤ boxHeight T →
        ∀ (axis : SeedData), axis = axialDirection ∨ axis = rotateSeed axialDirection →
        ∀ center : Vertex, out*κ q hq u ≤
          boxMean q hq (square center (R*2^u)) axis (shiftedBox axis center T) := by
  obtain ⟨D,hback,p,_,hReg⟩ := backwardPackingBound_and_regularAt q hq
  obtain ⟨b₀,hb₀⟩ := pow_unbounded_of_one_lt (136/δ) (by norm_num : (1 : ℝ) < 2)
  let b := max 2 b₀
  have hb : 2 ≤ b := le_max_left _ _
  have hbs : 136 ≤ δ*scale b := by
    have h₀ := (div_lt_iff₀ hδ).mp hb₀
    have h₁ : scale b₀ ≤ scale b := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    exact (by simpa only [scale,mul_comm] using h₀.le : 136 ≤ δ*scale b₀).trans
      (mul_le_mul_of_nonneg_left h₁ hδ.le)
  let ratio := tubeRatio b
  let d₀ := min ratio (δ/2)
  let C₀ := max 100 (2*C)
  have hratio : 0 < ratio := tubeRatio_pos b
  have hratio₁ : ratio ≤ 1 := tubeRatio_le_one hb
  have hd₀ : 0 < d₀ := lt_min hratio (by positivity)
  have hC₀ : 0 < C₀ := (by norm_num : (0 : ℝ)<100).trans_le (le_max_left _ _)
  obtain ⟨c,d,L,hc,hd,hL,hTilt⟩ := exists_tilted_seed_for_tube q hq D hback b
  obtain ⟨ca,L₁,hca,hL₁,hAx⟩ := exists_axial_seed_mean_at q hq p b hb c d hc hd
  obtain ⟨out,L₂,R,ho,hL₂,hR,hProp⟩ := exists_uniform_seed_propagation_at q hq p d₀ C₀ ca hd₀ hC₀ hca
  let fine := 723*(1+(smallPackingCap : ℝ))*scale (b+3)+1
  let threshold := max L (max L₁ (max L₂ fine))
  refine ⟨out,threshold,R,ho,hL.trans_le (le_max_left _ _),hR,?_⟩
  intro u T hLarge hBounds hTW hTH axis hAxis center
  have hu := fine_index_of_kappa q hq u (b+3)
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLarge)))
  obtain ⟨m,α,hm,hm₁,hα,hα₁,hunit,⟨S⟩⟩ := hTilt u ((le_max_left _ _).trans hLarge)
  let s := tubeAt u b
  let top := axialTop s m
  let A := axialSeedBox s top
  let r := 42*s.toNat
  have hS : 20 ≤ s := tubeAt_large hu
  have hs : 1 ≤ s := by omega
  have hs₀ : 0 ≤ s := by omega
  obtain ⟨ht₀,ht₁⟩ := axialTop_bounds hs₀ m
  have hScale : (s : ℝ) = ratio*scale u := tubeAt_scale (show b ≤ u by omega)
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨hAW,hAH,hAH',hAB⟩ := axial_seed_box_size s top hs ht₀ ht₁
  have hMean := hAx u m α hu hm hm₁ hα hα₁ hunit (hReg u)
    ((le_max_left _ _).trans ((le_max_right _ _).trans hLarge)) S
  have hCut := axialSeedBox_cut_of_subset s top (square 0 r) (axial_seed_ambient hs ht₀ ht₁)
  have hCut₀ := axialSeedBox_cut_of_subset s top (axialRectangle 0 (20*s) (-s) top) (fun _ h ↦ h)
  have hSource : ca*κ q hq u ≤ boxMean q hq (square 0 r) axialDirection A :=
    hMean.trans_eq (boxMean_congr_window q hq _ _ axialDirection A (hCut₀.trans hCut.symm))
  have hsu := scale_pos u
  have hsmall : 17*(s : ℝ) ≤ (δ/2)*scale u := by
    have hh : 17*ratio ≤ δ/2 := by
      dsimp [ratio,tubeRatio]
      have hp := scale_pos b
      apply (le_div_iff₀ (by norm_num : 0 < (2 : ℝ))).mpr
      rw [show 17*(4/scale b)*2 = 136/scale b by ring]
      exact (div_le_iff₀ hp).mpr hbs
    rw [hScale,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh hsu.le
  have hAheight : d₀*scale u ≤ boxHeight A := by
    have h := mul_le_mul_of_nonneg_right (min_le_left ratio (δ/2)) hsu.le
    rw [← hScale] at h
    linarith only [h,hAH,hs']
  have hAgap : d₀*scale u ≤ boxWidth A-boxHeight A := by
    have h := mul_le_mul_of_nonneg_right (min_le_left ratio (δ/2)) hsu.le
    rw [← hScale] at h
    linarith only [h,hAW,hAH',hs']
  have hAB' : 21*(s : ℝ) ≤ C₀*scale u := by
    have h : (s : ℝ) ≤ scale u := by rw [hScale]; exact mul_le_of_le_one_left hsu.le hratio₁
    have hC := mul_le_mul_of_nonneg_right (le_max_left 100 (2*C)) hsu.le
    linarith only [h,hC,hsu]
  have hr : 2*(21*(s : ℝ)) ≤ (r : ℝ) := by
    dsimp [r]
    push_cast
    have h : ((s.toNat : ℕ) : ℝ) = s := by exact_mod_cast (Int.toNat_of_nonneg hs₀)
    rw [h]
    ring_nf
    exact le_rfl
  have hdδ : d₀ ≤ δ := (min_le_right ratio (δ/2)).trans (by linarith)
  have hMargin : d₀*scale u ≤ boxHeight T-boxHeight A := by
    have h := mul_le_mul_of_nonneg_right (min_le_right ratio (δ/2)) hsu.le
    linarith only [h,hTH,hAH',hsmall]
  have hUnit : axis.1.1^2+axis.1.2^2=1 := by
    rcases hAxis with rfl | rfl <;> norm_num [rotateSeed,axialDirection]
  have hSource' : ca*κ q hq u ≤ boxMean q hq (square 0 r) axis A := by
    rcases hAxis with rfl | rfl
    · exact hSource
    · exact hSource.trans_eq (mean_projected_rotate r axialDirection A q hq).symm
  have hDestBounds : BoxBounds T (C₀*scale u) :=
    hBounds.mono (mul_le_mul_of_nonneg_right
      ((show C ≤ 2*C by linarith).trans (le_max_right _ _)) hsu.le)
  have hTW' : boxWidth T ≤ C₀*scale u := by
    have h := mul_le_mul_of_nonneg_right (le_max_right 100 (2*C)) hsu.le
    unfold boxWidth
    linarith only [hBounds.1,hBounds.2.1,h]
  have hdw := (mul_le_mul_of_nonneg_right hdδ hsu.le).trans hTW
  have hh := hProp u r A T axis (21*(s : ℝ)) (hReg u)
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLarge))) hUnit
    (by positivity) hAB' hr hAB hDestBounds hAheight hAgap hdw hTW' hMargin hSource'
  exact hh.trans_eq (mean_projected_translate center (R*2^u) axis T q hq).symm

end Lorentz.AllScaleAxialSupply
