module

public import Lorentz.RootedAnnularTube
public import Lorentz.PackingExits.Geometry

@[expose] public section

namespace Lorentz.Geometry

open Surgery

private theorem rootedUTube_horizontal_extent {g X Y : ℝ} (hg : |g| ≤ 2/5)
    (h : rootedUTube g X Y) : |X| ≤ 5/8+21/5000 := by
  obtain ⟨hg₁,hg₂⟩ := abs_le.mp hg
  rcases h with ⟨hX,_,_⟩ | ⟨_,h₁,h₂⟩ | ⟨hX,_⟩ | ⟨_,hX⟩ | ⟨hX,_⟩ | ⟨_,h₁,h₂⟩ | ⟨hX,_,_⟩
  · obtain ⟨h₁,h₂⟩ := abs_le.mp hX
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · obtain ⟨h₁,h₂⟩ := abs_le.mp hX
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · exact hX
  · obtain ⟨h₁,h₂⟩ := abs_le.mp hX
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · exact abs_le.mpr ⟨by linarith,h₂⟩
  · obtain ⟨h₁,h₂⟩ := abs_le.mp hX
    exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Preserve the exact seven-leg tube at its own scale. In the rooted
frame the half-edge change of radius fits the slack used for parity. -/
theorem rootedUTube_scale_subset_corridor {g X Y ratio : ℝ} (hg : |g| ≤ 2/5)
    (hlo : 1023/1024 ≤ ratio) (hhi : ratio ≤ 1025/1024) (h : rootedUTube g X Y) :
    rootedAnnularTube g (ratio*X) (ratio*Y) := by
  have hp : 0 ≤ ratio := by linarith
  have hX := rootedUTube_horizontal_extent hg h
  have hX' : |ratio*X| ≤ 63/100 := by
    rw [abs_mul,abs_of_nonneg hp]
    calc
      ratio*|X| ≤ (1025/1024)*(5/8+21/5000) := mul_le_mul hhi hX (abs_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num
  have herr : |ratio*X-X| ≤ 63/100000 := by
    rw [show ratio*X-X = (ratio-1)*X by ring,abs_mul]
    calc
      _ ≤ (1/1024)*(5/8+21/5000) :=
        mul_le_mul (abs_le.mpr ⟨by linarith,by linarith⟩) hX (abs_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num
  have hgapUpper := abs_sub_le (ratio*X) X g
  have hgapLower := abs_sub_le X (ratio*X) g
  rw [abs_sub_comm X (ratio*X)] at hgapLower
  have hY (h : |Y| ≤ 5/8+21/5000) : |ratio*Y| ≤ 63/100 := by
    rw [abs_mul,abs_of_nonneg hp]
    exact (mul_le_mul hhi h (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hLow {z : ℝ} (h : (5 : ℝ)/8-21/5000 ≤ z) : 62/100 ≤ ratio*z :=
    (by norm_num : (62 : ℝ)/100 ≤ (1023/1024)*(5/8-21/5000)).trans
      (mul_le_mul hlo h (by norm_num) hp)
  rcases h with ⟨hX,hY₁,_⟩ | ⟨hY₁,hX₁,hX₂⟩ | ⟨hX,hY₁⟩ | ⟨hY₁,_⟩ |
    ⟨hX,hY₁⟩ | ⟨hY₁,hX₁,hX₂⟩ | ⟨hX,hY₁,_⟩
  · have hXb := abs_le.mp hX
    have hG : |X-g| = g-X := by rw [abs_of_nonpos (by linarith [hXb.2])]; ring
    exact Or.inr ⟨hLow hY₁,by linarith,by linarith⟩
  · have hYb := abs_le.mp hY₁
    have hG : |X-g| = g-X := by rw [abs_of_nonpos (by linarith)]; ring
    exact Or.inl ⟨hX',hY (abs_le.mpr ⟨by linarith,by linarith⟩),
      Or.inr (Or.inr ⟨hLow (by linarith),by linarith⟩)⟩
  · have hXb := abs_le.mp hX
    have hN := hLow (z := -X) (by linarith)
    rw [mul_neg] at hN
    exact Or.inl ⟨hX',hY hY₁,Or.inr (Or.inl (by linarith [neg_abs_le (ratio*X)]))⟩
  · have hYb := abs_le.mp hY₁
    have hN := hLow (z := -Y) (by linarith)
    rw [mul_neg] at hN
    exact Or.inl ⟨hX',hY (abs_le.mpr ⟨by linarith,by linarith⟩),Or.inl (by linarith)⟩
  · have hXb := abs_le.mp hX
    exact Or.inl ⟨hX',hY hY₁,
      Or.inr (Or.inl ((hLow (by linarith : (5:ℝ)/8-21/5000 ≤ X)).trans (le_abs_self _)))⟩
  · have hYb := abs_le.mp hY₁
    have hG : |X-g| = X-g := abs_of_nonneg (by linarith)
    exact Or.inl ⟨hX',hY (abs_le.mpr ⟨by linarith,by linarith⟩),
      Or.inr (Or.inr ⟨hLow (by linarith),by linarith⟩)⟩
  · have hXb := abs_le.mp hX
    have hG : |X-g| = X-g := abs_of_nonneg (by linarith [hXb.1])
    exact Or.inr ⟨hLow hY₁,by linarith,by linarith⟩

/-- The proof accepts either physical radius half a unit away from the
integer rooted scale. The tube in the hypothesis retains its full
transverse precision at the producer radius. -/
theorem rootedUTube_near_radius {g X Y S N : ℝ} (hg : |g| ≤ 2/5)
    (hN : 512 ≤ N) (hS : |S-N| ≤ 1/2) (h : rootedUTube g (X/S) (Y/S)) :
    rootedAnnularTube g (X/N) (Y/N) := by
  have hNp : 0 < N := by linarith
  obtain ⟨hS₁,hS₂⟩ := abs_le.mp hS
  have hSp : S ≠ 0 := by linarith
  have hL : (1023:ℝ)/1024 ≤ S/N := (le_div_iff₀ hNp).mpr (by linarith)
  have hU : S/N ≤ (1025:ℝ)/1024 := (div_le_iff₀ hNp).mpr (by linarith)
  have hx : S/N*(X/S) = X/N := by field_simp
  have hy : S/N*(Y/S) = Y/N := by field_simp
  simpa only [hx,hy] using rootedUTube_scale_subset_corridor hg hL hU h

/-- A clipped-route window coordinate moves by at most one lattice
spacing after changing to the rooted scale. -/
theorem rooted_window_rounding {x g S N : ℝ} (hN : 0 < N) (hS : 0 < S)
    (hdelta : |S-N| ≤ 1/2) (hx : |x/S| ≤ 1) (hg : |x/S-g| ≤ 1/5000) :
    |x/N-g| ≤ 1/5000+N⁻¹ := by
  have he : x/N-x/S = (S-N)*(x/S)/N := by field_simp <;> ring
  have h := abs_sub_le (x/N) (x/S) g
  rw [he,abs_div,abs_mul,abs_of_pos hN] at h
  have h' : |S-N| * |x/S| ≤ 1 := (mul_le_mul hdelta hx (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hd := div_le_div_of_nonneg_right h' hN.le
  rw [one_div] at hd
  linarith

end Lorentz.Geometry
