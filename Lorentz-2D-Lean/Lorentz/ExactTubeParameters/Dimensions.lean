module

public import Lorentz.RectangleElongation
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.ExactTubeParameters

open Lorentz.Geometry Lorentz.RectangleElongation

/-- The common physical dyadic scale. -/
def scale (u : ℕ) : ℝ := (2 : ℝ)^u

theorem scale_pos (u : ℕ) : 0 < scale u := by unfold scale; positivity

theorem scale_one_le (u : ℕ) : 1 ≤ scale u := one_le_pow₀ (by norm_num)

theorem scale_add (u v : ℕ) : scale (u+v) = scale u * scale v := pow_add _ _ _

theorem scale_deficit {u b : ℕ} (hb : b ≤ u) : scale (u-b) * scale b = scale u := by
  rw [← scale_add,Nat.sub_add_cancel hb]

/-- The dyadic axial scale has sufficient room in the final rank strip.
This also fixes the same steep cap scale as the physical switch lemma. -/
def tubeS (u : ℕ) : ℤ := 4 * (2 : ℤ)^(u-24)

theorem tubeS_scale {u : ℕ} (hu : 24 ≤ u) : (tubeS u : ℝ) * 4194304 = scale u := by
  have h := scale_deficit hu
  norm_num [scale] at h
  unfold tubeS scale
  push_cast
  linarith only [h]

theorem tubeS_large {u : ℕ} (hu : 27 ≤ u) : 20 ≤ tubeS u := by
  have h : (2 : ℤ)^3 ≤ 2^(u-24) := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold tubeS
  norm_num at h
  omega

/-- One fixed dyadic deficit gives a narrower pair of tilted tubes. -/
def tubeAt (u b : ℕ) : ℤ := 4 * (2 : ℤ)^(u-b)

noncomputable def tubeRatio (b : ℕ) : ℝ := 4/scale b

theorem tubeRatio_pos (b : ℕ) : 0 < tubeRatio b := div_pos (by norm_num) (scale_pos b)

theorem tubeAt_scale {u b : ℕ} (hb : b ≤ u) : (tubeAt u b : ℝ) = tubeRatio b * scale u := by
  unfold tubeAt tubeRatio
  push_cast
  change 4*scale (u-b) = 4/scale b*scale u
  rw [← scale_deficit hb]
  field_simp [ne_of_gt (scale_pos b)]

theorem tubeRatio_le_one {b : ℕ} (hb : 2 ≤ b) : tubeRatio b ≤ 1 := by
  have h : scale 2 ≤ scale b := pow_le_pow_right₀ (by norm_num) hb
  unfold tubeRatio
  apply (div_le_iff₀ (scale_pos b)).mpr
  rw [one_mul]
  exact (show (4 : ℝ) ≤ scale 2 by norm_num [scale]).trans h

theorem tubeAt_large {u b : ℕ} (hu : b+3 ≤ u) : 20 ≤ tubeAt u b := by
  have h : (2 : ℤ)^3 ≤ 2^(u-b) := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold tubeAt
  norm_num at h
  omega

def BoxBounds (S : ProjectedBox) (B : ℝ) : Prop :=
  -B ≤ S.left ∧ S.right ≤ B ∧ -B ≤ S.bottom ∧ S.top ≤ B

def boxWidth (S : ProjectedBox) : ℝ := S.right-S.left

def boxHeight (S : ProjectedBox) : ℝ := S.top-S.bottom

/-- Uniform physical dimensions of the two prolonged tube boxes. -/
def TubeBoxSize (s : ℤ) (S : ProjectedBox) : Prop :=
  20*(s : ℝ) ≤ boxWidth S ∧ boxWidth S ≤ 100*(s : ℝ) ∧
    boxHeight S = (s : ℝ)/10 ∧ BoxBounds S (100*(s : ℝ))

private theorem tube_div_bounds {s k : ℝ} (hs : 0 ≤ s) (hk : 3/10 ≤ k) (hk₁ : k ≤ 1) :
    s/5 ≤ s/(5*k) ∧ s/(5*k) ≤ s ∧
      20*s+s/5 ≤ (20*s+s/5)/k ∧ (20*s+s/5)/k ≤ 70*s := by
  have hp : 0 < k := by linarith
  have hp' : 0 < 5*k := by linarith
  have h₁ := mul_nonneg hs (sub_nonneg.mpr hk₁)
  have h₂ := mul_nonneg hs (sub_nonneg.mpr hk)
  exact ⟨(le_div_iff₀ hp').mpr (by nlinarith only [h₁]),
    (div_le_iff₀ hp').mpr (by nlinarith only [h₂,hs]),
    (le_div_iff₀ hp).mpr (by nlinarith only [h₁]),
    (div_le_iff₀ hp).mpr (by nlinarith only [h₂,hs])⟩

theorem rising_box_size {s : ℤ} {α : ℝ} (hs : 0 ≤ s) (hα : 1/2 ≤ α) (hα₁ : α ≤ 1) :
    TubeBoxSize s (risingBox s α) := by
  have hs' : 0 ≤ (s : ℝ) := by exact_mod_cast hs
  obtain ⟨hl₀,hl₁,hr₀,hr₁⟩ := tube_div_bounds hs' (show 3/10 ≤ α by linarith) hα₁
  unfold TubeBoxSize BoxBounds boxWidth boxHeight risingBox
  dsimp only
  rw [neg_div]
  exact ⟨by linarith only [hl₀,hr₀,hs'],by linarith only [hl₁,hr₁,hs'],
    by ring,by linarith only [hl₁,hs'],by linarith only [hr₁,hs'],
    by linarith only [hs'],by linarith only [hs']⟩

theorem falling_box_size {s : ℤ} {m α : ℝ} (hs : 0 ≤ s)
    (hm : 3/5 ≤ m) (hm₁ : m ≤ 1) (hα : 1/2 ≤ α) (hα₁ : α ≤ 1) :
    TubeBoxSize s (fallingBox s m α) := by
  have hs' : 0 ≤ (s : ℝ) := by exact_mod_cast hs
  have ha : 0 ≤ α := by linarith
  have hb : 3/10 ≤ m*α := by nlinarith only [mul_le_mul hm hα (by norm_num) (show 0 ≤ m by linarith)]
  have hb₁ : m*α ≤ 1 := (mul_le_of_le_one_left ha hm₁).trans hα₁
  obtain ⟨hl₀,hl₁,hr₀,hr₁⟩ := tube_div_bounds hs' hb hb₁
  have hbS₀ : 0 ≤ (m*α)*(20*(s : ℝ)) := mul_nonneg (by linarith) (by positivity)
  have hbS₁ : (m*α)*(20*(s : ℝ)) ≤ 20*(s : ℝ) := mul_le_of_le_one_left (by positivity) hb₁
  have haS₀ : 0 ≤ α*(20*(s : ℝ)) := mul_nonneg ha (by positivity)
  have haS₁ : α*(20*(s : ℝ)) ≤ 20*(s : ℝ) := mul_le_of_le_one_left (by positivity) hα₁
  unfold TubeBoxSize BoxBounds boxWidth boxHeight fallingBox
  dsimp only
  exact ⟨by linarith only [hl₀,hr₀,hs'],by linarith only [hl₁,hr₁,hs'],
    by ring,by linarith only [hl₁,hbS₁,hs'],by linarith only [hr₁,hbS₀,hs'],
    by linarith only [haS₁,hs'],by linarith only [haS₀,hs']⟩

theorem axial_seed_box_size (s top : ℤ) (hs : 1 ≤ s) (ht₀ : 11*s ≤ top) (ht₁ : top ≤ 15*s) :
    boxWidth (axialSeedBox s top) = 20*(s : ℝ)+1 ∧
      12*(s : ℝ) ≤ boxHeight (axialSeedBox s top) ∧
      boxHeight (axialSeedBox s top) ≤ 17*(s : ℝ) ∧ BoxBounds (axialSeedBox s top) (21*(s : ℝ)) := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have ht₀' : 11*(s : ℝ) ≤ top := by exact_mod_cast ht₀
  have ht₁' : (top : ℝ) ≤ 15*(s : ℝ) := by exact_mod_cast ht₁
  unfold boxWidth boxHeight BoxBounds axialSeedBox
  dsimp only
  exact ⟨by ring,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem canonical_rank_box_size {u : ℕ} (hu : 5 ≤ u) :
    boxWidth (canonicalRankBox u) = 2*scale u+1 ∧
      boxHeight (canonicalRankBox u) = scale u/16+1 ∧
      BoxBounds (canonicalRankBox u) (2*scale u) := by
  have hd : 2^u/32 = (2 : ℕ)^(u-5) := by
    conv_lhs => rw [← Nat.sub_add_cancel hu, pow_add]
    norm_num
  have hD := scale_deficit hu
  norm_num [scale] at hD
  have hc : (((2^u / 32 : ℕ) : ℝ)) = scale u/32 := by
    rw [hd]
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    unfold scale
    linarith only [hD]
  have hU := scale_one_le u
  unfold boxWidth boxHeight BoxBounds canonicalRankBox
  dsimp only
  rw [hc]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  change _ = 2*scale u+1 ∧ _ = scale u/16+1 ∧ _
  unfold scale at *
  exact ⟨by ring,by ring,by linarith only [hU],by linarith only [hU],
    by linarith only [hU],by linarith only [hU]⟩

end Lorentz.ExactTubeParameters
