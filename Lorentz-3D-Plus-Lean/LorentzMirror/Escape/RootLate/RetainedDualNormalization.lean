import LorentzMirror.Moments.PhysicalGroundedDual
import LorentzMirror.Escape.Retention.FaceCurrent

namespace LorentzMirror.Escape.RootLate

open LorentzMirror.Moments LorentzMirror.Retention LorentzMirror.Retention.CurrentLevel
open scoped Classical BigOperators

/-- The complete-line comparison constant is linear in the mark
scale once the expansion is at least a fixed multiple of that scale.
Normalizing by the count of complete ports contributes exactly
(B^{1-d}). -/
theorem retainedComparisonCoefficient_le (d B : ℕ) (M marks h α β K : ℝ)
    (hM : 1 ≤ M) (hm : 0 ≤ marks) (hmarks : marks + 1 ≤ M)
    (hα : 0 < α) (hβ : 0 < β) (hK : 0 < K)
    (hh : α * M ≤ h) (hports : β * (B : ℝ)^(d-1) ≤ K)
    (hB : 0 < B) :
    (10 * (8 * marks + 128 * (d : ℝ)^2 * marks * (marks+1)^2 / h^2) + 20) / K ≤
      ((100 + 1280 * (d : ℝ)^2 / α^2) / β) * (M / (B : ℝ)^(d-1)) := by
  have hM0 : 0 < M := by linarith
  have hh0 : 0 < h := (mul_pos hα hM0).trans_le hh
  have hmM : marks ≤ M := by linarith
  have hh2 : (α*M)^2 ≤ h^2 := pow_le_pow_left₀ (by positivity) hh 2
  have hrel : (marks+1)^2 / h^2 ≤ 1 / α^2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hh0) (sq_pos_of_pos hα)).mpr
    calc
      (marks+1)^2 * α^2 ≤ M^2 * α^2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmarks 2) (sq_nonneg _)
      _ = (α*M)^2 := by ring
      _ ≤ h^2 := hh2
      _ = 1*h^2 := by ring
  have hterm : 128 * (d : ℝ)^2 * marks * (marks+1)^2 / h^2 ≤
      128 * (d : ℝ)^2 * M * (1/α^2) := by
    rw [mul_div_assoc]
    apply mul_le_mul _ hrel (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hmM (by positivity)
  have hc : 10 * (8 * marks + 128 * (d : ℝ)^2 * marks * (marks+1)^2 / h^2) + 20 ≤
      (100 + 1280 * (d : ℝ)^2 / α^2) * M := by
    calc
      _ ≤ 10 * (8 * M + 128 * (d : ℝ)^2 * M * (1/α^2)) + 20*M := by
        linarith only [hterm,hmM,hM]
      _ = _ := by ring
  have hden : 0 < β * (B : ℝ)^(d-1) := by
    have hb : (0:ℝ) < B := by exact_mod_cast hB
    positivity
  calc
    _ ≤ ((100 + 1280 * (d : ℝ)^2 / α^2) * M)/K := div_le_div_of_nonneg_right hc hK.le
    _ ≤ ((100 + 1280 * (d : ℝ)^2 / α^2) * M)/(β*(B : ℝ)^(d-1)) :=
      div_le_div_of_nonneg_left (by positivity) hden hports
    _ = _ := by ring

/-- A normalized face error and the projected-current mean bound
combine with separate decay for the flow and the squared cell masses. -/
theorem retained_face_dual_of_mean_and_error {C : Type*} [Fintype C]
    (mass face mean : C → ℝ)
    (A E D ηj σj : ℝ) (hA : 0 ≤ A) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hη : 0 ≤ ηj) (hσ : 0 ≤ σj)
    (hmean : (∑ c, mass c * mean c)^2 ≤ D * ηj * (A*E))
    (hmass : ∑ c, (mass c)^2 ≤ σj)
    (hface : ∑ c, (face c - mean c)^2 ≤ A*E) :
    (∑ c, mass c * face c)^2 ≤ (2 * max D 1) * A * (ηj + σj) * E := by
  have herr : (∑ c, mass c * (face c-mean c))^2 ≤ σj*(A*E) :=
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul hmass hface (Finset.sum_nonneg fun _ _ => sq_nonneg _) hσ)
  let m := ∑ c, mass c * mean c
  let e := ∑ c, mass c * (face c - mean c)
  have hs : (∑ c, mass c*face c) = m+e := by
    dsimp only [m,e]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hs]
  have hsum : D*ηj + σj ≤ max D 1 * (ηj+σj) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) hη)
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_right D 1) hσ)
  have hp := mul_le_mul_of_nonneg_right hsum (mul_nonneg hA hE)
  calc
    (m+e)^2 ≤ 2*(m^2+e^2) := by nlinarith only [sq_nonneg (m-e)]
    _ ≤ 2 * (D*ηj*(A*E) + σj*(A*E)) :=
      mul_le_mul_of_nonneg_left (add_le_add hmean herr) (by norm_num)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ 2 by norm_num)
      convert h using 1 <;> ring

end LorentzMirror.Escape.RootLate
