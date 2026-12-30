import LorentzMirror.Escape.Retention.ExteriorKernel
import Mathlib.Tactic

open scoped BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Retention

def directionalNormSq {d : ℕ} (f : Port d → ℝ) : ℝ := ∑ a, f a ^ 2

noncomputable def scatterApply {d : ℕ} (p : ℝ) (f : Port d → ℝ) (a : Port d) : ℝ :=
  ∑ b, freshScatter p a b * f b

theorem scatterApply_formula {d : ℕ} (p : ℝ) (f : Port d → ℝ) (a : Port d) :
    scatterApply p f a = (1-p)*f a.opposite +
      (p / (Fintype.card (Port d)-1)) * ((∑ b, f b) - f a) := by
  classical
  unfold scatterApply freshScatter
  simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true]
  congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  simp only [ne_eq,not_true_eq_false,ite_false,add_zero]
  rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ a),add_sub_cancel_right,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [ite_eq_left (Finset.ne_of_mem_erase hb)]

theorem scatterApply_sum {d : ℕ} (p : ℝ) (f : Port d → ℝ) :
    ∑ a, scatterApply p f a = ∑ a, f a := by
  unfold scatterApply
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_mul,freshScatter_col_sum,one_mul]

private theorem directionalNormSq_opposite {d : ℕ} (f : Port d → ℝ) :
    (∑ a : Port d, f a.opposite ^ 2) = directionalNormSq f := by
  let e : Port d ≃ Port d := ⟨Port.opposite,Port.opposite,Port.opposite_opposite,Port.opposite_opposite⟩
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- The angular mean-zero part of fresh scattering has a gap proportional
to p. This is the angular contribution to the kinetic survival estimate. -/
theorem scatterApply_meanZero_contract {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (f : Port d → ℝ) (hf : ∑ a, f a = 0) :
    directionalNormSq (scatterApply p f) ≤ (1-p/2)*directionalNormSq f := by
  let a := 1-p
  let b := p / (Fintype.card (Port d)-1)
  have ha : 0 ≤ a := sub_nonneg.mpr hp.2
  have hcard : (3 : ℝ) ≤ Fintype.card (Port d)-1 := by
    have hc : Fintype.card (Port d) = 2*d := by simp [Port,Fintype.card_prod,Nat.mul_comm]
    rw [hc,Nat.cast_mul,Nat.cast_ofNat]
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hb : 0 ≤ b := div_nonneg hp.1 (by linarith)
  have hbp : b ≤ p/2 := by
    exact div_le_div_of_nonneg_left hp.1 (by norm_num) (by linarith)
  have hab : a+b ≤ 1-p/2 := by dsimp [a]; linarith
  have hab' : 0 ≤ a+b := add_nonneg ha hb
  have hp' : 0 ≤ 1-p/2 := by linarith [hp.2]
  have hV : 0 ≤ directionalNormSq f := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    directionalNormSq (scatterApply p f) ≤
        ∑ u, (a+b)*(a*(f u.opposite)^2 + b*(f u)^2) := by
      apply Finset.sum_le_sum
      intro u _
      rw [scatterApply_formula p f u,hf,zero_sub]
      change (a*f u.opposite + b*(-f u))^2 ≤ _
      have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (f u.opposite + f u))
      nlinarith only [h]
    _ = (a+b)^2 * directionalNormSq f := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
        directionalNormSq_opposite]
      change (a+b)*(a*directionalNormSq f+b*directionalNormSq f) = _
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hV
      have h : 1-p/2 ≤ 1 := by linarith [hp.1]
      exact (pow_le_pow_left₀ hab' hab 2).trans (by nlinarith [mul_nonneg hp' (sub_nonneg.mpr h)])

theorem scatterApply_center {d : ℕ} (p : ℝ) (f : Port d → ℝ) (c : ℝ) (u : Port d) :
    scatterApply p (fun a => f a - c) u = scatterApply p f u - c := by
  simp only [scatterApply,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    freshScatter_row_sum,one_mul]

/-- Scattering dissipates the mean-zero angular energy around its exact
angular mean. This form keeps the coefficient explicit for use in the
root's killed fresh-walk comparison. -/
theorem scatterApply_dissipates {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (f : Port d → ℝ) (c : ℝ)
    (hc : (∑ a, (f a - c)) = 0) :
    p/2 * directionalNormSq (fun a => f a - c) ≤
      directionalNormSq f - directionalNormSq (scatterApply p f) := by
  let g := fun a => f a - c
  have hgc : (∑ a, g a) = 0 := hc
  have hg := scatterApply_meanZero_contract hd hp g hgc
  have hf : directionalNormSq f = directionalNormSq g + (Fintype.card (Port d):ℝ)*c^2 := by
    unfold directionalNormSq
    have he (a : Port d) : f a ^ 2 = g a ^ 2 + 2*c*g a + c^2 := by dsimp [g]; ring
    simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum, hgc, mul_zero,add_zero,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hsc : directionalNormSq (scatterApply p f) =
      directionalNormSq (scatterApply p g) + (Fintype.card (Port d):ℝ)*c^2 := by
    unfold directionalNormSq
    have he (a : Port d) :
        scatterApply p f a ^ 2 = scatterApply p g a ^ 2 + 2*c*scatterApply p g a + c^2 := by
      rw [show scatterApply p g a = scatterApply p f a - c from scatterApply_center _ _ _ _]
      ring
    simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum, scatterApply_sum, hgc, mul_zero,add_zero,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [hf,hsc]
  linarith

/-- The fresh decision differs from straight propagation by a term of
order p times the angular fluctuation, with an explicit squared bound. -/
theorem scatterApply_straight_error {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (f : Port d → ℝ) (c : ℝ)
    (hc : (∑ a, (f a - c)) = 0) :
    directionalNormSq (fun a => scatterApply p f a - f a.opposite) ≤
      4*p^2*directionalNormSq (fun a => f a - c) := by
  let g := fun a => f a - c
  have hgc : (∑ a, g a) = 0 := hc
  let b := p / (Fintype.card (Port d)-1)
  have hcard : (1 : ℝ) ≤ Fintype.card (Port d)-1 := by
    have he : Fintype.card (Port d) = 2*d := by simp [Port,Fintype.card_prod,Nat.mul_comm]
    rw [he,Nat.cast_mul,Nat.cast_ofNat]
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hb : 0 ≤ b := div_nonneg hp.1 (by linarith)
  have hbp : b ≤ p := (div_le_div_of_nonneg_left hp.1 zero_lt_one hcard).trans_eq (div_one _)
  have hs (a : Port d) :
      (scatterApply p f a - f a.opposite)^2 ≤ 2*p^2*(g a.opposite^2 + g a^2) := by
    have he : scatterApply p f a - f a.opposite = -(p*g a.opposite + b*g a) := by
      have h := scatterApply_center p f c a
      change scatterApply p g a = scatterApply p f a - c at h
      rw [scatterApply_formula _ _ _, hgc, zero_sub] at h
      change (1-p)*g a.opposite + b*(-g a) = _ at h
      dsimp [g] at h ⊢
      linarith
    rw [he]
    have h₁ : (p*g a.opposite + b*g a)^2 ≤ 2*((p*g a.opposite)^2 + (b*g a)^2) := by
      nlinarith only [sq_nonneg (p*g a.opposite - b*g a)]
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hbp 2) (sq_nonneg (g a))
    nlinarith only [h₁,h₂]
  calc
    _ ≤ ∑ a, 2*p^2*(g a.opposite^2 + g a^2) := Finset.sum_le_sum fun a _ => hs a
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, directionalNormSq_opposite]
      change 2*p^2*(directionalNormSq g+directionalNormSq g) = _
      ring

end LorentzMirror.Escape.RootLate
