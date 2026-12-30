import LorentzMirror.Escape.Coefficient.WordBounds
import Mathlib.Analysis.SpecialFunctions.Exp

open Finset

namespace LorentzMirror.Escape.Coefficient

noncomputable section

private theorem signedMass_halfRate_le {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (x : ℤ) :
    signedMass t x ≤ 2 * signedMass (t/2) x * Real.exp (-(t/2) * ((x.natAbs - 1 : ℕ) : ℝ)) := by
  by_cases hx : x = 0
  · simp [signedMass,hx]
  let h := 1 - t/2
  have hh : 0 ≤ h := by dsimp [h]; linarith
  have hx' : 1 - t ≤ h * Real.exp (-(t/2)) := by
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(t/2))) hh
    dsimp [h] at he ⊢
    nlinarith [sq_nonneg (t/2)]
  let m := x.natAbs-1
  have hp := pow_le_pow_left₀ (sub_nonneg.mpr ht1) hx' m
  have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ t/2 by positivity)
  simp only [mul_pow, ← Real.exp_nat_mul] at hp'
  unfold signedMass
  simp only [hx, if_false]
  change t / 2 * (1-t)^m ≤ 2 * (t / 2 / 2 * h^m) * Real.exp (-(t/2) * (m : ℝ))
  rw [mul_comm (-(t/2)) (m : ℝ)]
  convert hp' using 1 <;> ring

/-- Decreasing the turn parameter by half dominates long signed words by
an exponentially small factor in their total excess length. -/
theorem wordMass_halfRate_le {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) {n : ℕ}
    (v : Fin n → ℤ) :
    wordMass t v ≤ 2^n * wordMass (t/2) v *
      Real.exp (-(t/2) * ((∑ i, ((v i).natAbs-1) : ℕ) : ℝ)) := by
  unfold wordMass
  have hp := prod_le_prod₀ (s := (univ : Finset (Fin n)))
    (fun i _ => signedMass_nonneg ht ht1 (v i))
    (fun i _ => signedMass_halfRate_le ht ht1 (v i))
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← Real.exp_sum,
    ← mul_sum,Nat.cast_sum] using hp

/-- Exceeding length M+n has a uniform exponential cost in M. The bound can
be restricted to closed words and multiplied by nonnegative offset weights. -/
theorem wordMass_long_le {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) {n M : ℕ}
    (v : Fin n → ℤ) (hM : M + n ≤ ∑ i, (v i).natAbs) :
    wordMass t v ≤ 2^n * wordMass (t/2) v * Real.exp (-(t/2) * (M : ℝ)) := by
  have hcard : ((univ : Finset (Fin n)).card) = n := by simp
  have hsum : (∑ i, (v i).natAbs) ≤ (∑ i, ((v i).natAbs - 1)) + n := by
    have h := sum_le_sum (s := (univ : Finset (Fin n)))
      (fun i _ => show (v i).natAbs ≤ (v i).natAbs - 1 + 1 by omega)
    simpa [sum_add_distrib,hcard] using h
  have hle : M ≤ ∑ i, ((v i).natAbs - 1) := by omega
  apply (wordMass_halfRate_le ht ht1 v).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity)
    (wordMass_nonneg (show 0 ≤ t/2 by positivity) (show t/2 ≤ 1 by linarith) v))
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by exact_mod_cast hle) (by linarith))


theorem closedWord_longMass_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (k M : ℕ) :
    (∑' v : {v : Fin (k+1) → ℤ // wordTotal v = 0},
      if M + (k+1) ≤ ∑ i, (v.val i).natAbs then wordMass t v.val else 0) ≤
      2^(k+1) * Real.exp (-(t/2) * M) * (t/4) := by
  classical
  let C := {v : Fin (k+1) → ℤ // wordTotal v = 0}
  let f := fun v : C => if M + (k+1) ≤ ∑ i, (v.val i).natAbs then wordMass t v.val else 0
  let a := (2 : ℝ)^(k+1) * Real.exp (-(t/2) * M)
  let g := fun v : C => a * wordMass (t/2) v.val
  have hp : 0 < t/2 := by positivity
  have hp' : t/2 ≤ 1 := by linarith
  have hg₀ (v : C) : 0 ≤ g v := mul_nonneg (by dsimp [a]; positivity) (wordMass_nonneg hp.le hp' _)
  have hg : Summable g := ((wordMass_hasSum hp hp' (k+1)).summable.subtype
    (wordTotal · = 0)).mul_left a
  have hfg (v : C) : f v ≤ g v := by
    dsimp only [f,g,a]
    split
    · simpa only [mul_right_comm] using wordMass_long_le ht.le ht1 v.val (by assumption)
    · exact hg₀ v
  have hf : Summable f := Summable.of_nonneg_of_le
    (fun v => by dsimp only [f]; split; exact wordMass_nonneg ht.le ht1 _; exact le_rfl) hfg hg
  refine (hf.tsum_le_tsum hfg hg).trans ?_
  change (∑' v : C, a * wordMass (t/2) v.val) ≤ a * (t/4)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left
    (by convert closedWord_mass_le hp hp' k using 1 <;> ring) (by dsimp [a]; positivity)

/-- The analogous bound with a positive distinguished run and its offset
uses the uniform quarter-moment bound at half the turn rate. -/
theorem closedWord_longOffsetMass_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (k M : ℕ) :
    (∑' v : {v : Fin (k+2) → ℤ // wordTotal v = 0},
      if M + (k+2) ≤ ∑ i, (v.val i).natAbs then
        ∑ _ : Fin (if 0 < v.val 0 then (v.val 0).natAbs else 0), wordMass t v.val
      else 0) ≤ 2^(k+2) * Real.exp (-(t/2) * M) * (1/4) := by
  classical
  let C := {v : Fin (k+2) → ℤ // wordTotal v = 0}
  let off := fun v : C => (if 0 < v.val 0 then (v.val 0).natAbs else 0)
  let f := fun v : C => if M + (k+2) ≤ ∑ i, (v.val i).natAbs then
    (off v : ℝ) * wordMass t v.val else 0
  let a := (2 : ℝ)^(k+2) * Real.exp (-(t/2) * M)
  let g := fun v : C => a * ((off v : ℝ) * wordMass (t/2) v.val)
  have hp : 0 < t/2 := by positivity
  have hp' : t/2 ≤ 1 := by linarith
  have hg₀ (v : C) : 0 ≤ g v :=
    mul_nonneg (by dsimp [a]; positivity) (mul_nonneg (by positivity) (wordMass_nonneg hp.le hp' _))
  have hbound (v : C) : g v ≤ a * (((v.val 0).natAbs : ℝ) * wordMass (t/2) v.val) := by
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ?_ (wordMass_nonneg hp.le hp' _)) (by dsimp [a]; positivity)
    change (off v : ℝ) ≤ _
    dsimp only [off]
    split <;> simp
  have hg : Summable g := Summable.of_nonneg_of_le hg₀ hbound
    (((wordMass_weightedFirst_summable hp hp' (k+1)).subtype
      (wordTotal · = 0)).mul_left a)
  have hfg (v : C) : f v ≤ g v := by
    dsimp only [f,g]
    split
    · have h := wordMass_long_le ht.le ht1 v.val (by assumption)
      have heq : 2^(k+2) * wordMass (t/2) v.val * Real.exp (-(t/2) * M) =
          a * wordMass (t/2) v.val := by unfold a; ring
      rw [heq] at h
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    · exact hg₀ v
  have hf : Summable f := Summable.of_nonneg_of_le
    (fun v => by dsimp only [f]; split; exact mul_nonneg (by positivity) (wordMass_nonneg ht.le ht1 _); exact le_rfl)
    hfg hg
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    ((hf.tsum_le_tsum hfg hg).trans (show (∑' v, g v) ≤ a * (1/4) by
      simp only [g,tsum_mul_left]
      apply mul_le_mul_of_nonneg_left _ (by dsimp [a]; positivity)
      simpa only [off,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
        closedWord_offsetMass_le hp hp' k))

end

end LorentzMirror.Escape.Coefficient
