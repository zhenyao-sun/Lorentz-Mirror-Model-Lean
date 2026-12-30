import LorentzMirror.Escape.Retention.PlaneProbeFlights

namespace LorentzMirror.Retention

open scoped Classical BigOperators

/-- One transverse turn chooses either sign on an axis distinct from
the present one. This is the normalized direction factor of the
actual fresh scattering law. -/
noncomputable def transverseDirection {d : ℕ} (a b : Port d) : ℝ :=
  if b.1 ≠ a.1 then 1/(2*((d : ℝ)-1)) else 0

theorem freshScatter_transverseDirection {d : ℕ} (hd : 2 ≤ d) (p : ℝ) (a b : Port d)
    (h : b.1 ≠ a.1) :
    freshScatter p a.opposite b = freshTransverseProb d p * transverseDirection a b := by
  have hden : ((d : ℝ)-1) ≠ 0 := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [freshScatter_transverse_factor hd p a b h,transverseDirection,ite_eq_left h]
  field_simp

theorem transverseDirection_sum {d : ℕ} (hd : 2 ≤ d) (a : Port d) :
    ∑ b, transverseDirection a b = 1 := by
  have hdR : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  rw [Fintype.sum_prod_type]
  simp only [transverseDirection]
  have he (i : Fin d) : (∑ s : Bool, if i ≠ a.1 then 1/(2*((d : ℝ)-1)) else 0) =
      if i ≠ a.1 then 1/((d : ℝ)-1) else 0 := by
    by_cases h : i = a.1
    · simp [h]
    · simp [h,Finset.sum_const,nsmul_eq_mul]
      ring
  simp_rw [he]
  rw [← Finset.sum_erase_add (s := Finset.univ) (f := fun i : Fin d =>
    if i ≠ a.1 then 1/((d : ℝ)-1) else 0) (Finset.mem_univ a.1)]
  simp only [ne_eq,not_true_eq_false,ite_false,add_zero]
  rw [Finset.sum_congr rfl (g := fun _ => 1/((d : ℝ)-1))
    (fun i hi => ite_eq_left (Finset.ne_of_mem_erase hi)),Finset.sum_const,nsmul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ a.1),Finset.card_univ,Fintype.card_fin,
    Nat.cast_sub (by omega),Nat.cast_one]
  rw [one_div]
  exact mul_inv_cancel₀ (sub_ne_zero.mpr hdR.ne.symm)

/-- A missing prescribed axis is hit with probability exactly
`1/(d-1)` at the next transverse turn. -/
theorem transverseDirection_hit {d : ℕ} (hd : 2 ≤ d) (a : Port d) (z : Fin d)
    (hz : z ≠ a.1) :
    (∑ b, if b.1 = z then transverseDirection a b else 0) = 1/((d : ℝ)-1) := by
  rw [Fintype.sum_prod_type]
  change (∑ i : Fin d, ∑ s : Bool, if i = z then transverseDirection a (i,s) else 0) = _
  have he (i : Fin d) :
      (∑ s : Bool, if i = z then transverseDirection a (i,s) else 0) =
        if i = z then 1/((d : ℝ)-1) else 0 := by
    by_cases hi : i = z
    · subst i
      simp [transverseDirection,hz,Finset.sum_const,nsmul_eq_mul]
      ring
    · simp [hi]
  simp_rw [he]
  simp

/-- Unnormalized probability of avoiding a fixed coordinate axis
on the next `n` transverse choices of the actual direction law. -/
noncomputable def transverseAvoid {d : ℕ} (z : Fin d) : ℕ → Port d → ℝ
  | 0, _ => 1
  | n+1, a => ∑ b, if b.1 = z then 0 else transverseDirection a b * transverseAvoid z n b

theorem transverseAvoid_eq_pow {d : ℕ} (hd : 2 ≤ d) (z : Fin d)
    (a : Port d) (ha : a.1 ≠ z) (n : ℕ) :
    transverseAvoid z n a = (1-1/((d : ℝ)-1))^n := by
  induction n generalizing a with
  | zero => simp [transverseAvoid]
  | succ n ih =>
    rw [transverseAvoid]
    have h (b : Port d) :
        (if b.1 = z then 0 else transverseDirection a b * transverseAvoid z n b) =
          (if b.1 = z then 0 else transverseDirection a b)*(1-1/((d : ℝ)-1))^n := by
      by_cases hb : b.1 = z
      · simp [hb]
      · simp [hb,ih b hb]
    simp_rw [h,← Finset.sum_mul]
    have he (b : Port d) :
        (if b.1 = z then 0 else transverseDirection a b) =
          transverseDirection a b - (if b.1 = z then transverseDirection a b else 0) := by
      split <;> simp
    simp_rw [he,Finset.sum_sub_distrib,transverseDirection_sum hd,
      transverseDirection_hit hd a z ha.symm,pow_succ']

/-- With any initial velocity, the first turn can be discarded for
an upper bound on the chance of missing an axis. -/
theorem transverseAvoid_succ_le {d : ℕ} (hd : 2 ≤ d) (z : Fin d) (a : Port d) (n : ℕ) :
    transverseAvoid z (n+1) a ≤ (1-1/((d : ℝ)-1))^n := by
  have hscale : (1 : ℝ) ≤ (d : ℝ)-1 := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hprob : 0 ≤ 1-1/((d : ℝ)-1) := sub_nonneg.mpr (div_le_one_of_le₀ hscale (by linarith))
  rw [transverseAvoid]
  calc
    _ ≤ ∑ b, transverseDirection a b * (1-1/((d : ℝ)-1))^n := by
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hb : b.1 = z
      · rw [ite_eq_left hb]
        unfold transverseDirection
        split <;> positivity
      · rw [ite_eq_right hb,transverseAvoid_eq_pow hd z b hb]
    _ = _ := by rw [← Finset.sum_mul,transverseDirection_sum hd,one_mul]

end LorentzMirror.Retention
