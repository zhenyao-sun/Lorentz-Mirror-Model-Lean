import LorentzMirror.Escape.Retention.LineTelescoping

namespace LorentzMirror.Retention

open scoped Classical BigOperators

/-- Compare the mean of the whole box to the values on rows with
killing arms. Only the ratio of the box volume to the illuminated
volume appears in the bound. -/
theorem sq_mass_le_variance_and_arm_rows {X : Type*} [Fintype X]
    (f : X → ℝ) (rows : Finset X) (hrows : rows.Nonempty) :
    let N : ℝ := Fintype.card X
    let m := (∑ x, f x)/N
    let ratio := N/(rows.card : ℝ)
    (∑ x, (f x)^2) ≤ (1+2*ratio)*(∑ x, (f x-m)^2) + 2*ratio*(∑ x ∈ rows, (f x)^2) := by
  intro N m ratio
  have hr : (0 : ℝ) < rows.card := by exact_mod_cast hrows.card_pos
  have hx : Nonempty X := ⟨hrows.choose⟩
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos (α := X))
  let V := ∑ x, (f x-m)^2
  let E := ∑ x ∈ rows, (f x)^2
  have hmean : (∑ x, (f x-m)) = 0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    change _ - N * (_/N) = 0
    field_simp
    ring
  have hf : (∑ x, (f x)^2) = V+N*m^2 := by
    calc
      _ = ∑ x, ((f x-m)^2+(2*m*(f x-m)+m^2)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hmean,
          mul_zero,zero_add,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  have hm : (rows.card : ℝ)*m^2 ≤ 2*V+2*E := by
    have hpt (x : X) : m^2 ≤ 2*(f x-m)^2+2*(f x)^2 := by
      nlinarith only [sq_nonneg (2*f x-m)]
    have hs := Finset.sum_le_sum (s := rows) fun x _ => hpt x
    rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hs
    have hle : (∑ x ∈ rows, (f x-m)^2) ≤ V :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    linarith only [hs,hle]
  have hmul : N*m^2 ≤ ratio*(2*V+2*E) := by
    have hm' : m^2 ≤ (2*V+2*E)/(rows.card : ℝ) :=
      (le_div_iff₀ hr).mpr (by simpa only [mul_comm (m^2)] using hm)
    refine (mul_le_mul_of_nonneg_left hm' hN.le).trans_eq ?_
    dsimp [ratio]
    ring
  change _ ≤ (1+2*ratio)*V + 2*ratio*E
  rw [hf]
  linarith only [hmul]

/-- If each clipped triple has a uniform arm capacity, a lower bound
on all distinct first-entry arms forces many triples to have the
desired arm threshold. -/
theorem armRich_card_mul_le {I : Type*} [Fintype I] (arms : I → ℝ) (threshold cap : ℝ)
    (ht : 0 ≤ threshold) (hc : ∀ i, arms i ≤ cap) :
    (∑ i, arms i) ≤
      cap*((Finset.univ.filter (fun i => threshold ≤ arms i)).card : ℝ) +
      threshold*(Fintype.card I : ℝ) := by
  have hh (i : I) : arms i ≤ (if threshold ≤ arms i then cap else 0) + threshold := by
    by_cases h : threshold ≤ arms i
    · simp only [h,ite_true]
      linarith [hc i]
    · simp only [h,ite_false,zero_add]
      exact (lt_of_not_ge h).le
  calc
    _ ≤ ∑ i, ((if threshold ≤ arms i then cap else 0) + threshold) :=
      Finset.sum_le_sum fun i _ => hh i
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
        ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      ring

end LorentzMirror.Retention
