import LorentzMirror.Escape.RootLate.RowEnergy

open scoped BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Retention

variable {d B : ℕ} (hB : 0 < B) (j : Fin d)
  (order : Fin B ≃ Fin B)

def rowPoint (r : Row hB j) (k : Fin B) : Grid d B :=
  Function.update r.val j (order k)

private def asIndex (B : ℕ) (hB : 0 < B) (k : ℕ) : Fin B :=
  ⟨k % B,Nat.mod_lt _ hB⟩

theorem rowPoint_traverse_sum (r : Row hB j) (F : Grid d B → ℝ) :
    ∑ k : Fin B, F (rowPoint hB j order r k) =
      ∑ k : Fin B, F (Function.update r.val j k) :=
  Fintype.sum_equiv order _ _ (fun _ => rfl)

theorem grid_traverse_rows_sum (F : Grid d B → ℝ) :
    ∑ x, F x = ∑ r : Row hB j, ∑ k : Fin B, F (rowPoint hB j order r k) := by
  simp_rw [rowPoint_traverse_sum hB j order]
  exact sum_grid_rows hB j F

/-- Discrete transport on one row. The straight component is followed
in its signed order. The boundary transition is left completely free. -/
theorem transport_row_variance (L : ExteriorLinks (Grid d B) d) (f : Grid d B × Port d → ℝ)
    (u : Port d) (r : Row hB j)
    (hmove : ∀ k : Fin B, ∀ hk : k.val+1 < B,
      straightPull L f (rowPoint hB j order r k,u) =
        f (rowPoint hB j order r ⟨k.val+1,hk⟩,u)) :
    (∑ k : Fin B,
      (f (rowPoint hB j order r k,u) -
        rowMean (fun x => f (x,u)) j (rowPoint hB j order r k))^2) ≤
      (B:ℝ)^2 * ∑ k : Fin B,
        (f (rowPoint hB j order r k,u)-straightPull L f (rowPoint hB j order r k,u))^2 := by
  let v := fun k => f (rowPoint hB j order r (asIndex B hB k),u)
  let E := ∑ k : Fin B, (f (rowPoint hB j order r k,u) -
      straightPull L f (rowPoint hB j order r k,u))^2
  have hv (k : Fin B) : v k.val = f (rowPoint hB j order r k,u) := by
    have he : asIndex B hB k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
    simp [v,he]
  have henergy : (∑ k ∈ Finset.range (B-1), (v (k+1) - v k)^2) ≤ E := by
    let G := fun k => (f (rowPoint hB j order r (asIndex B hB k),u) -
      straightPull L f (rowPoint hB j order r (asIndex B hB k),u))^2
    have hE : E = ∑ k ∈ Finset.range B, G k := by
      calc
        E = ∑ k : Fin B, G k.val := by
          apply Finset.sum_congr rfl
          intro k _
          have he : asIndex B hB k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
          simp [G,he]
        _ = _ := Fin.sum_univ_eq_sum_range G B
    rw [hE]
    apply le_trans (Finset.sum_le_sum (g := G) ?_)
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_mono (Nat.sub_le _ _)
      · exact fun _ _ _ => sq_nonneg _
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      have hk₁ : k+1 < B := by omega
      have hm := hmove ⟨k,by omega⟩ hk₁
      have he : asIndex B hB k = ⟨k,by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      have he' : asIndex B hB (k+1) = ⟨k+1,hk₁⟩ := Fin.ext (Nat.mod_eq_of_lt hk₁)
      simp only [v,G,he,he',hm]
      apply le_of_eq
      ring
  have hmean (k : Fin B) : rowMean (fun x => f (x,u)) j (rowPoint hB j order r k) =
      (∑ i ∈ Finset.range B, v i) / B := by
    unfold rowPoint
    rw [rowMean_update]
    change (∑ i : Fin B, f (Function.update r.val j i,u)) / B = _
    congr 1
    rw [← rowPoint_traverse_sum hB j order r (fun x => f (x,u)),← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => (hv i).symm
  calc
    _ ≤ ∑ _ : Fin B, ((B:ℝ)*E) := by
      apply Finset.sum_le_sum
      intro k _
      rw [hmean,← hv]
      have hh := LorentzMirror.Moments.line_sq_mean_deviation_le (B-1) v
        (show k.val ≤ B-1 by have := k.isLt; omega)
      have hwidth : B-1+1 = B := by omega
      have hwidth' : (↑(B-1):ℝ)+1 = B := by exact_mod_cast hwidth
      rw [hwidth,hwidth'] at hh
      refine hh.trans (mul_le_mul ?_ henergy (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
      exact_mod_cast Nat.sub_le B 1
    _ = _ := by simp [E,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_two,mul_assoc]

/-- With an arm on the row's final outgoing port the entire row's second
moment is controlled by its straight transport energy. -/
theorem transport_row_grounded (L : ExteriorLinks (Grid d B) d) (f : Grid d B × Port d → ℝ)
    (u : Port d) (r : Row hB j)
    (hmove : ∀ k : Fin B, ∀ hk : k.val+1 < B,
      straightPull L f (rowPoint hB j order r k,u) =
        f (rowPoint hB j order r ⟨k.val+1,hk⟩,u))
    (hkill : straightPull L f (rowPoint hB j order r ⟨B-1,by omega⟩,u) = 0) :
    (∑ k : Fin B, f (rowPoint hB j order r k,u)^2) ≤
      (B:ℝ)^2 * ∑ k : Fin B,
        (f (rowPoint hB j order r k,u)-straightPull L f (rowPoint hB j order r k,u))^2 := by
  classical
  let v := fun k => if hk : k < B then f (rowPoint hB j order r ⟨k,hk⟩,u) else 0
  have hz : v B = 0 := by simp [v]
  have hh := row_ground_variance B v hz
  simp_rw [← Fin.sum_univ_eq_sum_range] at hh
  have he (k : Fin B) : (v (k.val+1)-v k.val)^2 =
      (f (rowPoint hB j order r k,u)-straightPull L f (rowPoint hB j order r k,u))^2 := by
    have hval : v k.val = f (rowPoint hB j order r k,u) := dif_pos k.isLt
    by_cases hk : k.val+1 < B
    · rw [hval, show v (k.val+1) = f (rowPoint hB j order r ⟨k.val+1,hk⟩,u) from dif_pos hk,
        hmove k hk]
      ring
    · have hv : k = ⟨B-1,by omega⟩ := Fin.ext (by change k.val = B-1; have := k.isLt; omega)
      have hh : straightPull L f (rowPoint hB j order r k,u) = 0 := by rw [hv]; exact hkill
      rw [hval, show v (k.val+1) = 0 from dif_neg hk, hh]
      ring
  have hvals (k : Fin B) : v k.val = f (rowPoint hB j order r k,u) := dif_pos k.isLt
  simp_rw [he,hvals] at hh
  exact hh

end LorentzMirror.Escape.RootLate
