import LorentzMirror.Escape.Retention.ArmComparison
import LorentzMirror.Escape.Retention.FreshAngularGap

namespace LorentzMirror.Retention

open scoped Classical BigOperators

private theorem row_sq_sub_comm (x y : ℝ) : (x-y)^2 = (y-x)^2 := by ring

namespace ExteriorLinks

variable {ι : Type*} [Fintype ι] {d : ℕ} (links : ExteriorLinks ι d)

theorem forwardPull_eq_move (f : ι × Port d → ℝ) (a : ι × Port d) :
    links.forwardPull f a =
      (links.move a).elim 0 (fun z => f (z.1,z.2.opposite)) := rfl

/-- A consecutive row in the actual fixed exterior, with its own
outgoing direction and an exterior killing arm at the last site.
The direction can be either sign and the row can have any positive
length, including lengths created by clipping. -/
structure ArmedRow (N : ℕ) where
  site : Fin N ↪ ι
  direction : Port d
  interior : ∀ (i : Fin N) (hi : i.val+1 < N),
    links.move (site i,direction) = some (site ⟨i.val+1,hi⟩, direction.opposite)
  killing : ∀ (i : Fin N), i.val+1 = N → links.move (site i,direction) = none

namespace ArmedRow

variable {links} {N : ℕ} (r : ArmedRow links N)

private noncomputable def sample (f : ι × Port d → ℝ) (i : ℕ) : ℝ :=
  if hi : i < N then f (r.site ⟨i,hi⟩,r.direction) else 0

private theorem sample_fin (f : ι × Port d → ℝ) (i : Fin N) :
    r.sample f i.val = f (r.site i,r.direction) := by
  simp [sample,i.isLt]

private theorem sample_next (f : ι × Port d → ℝ) (i : Fin N) :
    r.sample f (i.val+1) = links.forwardPull f (r.site i,r.direction) := by
  by_cases h : i.val+1 < N
  · rw [links.forwardPull_eq_move,r.interior i h]
    simp [sample,h,Port.opposite_opposite]
  · have he : i.val+1 = N := by have := i.isLt; omega
    rw [links.forwardPull_eq_move,r.killing i he]
    simp [sample,h]

/-- Spatial transport energy on the actual row controls the entire
directional squared mass on that row. The last transport defect is
exactly the killing-arm term. -/
theorem directional_mass_le (f : ι × Port d → ℝ) :
    (∑ i : Fin N, (f (r.site i,r.direction))^2) ≤ (N : ℝ)^2 *
      ∑ i : Fin N, (f (r.site i,r.direction)-links.forwardPull f (r.site i,r.direction))^2 := by
  have h := line_absorbing_sq_le (r.sample f) N (by simp [sample])
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range] at h
  simpa only [r.sample_fin,r.sample_next,row_sq_sub_comm (links.forwardPull f _) (f _)] using h

/-- Passing from the row direction to any angular mean adds only
the angular variance charged on that same physical row. -/
theorem spatial_mass_le (f : ι × Port d → ℝ) (avg : ι → ℝ) :
    (∑ i : Fin N, (avg (r.site i))^2) ≤
      2*(∑ i : Fin N, (f (r.site i,r.direction)-avg (r.site i))^2) +
      2*(N : ℝ)^2 *
        ∑ i : Fin N, (f (r.site i,r.direction)-links.forwardPull f (r.site i,r.direction))^2 := by
  calc
    _ ≤ ∑ i : Fin N, (2*(f (r.site i,r.direction)-avg (r.site i))^2 +
        2*(f (r.site i,r.direction))^2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (2*f (r.site i,r.direction)-avg (r.site i))]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (r.directional_mass_le f) (by norm_num))

end ArmedRow

end ExteriorLinks

end LorentzMirror.Retention

namespace LorentzMirror.Retention.ExteriorLinks

open scoped Classical BigOperators

variable {ι : Type*} [Fintype ι] {d : ℕ} (links : ExteriorLinks ι d)

/-- A spatial row before its last exterior link. The last link need
not kill when only variation along an interior row is being estimated. -/
structure TransportRow (N : ℕ) where
  site : Fin N ↪ ι
  direction : Port d
  interior : ∀ (i : Fin N) (hi : i.val+1 < N),
    links.move (site i,direction) = some (site ⟨i.val+1,hi⟩, direction.opposite)

namespace TransportRow

variable {links} {N : ℕ} (r : TransportRow links N)

private noncomputable def sample (f : ι × Port d → ℝ) (i : ℕ) : ℝ :=
  if hi : i < N then f (r.site ⟨i,hi⟩,r.direction)
  else if he : 0 < N then links.forwardPull f (r.site ⟨N-1,by omega⟩,r.direction)
  else 0

private theorem sample_fin (f : ι × Port d → ℝ) (i : Fin N) :
    r.sample f i.val = f (r.site i,r.direction) := by
  simp [sample,i.isLt]

private theorem sample_next (f : ι × Port d → ℝ) (i : Fin N) :
    r.sample f (i.val+1) = links.forwardPull f (r.site i,r.direction) := by
  by_cases h : i.val+1 < N
  · rw [links.forwardPull_eq_move,r.interior i h]
    simp [sample,h,Port.opposite_opposite]
  · have hp : 0 < N := i.isLt.pos
    have he : N-1 = i.val := by have := i.isLt; omega
    simp only [sample,h,dite_eq_right, hp,dite_eq_left]
    have hh : (⟨N-1,by omega⟩ : Fin N) = i := Fin.ext he
    simpa only [hh,dite_false]

/-- Pointwise comparison with the mean of the directional component
on an actual straight row. -/
theorem directional_mean_sq_le (f : ι × Port d → ℝ) (i : Fin N) :
    ((∑ j : Fin N, f (r.site j,r.direction))/(N : ℝ)-f (r.site i,r.direction))^2 ≤
      (N : ℝ)*∑ j : Fin N, (f (r.site j,r.direction)-links.forwardPull f (r.site j,r.direction))^2 := by
  have hn : (Finset.univ : Finset (Fin N)).Nonempty := ⟨i,Finset.mem_univ _⟩
  let E := (N : ℝ)*∑ j : Fin N,
    (f (r.site j,r.direction)-links.forwardPull f (r.site j,r.direction))^2
  have hh (j : Fin N) (_ : j ∈ Finset.univ) : (f (r.site j,r.direction)-f (r.site i,r.direction))^2 ≤ E := by
    have h := line_difference_sq_le (r.sample f) j.isLt.le i.isLt.le
    rw [← Fin.sum_univ_eq_sum_range] at h
    simpa only [E,r.sample_fin,r.sample_next,row_sq_sub_comm (links.forwardPull f _) (f _)] using h
  have h := faceAverage_sub_sq_le Finset.univ hn (fun j => f (r.site j,r.direction))
    (f (r.site i,r.direction)) (fun _ => E) hh
  simp only [Finset.card_univ,Fintype.card_fin,Finset.sum_const,nsmul_eq_mul] at h
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast i.isLt.pos.ne'
  rwa [mul_comm (N : ℝ) E,mul_div_cancel_right₀ E hN] at h

end TransportRow

end LorentzMirror.Retention.ExteriorLinks
