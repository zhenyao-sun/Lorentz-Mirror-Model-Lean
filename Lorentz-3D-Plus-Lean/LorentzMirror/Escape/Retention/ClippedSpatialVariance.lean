import LorentzMirror.Escape.Retention.PhysicalArmRow
import LorentzMirror.Escape.Retention.ClippedCoordinateVariance

namespace LorentzMirror.Retention

open scoped Classical BigOperators

namespace ExteriorLinks

variable {d : ℕ} {width : Fin d → ℕ} (links : ExteriorLinks (ClippedGrid width) d)

/-- Every strictly interior step in the clipped rectangle is physical.
Exterior links and killing remain unrestricted on its boundary. -/
def ClippedInteriorSteps : Prop :=
  ∀ (i : Fin d) (x : ClippedGrid width) (hx : (x i).val+1 < width i),
    links.move (x,(i,true)) =
      some (Function.update x i ⟨(x i).val+1,hx⟩,(i,false))

/-- Interior consistency of a transport value restricted from a
possibly larger system of boxes. Values on the boundary can be
values from other boxes, or zero at a killing arm. -/
def ClippedPullSteps (f g : ClippedGrid width × Port d → ℝ) : Prop :=
  ∀ (i : Fin d) (x : ClippedGrid width) (hx : (x i).val+1 < width i),
    g (x,(i,true)) = f (Function.update x i ⟨(x i).val+1,hx⟩,(i,true))

theorem ClippedInteriorSteps.pullSteps (hstep : links.ClippedInteriorSteps)
    (f : ClippedGrid width × Port d → ℝ) : ClippedPullSteps f (links.forwardPull f) := by
  intro i x hx
  rw [links.forwardPull_eq_move,hstep i x hx]
  simp [Port.opposite]

private noncomputable def rowValues {N : ℕ} (f g : Fin N → ℝ) (j : ℕ) : ℝ :=
  if h : j < N then f ⟨j,h⟩ else if hN : 0 < N then g ⟨N-1,by omega⟩ else 0

private theorem rowValues_next {N : ℕ} (f g : Fin N → ℝ)
    (hg : ∀ (i : Fin N) (hi : i.val+1 < N), g i = f ⟨i.val+1,hi⟩) (i : Fin N) :
    rowValues f g (i.val+1) = g i := by
  by_cases h : i.val+1 < N
  · simp [rowValues,h,hg i h]
  · have hN : 0 < N := i.isLt.pos
    have he : (⟨N-1,by omega⟩ : Fin N) = i := by
      apply Fin.ext
      change N-1 = i.val
      have hi := i.isLt
      omega
    simp [rowValues,h,hN,he]

private theorem rowValues_mean_sq_le {N : ℕ} (f g : Fin N → ℝ)
    (hg : ∀ (i : Fin N) (hi : i.val+1 < N), g i = f ⟨i.val+1,hi⟩) (i : Fin N) :
    ((∑ j : Fin N, f j)/(N : ℝ)-f i)^2 ≤ (N : ℝ)*∑ j : Fin N, (f j-g j)^2 := by
  have hn : (Finset.univ : Finset (Fin N)).Nonempty := ⟨i,Finset.mem_univ _⟩
  let E := (N : ℝ)*∑ j : Fin N, (f j-g j)^2
  have hh (j : Fin N) (_ : j ∈ Finset.univ) : (f j-f i)^2 ≤ E := by
    have h := line_difference_sq_le (rowValues f g) j.isLt.le i.isLt.le
    rw [← Fin.sum_univ_eq_sum_range] at h
    have hs (x y : ℝ) : (x-y)^2 = (y-x)^2 := by ring
    simpa only [E,rowValues_next f g hg,hs (g _) (f _),
      show ∀ q : Fin N, rowValues f g q.val = f q from fun q => by simp [rowValues,q.isLt]] using h
  have h := faceAverage_sub_sq_le Finset.univ hn f (f i) (fun _ => E) hh
  simp only [Finset.card_univ,Fintype.card_fin,Finset.sum_const,nsmul_eq_mul] at h
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast i.isLt.pos.ne'
  rwa [mul_comm (N : ℝ) E,mul_div_cancel_right₀ E hN] at h

private theorem rowValues_mass_le {N : ℕ} (f g a : Fin N → ℝ)
    (hg : ∀ (i : Fin N) (hi : i.val+1 < N), g i = f ⟨i.val+1,hi⟩)
    (hk : ∀ (i : Fin N), i.val+1 = N → g i = 0) :
    (∑ i : Fin N, (a i)^2) ≤ 2*(∑ i : Fin N, (f i-a i)^2) +
      2*(N : ℝ)^2*(∑ i : Fin N, (f i-g i)^2) := by
  have hN : rowValues f g N = 0 := by
    by_cases h : 0 < N
    · have hz := hk ⟨N-1,by omega⟩ (by change N-1+1 = N; omega)
      simp [rowValues,h,hz]
    · simp [rowValues,h]
  have h := line_absorbing_sq_le (rowValues f g) N hN
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range] at h
  have hs (x y : ℝ) : (x-y)^2 = (y-x)^2 := by ring
  have hdir : (∑ i : Fin N, (f i)^2) ≤ (N : ℝ)^2*(∑ i : Fin N, (f i-g i)^2) := by
    simpa only [rowValues_next f g hg,hs (g _) (f _),
      show ∀ q : Fin N, rowValues f g q.val = f q from fun q => by simp [rowValues,q.isLt]] using h
  calc
    _ ≤ ∑ i : Fin N, (2*(f i-a i)^2+2*(f i)^2) := Finset.sum_le_sum fun i _ => by
      nlinarith only [sq_nonneg (2*f i-a i)]
    _ = 2*(∑ i : Fin N, (f i-a i)^2)+2*(∑ i : Fin N, (f i)^2) := by
      rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
    _ ≤ _ := by rw [mul_assoc]; gcongr

private theorem clipped_row_pull_steps (f g : ClippedGrid width × Port d → ℝ)
    (hstep : ClippedPullSteps f g) (i : Fin d) (x : ClippedGrid width)
    (j : Fin (width i)) (hj : j.val+1 < width i) :
    g (Function.update x i j,(i,true)) = f (Function.update x i ⟨j.val+1,hj⟩,(i,true)) := by
  have hpos : ((Function.update x i j) i).val+1 < width i := by simpa using hj
  simpa [Function.update_idem] using hstep i (Function.update x i j) hpos

/-- Updating one coordinate and remembering its old value is a
bijection on the grid times its interval. -/
private theorem sum_axis_update (i : Fin d) (f : ClippedGrid width → ℝ) :
    (∑ x : ClippedGrid width, ∑ j : Fin (width i), f (Function.update x i j)) =
      (width i : ℝ) * ∑ x, f x := by
  classical
  let toggle (a : ClippedGrid width × Fin (width i)) := (Function.update a.1 i a.2,a.1 i)
  have ht : Function.Involutive toggle := by
    intro x
    apply Prod.ext
    · funext j
      by_cases hj : j = i <;> simp [toggle,hj,Function.update_of_ne]
    · simp [toggle]
  let e := ht.toPerm toggle
  have he := Equiv.sum_comp e (fun x : ClippedGrid width × Fin (width i) => f x.1)
  change (∑ a : ClippedGrid width × Fin (width i), f (Function.update a.1 i a.2)) = ∑ a : ClippedGrid width × Fin (width i), f a.1 at he
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at he
  exact he

/-- The spatial variance of an angular test mean on the physical
rectangular cells is controlled by angular variation and the squared
forward transport defect. Only the positive direction on each
axis is needed for this part of the estimate. -/
theorem clipped_spatial_variance_of_pull (hwidth : ∀ i, 0 < width i)
    (f g : ClippedGrid width × Port d → ℝ) (hstep : ClippedPullSteps f g) (a : ClippedGrid width → ℝ) :
    (∑ x, (a x-(∑ y, a y)/(Fintype.card (ClippedGrid width) : ℝ))^2) ≤
      (4*(d : ℝ)) * (∑ i : Fin d,
        ((∑ x, (f (x,(i,true))-a x)^2) +
          (width i : ℝ)^2 * (∑ x, (f (x,(i,true))-g (x,(i,true)))^2))) := by
  let z (i : Fin d) (x : ClippedGrid width) :=
    (∑ j : Fin (width i), f (Function.update x i j,(i,true))) / (width i : ℝ)
  have hconst (i : Fin d) (x : ClippedGrid width) (j : Fin (width i)) :
      z i (Function.update x i j) = z i x := by
    simp [z, Function.update_idem]
  have hrow (i : Fin d) (x : ClippedGrid width) :
      (z i x-f (x,(i,true)))^2 ≤ (width i : ℝ)*∑ j : Fin (width i),
        (f (Function.update x i j,(i,true))-
          g (Function.update x i j,(i,true)))^2 := by
    have ht := rowValues_mean_sq_le
      (fun j => f (Function.update x i j,(i,true))) (fun j => g (Function.update x i j,(i,true)))
      (clipped_row_pull_steps f g hstep i x) (x i)
    change ((∑ j : Fin (width i), f (Function.update x i j,(i,true)))/(width i : ℝ) -
      f (Function.update x i (x i),(i,true)))^2 ≤
       (width i : ℝ)*∑ j : Fin (width i), (f (Function.update x i j,(i,true)) -
         g (Function.update x i j,(i,true)))^2 at ht
    rwa [Function.update_eq_self] at ht
  have hsum (i : Fin d) :
      (∑ x, (a x-z i x)^2) ≤ 2*((∑ x, (f (x,(i,true))-a x)^2) +
        (width i : ℝ)^2*(∑ x, (f (x,(i,true))-g (x,(i,true)))^2)) := by
    calc
      _ ≤ ∑ x, (2*(f (x,(i,true))-a x)^2 + 2*((width i : ℝ)*∑ j : Fin (width i),
        (f (Function.update x i j,(i,true))-
          g (Function.update x i j,(i,true)))^2)) := by
        refine Finset.sum_le_sum fun x _ => ?_
        nlinarith only [hrow i x,sq_nonneg (a x-2*f (x,(i,true))+z i x)]
      _ = _ := by
        simp only [Finset.sum_add_distrib,← Finset.mul_sum]
        rw [sum_axis_update i (fun x => (f (x,(i,true))-g (x,(i,true)))^2)]
        ring
  refine (clipped_coordinate_variance hwidth a z hconst).trans ?_
  calc
    _ ≤ (2*(d : ℝ)) * ∑ i : Fin d, 2*((∑ x, (f (x,(i,true))-a x)^2) +
        (width i : ℝ)^2*(∑ x, (f (x,(i,true))-g (x,(i,true)))^2)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hsum i) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- The same variance estimate using the actual pull on one box. -/
theorem clipped_spatial_variance (hwidth : ∀ i, 0 < width i) (hstep : links.ClippedInteriorSteps)
    (f : ClippedGrid width × Port d → ℝ) (a : ClippedGrid width → ℝ) :
    (∑ x, (a x-(∑ y, a y)/(Fintype.card (ClippedGrid width) : ℝ))^2) ≤
      (4*(d : ℝ)) * (∑ i : Fin d,
        ((∑ x, (f (x,(i,true))-a x)^2) +
          (width i : ℝ)^2 * (∑ x, (f (x,(i,true))-links.forwardPull f (x,(i,true)))^2))) :=
  clipped_spatial_variance_of_pull hwidth f (links.forwardPull f)
    (ClippedInteriorSteps.pullSteps links hstep f) a


end ExteriorLinks

end LorentzMirror.Retention

namespace LorentzMirror.Retention.ExteriorLinks

open scoped Classical BigOperators

variable {d : ℕ} {width : Fin d → ℕ} (links : ExteriorLinks (ClippedGrid width) d)

/-- The union of complete rows leading to prescribed arms. Each row
is indexed by its site on the opposite face. -/
noncomputable def armedClippedSites (i : Fin d) (rows : Finset (ClippedGrid width)) :
    Finset (ClippedGrid width) :=
  (rows.product (Finset.univ : Finset (Fin (width i)))).image (fun r => Function.update r.1 i r.2)

private theorem armedClipped_injOn (i : Fin d) (z : Fin (width i)) (rows : Finset (ClippedGrid width))
    (hrows : ∀ x ∈ rows, x i = z) :
    Set.InjOn (fun r : ClippedGrid width × Fin (width i) => Function.update r.1 i r.2)
      (↑(rows.product (Finset.univ : Finset (Fin (width i)))) : Set _) := by
  intro x hx y hy h
  apply Prod.ext
  · funext j
    by_cases hj : j = i
    · subst j
      exact (hrows x.1 (Finset.mem_product.mp hx).1).trans
        (hrows y.1 (Finset.mem_product.mp hy).1).symm
    · simpa only [Function.update_of_ne hj] using congrFun h j
  · simpa using congrFun h i

theorem armedClippedSites_card (i : Fin d) (z : Fin (width i)) (rows : Finset (ClippedGrid width))
    (hrows : ∀ x ∈ rows, x i = z) : (armedClippedSites i rows).card = rows.card * width i := by
  unfold armedClippedSites
  rw [Finset.card_image_of_injOn (armedClipped_injOn i z rows hrows)]
  rw [show (rows.product (Finset.univ : Finset (Fin (width i)))).card =
    rows.card * (Finset.univ : Finset (Fin (width i))).card from Finset.card_product _ _]
  simp

/-- The mean squared mass on all the physical rows of the chosen
face whose outgoing link kills. Each represented interior site is
counted only once. -/
theorem clipped_armed_rows_mass_of_pull (f g : ClippedGrid width × Port d → ℝ) (hstep : ClippedPullSteps f g)
    (i : Fin d) (z : Fin (width i)) (rows : Finset (ClippedGrid width)) (hrows : ∀ x ∈ rows, x i = z)
    (hkill : ∀ x ∈ rows, ∀ j : Fin (width i), j.val+1 = width i →
      g (Function.update x i j,(i,true)) = 0)
    (a : ClippedGrid width → ℝ) :
    (∑ x ∈ armedClippedSites i rows, (a x)^2) ≤
      2*(∑ x, (f (x,(i,true))-a x)^2) +
      2*(width i : ℝ)^2*(∑ x, (f (x,(i,true))-g (x,(i,true)))^2) := by
  have hsum (F : ClippedGrid width → ℝ) :
      (∑ x ∈ armedClippedSites i rows, F x) = ∑ x ∈ rows, ∑ j : Fin (width i), F (Function.update x i j) := by
    rw [armedClippedSites,Finset.sum_image (armedClipped_injOn i z rows hrows)]
    exact Finset.sum_product rows Finset.univ (fun r => F (Function.update r.1 i r.2))
  rw [hsum]
  calc
    _ ≤ ∑ x ∈ rows,
      (2*(∑ j : Fin (width i), (f (Function.update x i j,(i,true))-a (Function.update x i j))^2) +
       2*(width i : ℝ)^2*(∑ j : Fin (width i),
        (f (Function.update x i j,(i,true))-g (Function.update x i j,(i,true)))^2)) := by
      refine Finset.sum_le_sum fun x hx => ?_
      exact rowValues_mass_le (fun j => f (Function.update x i j,(i,true)))
        (fun j => g (Function.update x i j,(i,true))) (fun j => a (Function.update x i j))
        (clipped_row_pull_steps f g hstep i x) (hkill x hx)
    _ = 2*(∑ x ∈ armedClippedSites i rows, (f (x,(i,true))-a x)^2) +
        2*(width i : ℝ)^2*(∑ x ∈ armedClippedSites i rows,
          (f (x,(i,true))-g (x,(i,true)))^2) := by
      rw [hsum,hsum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    _ ≤ _ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => sq_nonneg _)) (by norm_num)
      · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => sq_nonneg _)) (by positivity)


/-- Position along a row from the entrance opposite its signed exit. -/
def signedClippedRowIndex (sign : Bool) (N : ℕ) : Equiv.Perm (Fin N) :=
  if sign then Equiv.refl _ else Fin.revPerm

/-- A signed face may be either end of its axial rows. Reversing the
finite clock leaves the row sums and their energy constants unchanged. -/
theorem clipped_signed_armed_rows_mass_of_pull (f g : ClippedGrid width × Port d → ℝ)
    (i : Fin d) (sign : Bool) (z : Fin (width i)) (rows : Finset (ClippedGrid width))
    (hrows : ∀ x ∈ rows, x i = z)
    (hstep : ∀ x ∈ rows, ∀ (j : Fin (width i)) (hj : j.val+1 < width i),
      g (Function.update x i (signedClippedRowIndex sign _ j),(i,sign)) =
        f (Function.update x i (signedClippedRowIndex sign _ ⟨j.val+1,hj⟩),(i,sign)))
    (hkill : ∀ x ∈ rows, ∀ j : Fin (width i), j.val+1 = width i →
      g (Function.update x i (signedClippedRowIndex sign _ j),(i,sign)) = 0)
    (a : ClippedGrid width → ℝ) :
    (∑ x ∈ armedClippedSites i rows, (a x)^2) ≤
      2*(∑ x, (f (x,(i,sign))-a x)^2) +
      2*(width i : ℝ)^2*(∑ x, (f (x,(i,sign))-g (x,(i,sign)))^2) := by
  let coord := signedClippedRowIndex sign (width i)
  have hsum (F : ClippedGrid width → ℝ) :
      (∑ x ∈ armedClippedSites i rows, F x) =
        ∑ x ∈ rows, ∑ j : Fin (width i), F (Function.update x i (coord j)) := by
    rw [armedClippedSites,Finset.sum_image (armedClipped_injOn i z rows hrows)]
    refine (Finset.sum_product rows Finset.univ (fun r => F (Function.update r.1 i r.2))).trans ?_
    exact Finset.sum_congr rfl fun x _ => (Equiv.sum_comp coord (fun j => F (Function.update x i j))).symm
  rw [hsum]
  calc
    _ ≤ ∑ x ∈ rows,
      (2*(∑ j : Fin (width i), (f (Function.update x i (coord j),(i,sign))-a (Function.update x i (coord j)))^2) +
       2*(width i : ℝ)^2*(∑ j : Fin (width i),
        (f (Function.update x i (coord j),(i,sign))-g (Function.update x i (coord j),(i,sign)))^2)) := by
      refine Finset.sum_le_sum fun x hx => ?_
      exact rowValues_mass_le (fun j => f (Function.update x i (coord j),(i,sign)))
        (fun j => g (Function.update x i (coord j),(i,sign))) (fun j => a (Function.update x i (coord j)))
        (hstep x hx) (hkill x hx)
    _ = 2*(∑ x ∈ armedClippedSites i rows, (f (x,(i,sign))-a x)^2) +
        2*(width i : ℝ)^2*(∑ x ∈ armedClippedSites i rows,
          (f (x,(i,sign))-g (x,(i,sign)))^2) := by
      rw [hsum,hsum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    _ ≤ _ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => sq_nonneg _)) (by norm_num)
      · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => sq_nonneg _)) (by positivity)

/-- The armed row estimate using the actual pull on one box. -/
theorem clipped_armed_rows_mass (hstep : links.ClippedInteriorSteps)
    (i : Fin d) (z : Fin (width i)) (rows : Finset (ClippedGrid width)) (hrows : ∀ x ∈ rows, x i = z)
    (hkill : ∀ x ∈ rows, ∀ j : Fin (width i), j.val+1 = width i →
      links.move (Function.update x i j,(i,true)) = none)
    (f : ClippedGrid width × Port d → ℝ) (a : ClippedGrid width → ℝ) :
    (∑ x ∈ armedClippedSites i rows, (a x)^2) ≤
      2*(∑ x, (f (x,(i,true))-a x)^2) +
      2*(width i : ℝ)^2*(∑ x, (f (x,(i,true))-links.forwardPull f (x,(i,true)))^2) :=
  clipped_armed_rows_mass_of_pull f (links.forwardPull f) (ClippedInteriorSteps.pullSteps links hstep f)
    i z rows hrows (fun x hx j hj => by rw [links.forwardPull_eq_move,hkill x hx j hj]; rfl) a


end LorentzMirror.Retention.ExteriorLinks
