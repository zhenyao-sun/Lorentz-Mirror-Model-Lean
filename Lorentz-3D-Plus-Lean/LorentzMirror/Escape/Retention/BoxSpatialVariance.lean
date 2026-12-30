import LorentzMirror.Escape.Retention.PhysicalArmRow
import LorentzMirror.Moments.GridCoordinateVariance

namespace LorentzMirror.Retention

open scoped Classical BigOperators

abbrev IndexedBox (d B : ℕ) := Fin d → Fin B

namespace ExteriorLinks

variable {d B : ℕ} (links : ExteriorLinks (IndexedBox d B) d)

/-- Every strictly interior step in the cubical cell is physical.
Exterior links and killing remain unrestricted on its boundary. -/
def BoxInteriorSteps : Prop :=
  ∀ (i : Fin d) (x : IndexedBox d B) (hx : (x i).val+1 < B),
    links.move (x,(i,true)) =
      some (Function.update x i ⟨(x i).val+1,hx⟩,(i,false))

private noncomputable def transportBoxRow (hstep : links.BoxInteriorSteps)
    (i : Fin d) (x : IndexedBox d B) : links.TransportRow B where
  site := ⟨fun j => Function.update x i j,fun _ _ h => by simpa using congrFun h i⟩
  direction := (i,true)
  interior j hj := by
    have hpos : ((Function.update x i j) i).val+1 < B := by simpa using hj
    change links.move (Function.update x i j,(i,true)) =
      some (Function.update x i ⟨j.val+1,hj⟩,(i,false))
    simpa [Function.update_idem] using hstep i (Function.update x i j) hpos

/-- Updating one coordinate and remembering its old value is a
bijection on the grid times its interval. -/
private theorem sum_axis_update (i : Fin d) (f : IndexedBox d B → ℝ) :
    (∑ x : IndexedBox d B, ∑ j : Fin B, f (Function.update x i j)) =
      (B : ℝ) * ∑ x, f x := by
  classical
  let toggle (a : IndexedBox d B × Fin B) := (Function.update a.1 i a.2,a.1 i)
  have ht : Function.Involutive toggle := by
    intro x
    apply Prod.ext
    · funext j
      by_cases hj : j = i <;> simp [toggle,hj,Function.update_of_ne]
    · simp [toggle]
  let e := ht.toPerm toggle
  have he := Equiv.sum_comp e (fun x : IndexedBox d B × Fin B => f x.1)
  change (∑ a : IndexedBox d B × Fin B, f (Function.update a.1 i a.2)) = ∑ a : IndexedBox d B × Fin B, f a.1 at he
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at he
  exact he

/-- The spatial variance of an angular test mean on the physical
cubical cells is controlled by angular variation and the squared
forward transport defect. Only the positive direction on each
axis is needed for this part of the estimate. -/
theorem box_spatial_variance [NeZero B] (hstep : links.BoxInteriorSteps)
    (f : IndexedBox d B × Port d → ℝ) (a : IndexedBox d B → ℝ) :
    (∑ x, (a x-(∑ y, a y)/(Fintype.card (IndexedBox d B) : ℝ))^2) ≤
      (4*(d : ℝ)) * (∑ i : Fin d,
        ((∑ x, (f (x,(i,true))-a x)^2) +
          (B : ℝ)^2 * (∑ x, (f (x,(i,true))-links.forwardPull f (x,(i,true)))^2))) := by
  let z (i : Fin d) (x : IndexedBox d B) :=
    (∑ j : Fin B, f (Function.update x i j,(i,true))) / (B : ℝ)
  have hconst (i : Fin d) (x : IndexedBox d B) (j : Fin B) :
      z i (Function.update x i j) = z i x := by
    simp [z, Function.update_idem]
  have hrow (i : Fin d) (x : IndexedBox d B) :
      (z i x-f (x,(i,true)))^2 ≤ (B : ℝ)*∑ j : Fin B,
        (f (Function.update x i j,(i,true))-
          links.forwardPull f (Function.update x i j,(i,true)))^2 := by
    have ht := (links.transportBoxRow hstep i x).directional_mean_sq_le f (x i)
    change ((∑ j : Fin B, f (Function.update x i j,(i,true)))/(B : ℝ) -
      f (Function.update x i (x i),(i,true)))^2 ≤
       (B : ℝ)*∑ j : Fin B, (f (Function.update x i j,(i,true)) -
         links.forwardPull f (Function.update x i j,(i,true)))^2 at ht
    rwa [Function.update_eq_self] at ht
  have hsum (i : Fin d) :
      (∑ x, (a x-z i x)^2) ≤ 2*((∑ x, (f (x,(i,true))-a x)^2) +
        (B : ℝ)^2*(∑ x, (f (x,(i,true))-links.forwardPull f (x,(i,true)))^2)) := by
    calc
      _ ≤ ∑ x, (2*(f (x,(i,true))-a x)^2 + 2*((B : ℝ)*∑ j : Fin B,
        (f (Function.update x i j,(i,true))-
          links.forwardPull f (Function.update x i j,(i,true)))^2)) := by
        refine Finset.sum_le_sum fun x _ => ?_
        nlinarith only [hrow i x,sq_nonneg (a x-2*f (x,(i,true))+z i x)]
      _ = _ := by
        simp only [Finset.sum_add_distrib,← Finset.mul_sum]
        rw [sum_axis_update i (fun x => (f (x,(i,true))-links.forwardPull f (x,(i,true)))^2)]
        ring
  refine (LorentzMirror.Moments.grid_coordinate_variance a z hconst).trans ?_
  calc
    _ ≤ (2*(d : ℝ)) * ∑ i : Fin d, 2*((∑ x, (f (x,(i,true))-a x)^2) +
        (B : ℝ)^2*(∑ x, (f (x,(i,true))-links.forwardPull f (x,(i,true)))^2)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hsum i) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; ring

end ExteriorLinks

end LorentzMirror.Retention

namespace LorentzMirror.Retention.ExteriorLinks

open scoped Classical BigOperators

variable {d B : ℕ} (links : ExteriorLinks (IndexedBox d B) d)

/-- The union of complete rows leading to prescribed arms. Each row
is indexed by its site on the opposite face. -/
noncomputable def armedBoxSites (i : Fin d) (rows : Finset (IndexedBox d B)) :
    Finset (IndexedBox d B) :=
  (rows.product (Finset.univ : Finset (Fin B))).image (fun r => Function.update r.1 i r.2)

private theorem armedBox_injOn [NeZero B] (i : Fin d) (rows : Finset (IndexedBox d B))
    (hrows : ∀ x ∈ rows, x i = 0) :
    Set.InjOn (fun r : IndexedBox d B × Fin B => Function.update r.1 i r.2)
      (↑(rows.product (Finset.univ : Finset (Fin B))) : Set _) := by
  intro x hx y hy h
  apply Prod.ext
  · funext j
    by_cases hj : j = i
    · subst j
      exact (hrows x.1 (Finset.mem_product.mp hx).1).trans
        (hrows y.1 (Finset.mem_product.mp hy).1).symm
    · simpa only [Function.update_of_ne hj] using congrFun h j
  · simpa using congrFun h i

theorem armedBoxSites_card [NeZero B] (i : Fin d) (rows : Finset (IndexedBox d B))
    (hrows : ∀ x ∈ rows, x i = 0) : (armedBoxSites i rows).card = rows.card * B := by
  unfold armedBoxSites
  rw [Finset.card_image_of_injOn (armedBox_injOn i rows hrows)]
  rw [show (rows.product (Finset.univ : Finset (Fin B))).card =
    rows.card * (Finset.univ : Finset (Fin B)).card from Finset.card_product _ _]
  simp

/-- The mean squared mass on all the physical rows of the chosen
face whose outgoing link kills. Each represented interior site is
counted only once. -/
theorem box_armed_rows_mass [NeZero B] (hstep : links.BoxInteriorSteps)
    (i : Fin d) (rows : Finset (IndexedBox d B)) (hrows : ∀ x ∈ rows, x i = 0)
    (hkill : ∀ x ∈ rows, ∀ j : Fin B, j.val+1 = B →
      links.move (Function.update x i j,(i,true)) = none)
    (f : IndexedBox d B × Port d → ℝ) (a : IndexedBox d B → ℝ) :
    (∑ x ∈ armedBoxSites i rows, (a x)^2) ≤
      2*(∑ x, (f (x,(i,true))-a x)^2) +
      2*(B : ℝ)^2*(∑ x, (f (x,(i,true))-links.forwardPull f (x,(i,true)))^2) := by
  have hsum (F : IndexedBox d B → ℝ) :
      (∑ x ∈ armedBoxSites i rows, F x) = ∑ x ∈ rows, ∑ j : Fin B, F (Function.update x i j) := by
    rw [armedBoxSites,Finset.sum_image (armedBox_injOn i rows hrows)]
    exact Finset.sum_product rows Finset.univ (fun r => F (Function.update r.1 i r.2))
  rw [hsum]
  calc
    _ ≤ ∑ x ∈ rows,
      (2*(∑ j : Fin B, (f (Function.update x i j,(i,true))-a (Function.update x i j))^2) +
       2*(B : ℝ)^2*(∑ j : Fin B,
        (f (Function.update x i j,(i,true))-links.forwardPull f (Function.update x i j,(i,true)))^2)) := by
      refine Finset.sum_le_sum fun x hx => ?_
      let r := links.transportBoxRow hstep i x
      let q : links.ArmedRow B := ⟨r.site,r.direction,r.interior,hkill x hx⟩
      exact q.spatial_mass_le f a
    _ = 2*(∑ x ∈ armedBoxSites i rows, (f (x,(i,true))-a x)^2) +
        2*(B : ℝ)^2*(∑ x ∈ armedBoxSites i rows,
          (f (x,(i,true))-links.forwardPull f (x,(i,true)))^2) := by
      rw [hsum,hsum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    _ ≤ _ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => sq_nonneg _)) (by norm_num)
      · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => sq_nonneg _)) (by positivity)

end LorentzMirror.Retention.ExteriorLinks
