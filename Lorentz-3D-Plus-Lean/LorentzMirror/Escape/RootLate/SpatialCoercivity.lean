import LorentzMirror.Escape.RootLate.GroundedRows

open scoped BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Retention

variable {d B : ℕ}

private theorem fixedPort_energy_le (g : Grid d B × Port d → ℝ) (u : Port d) :
    (∑ x : Grid d B, g (x,u)^2) ≤ latticeNormSq g := by
  unfold latticeNormSq
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun x _ => Finset.single_le_sum (f := fun a : Port d => g (x,a)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ u)

noncomputable def spatialMean (f : Grid d B × Port d → ℝ) (x : Grid d B) : ℝ :=
  directionalMean fun b => f (x,b)

noncomputable def physicalEnergy (L : ExteriorLinks (Grid d B) d) (f : Grid d B × Port d → ℝ) : ℝ :=
  angularEnergy f + (B:ℝ)^2*latticeNormSq (fun a => f a-straightPull L f a)

structure RoutedRows (L : ExteriorLinks (Grid d B) d) (hB : 0 < B) where
  order : Fin d → Fin B ≃ Fin B
  port : Fin d → Port d
  live : ∀ j (r : Row hB j) (k : Fin B) (hk : k.val+1 < B),
    L.move (rowPoint hB j (order j) r k,(port j).opposite) =
      some (rowPoint hB j (order j) r ⟨k.val+1,hk⟩,port j)

namespace RoutedRows

variable (L : ExteriorLinks (Grid d B) d) (hB : 0 < B) (R : RoutedRows L hB)

theorem straight_on_row (f : Grid d B × Port d → ℝ) (j : Fin d)
    (r : Row hB j) (k : Fin B) (hk : k.val+1 < B) :
    straightPull L f (rowPoint hB j (R.order j) r k,R.port j) =
      f (rowPoint hB j (R.order j) r ⟨k.val+1,hk⟩,R.port j) := by
  simp [straightPull,routePull,R.live j r k hk]

include R

theorem mean_row_energy (f : Grid d B × Port d → ℝ) (j : Fin d) :
    (∑ x, (spatialMean f x - rowMean (spatialMean f) j x)^2) ≤ 2*physicalEnergy L f := by
  let u := R.port j
  let g := fun x => f (x,u)
  have hl : (∑ x, (g x-rowMean g j x)^2) ≤
      (B:ℝ)^2*latticeNormSq (fun a => f a-straightPull L f a) := by
    calc
      _ = ∑ r : Row hB j, ∑ k : Fin B,
          (g (rowPoint hB j (R.order j) r k) - rowMean g j (rowPoint hB j (R.order j) r k))^2 :=
        grid_traverse_rows_sum hB j (R.order j) _
      _ ≤ ∑ r : Row hB j, (B:ℝ)^2 * ∑ k : Fin B,
          (f (rowPoint hB j (R.order j) r k,u) -
            straightPull L f (rowPoint hB j (R.order j) r k,u))^2 :=
        Finset.sum_le_sum fun r _ =>
          transport_row_variance hB j (R.order j) L f u r (R.straight_on_row L hB f j r)
      _ = (B:ℝ)^2 * ∑ x : Grid d B, (f (x,u)-straightPull L f (x,u))^2 := by
        rw [← Finset.mul_sum]
        exact congrArg ((B:ℝ)^2 * ·)
          (grid_traverse_rows_sum hB j (R.order j) (fun x => (f (x,u)-straightPull L f (x,u))^2)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (fixedPort_energy_le (fun a => f a-straightPull L f a) u) (sq_nonneg _)
  have ha : (∑ x : Grid d B, (spatialMean f x-g x)^2) ≤ angularEnergy f := by
    have hh := fixedPort_energy_le (fun a => f a-spatialMean f a.1) u
    unfold angularEnergy directionalNormSq
    rw [latticeNormSq,Fintype.sum_prod_type] at hh
    have he (x : Grid d B) : (spatialMean f x-g x)^2 = (f (x,u)-spatialMean f x)^2 := by
      dsimp [g]
      ring
    simp_rw [he]
    exact hh
  exact (grid_row_compare hB j (spatialMean f) g).trans (by
    unfold physicalEnergy
    linarith)

theorem mean_box_energy (f : Grid d B × Port d → ℝ) :
    (∑ x, (spatialMean f x-boxMean (spatialMean f))^2) ≤ 8*(d:ℝ)^2*physicalEnergy L f := by
  refine (boxVariance_le_rows hB (spatialMean f)).trans ?_
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) fun j _ =>
    R.mean_row_energy L hB f j
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*(d:ℝ))).trans_eq ?_
  ring

omit R in
def groundSites (j : Fin d) (arms : Finset (Row hB j)) : Finset (Grid d B) :=
  Finset.univ.filter fun x => (rowEquiv hB j x).1 ∈ arms

private theorem rowPoint_rowEquiv (j : Fin d) (r : Row hB j) (k : Fin B) :
    (rowEquiv hB j (rowPoint hB j (R.order j) r k)).1 = r := by
  apply Subtype.ext
  funext i
  by_cases h : i = j
  · subst i
    exact (by simpa [rowEquiv,rowPoint] using r.property.symm)
  · simp [rowEquiv,rowPoint,Function.update_of_ne h]

theorem groundSites_energy (j : Fin d) (arms : Finset (Row hB j))
    (hkill : ∀ r ∈ arms, L.move
      (rowPoint hB j (R.order j) r ⟨B-1,by omega⟩,(R.port j).opposite) = none)
    (f : Grid d B × Port d → ℝ) :
    (∑ x ∈ groundSites hB j arms, (spatialMean f x)^2) ≤ 2*physicalEnergy L f := by
  let u := R.port j
  let S := groundSites hB j arms
  have hout (x : Grid d B) : (spatialMean f x)^2 ≤
      2*((f (x,u)-spatialMean f x)^2 + f (x,u)^2) := by
    nlinarith only [sq_nonneg (2*f (x,u)-spatialMean f x)]
  have hsum₁ : (∑ x ∈ S, (f (x,u)-spatialMean f x)^2) ≤ angularEnergy f := by
    have hh := fixedPort_energy_le (fun a => f a-spatialMean f a.1) u
    rw [latticeNormSq,Fintype.sum_prod_type] at hh
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)).trans hh
  have hsum₂ : (∑ x ∈ S, f (x,u)^2) ≤ (B:ℝ)^2*latticeNormSq (fun a => f a-straightPull L f a) := by
    have he : (∑ x ∈ S, f (x,u)^2) =
        ∑ r ∈ arms, ∑ k : Fin B, f (rowPoint hB j (R.order j) r k,u)^2 := by
      unfold S groundSites
      rw [Finset.sum_filter,grid_traverse_rows_sum hB j (R.order j)]
      simp only [R.rowPoint_rowEquiv L hB, Finset.sum_ite_irrel,Finset.sum_const_zero]
      rw [← Finset.sum_filter]
      simp
    rw [he]
    calc
      _ ≤ ∑ r ∈ arms, (B:ℝ)^2 * ∑ k : Fin B,
          (f (rowPoint hB j (R.order j) r k,u)-straightPull L f (rowPoint hB j (R.order j) r k,u))^2 := by
        refine Finset.sum_le_sum fun r hr => ?_
        apply transport_row_grounded hB j (R.order j) L f u r (R.straight_on_row L hB f j r)
        simp [straightPull,routePull,u,hkill r hr]
      _ ≤ ∑ r : Row hB j, (B:ℝ)^2 * ∑ k : Fin B,
          (f (rowPoint hB j (R.order j) r k,u)-straightPull L f (rowPoint hB j (R.order j) r k,u))^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = (B:ℝ)^2 * ∑ x : Grid d B, (f (x,u)-straightPull L f (x,u))^2 := by
        rw [← Finset.mul_sum]
        exact congrArg ((B:ℝ)^2 * ·)
          (grid_traverse_rows_sum hB j (R.order j) (fun x => (f (x,u)-straightPull L f (x,u))^2)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (fixedPort_energy_le (fun a => f a-straightPull L f a) u) (sq_nonneg _)
  have hh := Finset.sum_le_sum (s := S) fun x _ => hout x
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hh
  calc
    _ ≤ 2*((∑ x ∈ S, (f (x,u)-spatialMean f x)^2) + ∑ x ∈ S, f (x,u)^2) := hh
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hsum₁ hsum₂) (by norm_num : 0 ≤ (2:ℝ))

/-- Spatial coercivity given a positive fraction of the full box
on grounded rows. Row transport and angular energy are both those of the
same fixed-exterior fresh walk. -/
theorem spatial_coercivity (j : Fin d) (arms : Finset (Row hB j))
    (hkill : ∀ r ∈ arms, L.move
      (rowPoint hB j (R.order j) r ⟨B-1,by omega⟩,(R.port j).opposite) = none)
    {α : ℝ} (hα : 0 < α)
    (hS : α * Fintype.card (Grid d B) ≤ (groundSites hB j arms).card)
    (f : Grid d B × Port d → ℝ) :
    latticeNormSq f ≤
      (2 + 4*(Fintype.card (Port d):ℝ)*(8*(d:ℝ)^2 +
        (2/α)*(2+8*(d:ℝ)^2))) * physicalEnergy L f := by
  let u := spatialMean f
  let E := physicalEnergy L f
  let C := 8*(d:ℝ)^2
  have hv : (∑ x, (u x-boxMean u)^2) ≤ C*E := R.mean_box_energy L hB f
  have hg : (∑ x ∈ groundSites hB j arms, (u x)^2) ≤ 2*E := R.groundSites_energy L hB j arms hkill f
  have hm := box_mean_from_grounded_rows u (groundSites hB j arms) α hα hS
  have hm' : (Fintype.card (Grid d B):ℝ)*(boxMean u)^2 ≤ ((2/α)*(2+C))*E := by
    refine hm.trans ?_
    calc
      _ ≤ (2/α)*(2*E+C*E) :=
        mul_le_mul_of_nonneg_left (add_le_add hg hv) (div_nonneg (by norm_num) hα.le)
      _ = _ := by ring
  have hu : (∑ x, (u x)^2) ≤ 2*(C+(2/α)*(2+C))*E := by
    have hsum : (∑ x, (u x)^2) ≤ ∑ x, 2*((u x-boxMean u)^2+(boxMean u)^2) :=
      Finset.sum_le_sum fun x _ => by nlinarith only [sq_nonneg (u x-2*boxMean u)]
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
    linarith only [hsum,hv,hm']
  have hA : angularEnergy f ≤ E := le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hf : latticeNormSq f ≤ 2*(angularEnergy f+(Fintype.card (Port d):ℝ)*∑ x, (u x)^2) := by
    unfold latticeNormSq angularEnergy directionalNormSq
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ x : Grid d B, ∑ a : Port d, 2*((f (x,a)-u x)^2+(u x)^2) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun a _ => by
          nlinarith only [sq_nonneg (f (x,a)-2*u x)]
      _ = _ := by
        simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
          nsmul_eq_mul,u,spatialMean]
  have hterm := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (Fintype.card (Port d)))
  dsimp [C,E] at hterm ⊢
  nlinarith only [hf,hA,hterm]

end RoutedRows

end LorentzMirror.Escape.RootLate
