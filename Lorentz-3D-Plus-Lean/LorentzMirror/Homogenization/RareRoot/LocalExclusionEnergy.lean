import LorentzMirror.Homogenization.RareRoot.DyadicGridPoincare
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators

namespace LorentzMirror.Homogenization

/-- Squared energy from a finite family of labelled routes. A label can be
reused across routes. The maximum route size and maximum label load both enter. -/
theorem routeFamily_square_le {J A : Type*} [DecidableEq A] (S : Finset J)
    (route : J → Finset A) (drop : A → ℝ) (gap : J → ℝ)
    (hgap : ∀ j ∈ S, |gap j| ≤ ∑ e ∈ route j, drop e)
    (L M : ℕ) (hlength : ∀ j ∈ S, (route j).card ≤ L)
    (hload : ∀ e ∈ S.biUnion route, (S.filter fun j => e ∈ route j).card ≤ M) :
    ∑ j ∈ S, (gap j)^2 ≤ (L : ℝ) * M * ∑ e ∈ S.biUnion route, (drop e)^2 := by
  classical
  let labels := S.biUnion route
  have hsquare (j : J) (hj : j ∈ S) :
      (gap j)^2 ≤ (L : ℝ) * ∑ e ∈ route j, (drop e)^2 := by
    have hg := hgap j hj
    have hs : 0 ≤ ∑ e ∈ route j, drop e := (abs_nonneg _).trans hg
    calc
      _ = |gap j| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ e ∈ route j, drop e)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ |gap j| + ∑ e ∈ route j, drop e by positivity)]
      _ ≤ ((route j).card : ℝ) * ∑ e ∈ route j, (drop e)^2 :=
        by simpa using (Finset.sum_mul_sq_le_sq_mul_sq (route j) (fun _ => (1 : ℝ)) drop)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hlength j hj)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hswap : (∑ j ∈ S, ∑ e ∈ route j, (drop e)^2) =
      ∑ e ∈ labels, ((S.filter fun j => e ∈ route j).card : ℝ) * (drop e)^2 := by
    have hsum (j : J) (hj : j ∈ S) :
        (∑ e ∈ route j, (drop e)^2) = ∑ e ∈ labels, if e ∈ route j then (drop e)^2 else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun he => ⟨Finset.mem_biUnion.mpr ⟨j, hj, he⟩, he⟩, And.right⟩
    rw [Finset.sum_congr rfl hsum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ ∑ j ∈ S, (L : ℝ) * ∑ e ∈ route j, (drop e)^2 := Finset.sum_le_sum hsquare
    _ = (L : ℝ) * ∑ e ∈ labels, ((S.filter fun j => e ∈ route j).card : ℝ) * (drop e)^2 := by
      rw [← Finset.mul_sum, hswap]
    _ ≤ (L : ℝ) * ∑ e ∈ labels, (M : ℝ) * (drop e)^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast hload e he) (sq_nonneg _)) (by positivity)
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

/-- The sum of physical positive-edge squares on the chart, each counted once. -/
noncomputable def gridSquareCharge {d W : ℕ} (g : (Fin d → Fin W) → ℂ) : ℝ :=
  ∑ e : LorentzMirror.Moments.SpectralEdge d W, ‖g e.head - g e.2.val‖^2

theorem gridVariation_le_squareCharge {d W : ℕ} [NeZero W]
    (g : (Fin d → Fin W) → ℂ) :
    gridVariation g ≤ Real.sqrt ((d : ℝ) * (W : ℝ)^d * gridSquareCharge g) := by
  classical
  let E := LorentzMirror.Moments.SpectralEdge d W
  let step (e : E) : ℝ := ‖g e.head - g e.2.val‖
  have hcard : Fintype.card E ≤ d * W^d := by
    let emb : E → Fin d × (Fin d → Fin W) := fun e => (e.1, e.2.val)
    have hi : Function.Injective emb := by
      intro e f h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      cases e with
      | mk i a =>
        cases f with
        | mk j b =>
          change i = j at h₁
          subst j
          exact congrArg (Sigma.mk i) (Subtype.ext h₂)
    simpa [Fintype.card_prod, Fintype.card_fun] using Fintype.card_le_of_injective emb hi
  rw [gridVariation_eq_positiveEdges]
  apply Real.le_sqrt_of_sq_le
  change (∑ e, step e)^2 ≤ _ * ∑ e, (step e)^2
  calc
    _ ≤ (Fintype.card E : ℝ) * ∑ e, (step e)^2 := by
      simpa using (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset E) (fun _ => (1 : ℝ)) step)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      (Finset.sum_nonneg fun e _ => sq_nonneg (step e))

theorem grid_subaverage_norm_le_squareCharge {d W : ℕ} [NeZero W]
    (g : (Fin d → Fin W) → ℂ) (S : Finset (Fin d → Fin W)) (hS : S.Nonempty) :
    ‖(∑ x ∈ S, g x) / (S.card : ℂ) -
      (∑ y, g y) / (Fintype.card (Fin d → Fin W) : ℂ)‖ ≤
        ((W : ℝ) / S.card) * Real.sqrt ((d : ℝ) * (W : ℝ)^d * gridSquareCharge g) :=
  (grid_subaverage_norm_le g S hS).trans
    (mul_le_mul_of_nonneg_left (gridVariation_le_squareCharge g) (by positivity))

/-- The actual coordinate subchart of a grid, with independent offsets. -/
def gridSubchart {d s W : ℕ} (offset : Fin d → ℕ) (hoff : ∀ i, offset i + s ≤ W) :
    (Fin d → Fin s) ↪ (Fin d → Fin W) where
  toFun x i := ⟨offset i + (x i).val, by have := (x i).isLt; have := hoff i; omega⟩
  inj' x y h := by
    funext i
    apply Fin.ext
    have he := congrArg (fun f : Fin d → Fin W => (f i).val) h
    change offset i + (x i).val = offset i + (y i).val at he
    omega

/-- Normalized comparison for a subcube with a controlled side-length ratio.
The dimension-three bound suffices uniformly for all higher dimensions. -/
theorem grid_subchart_average_le_of_ratio {d s W : ℕ} [NeZero W]
    (hd : 3 ≤ d) (hs : 0 < s) (ratio : ℕ) (hsize : W ≤ ratio * s)
    (offset : Fin d → ℕ) (hoff : ∀ i, offset i + s ≤ W)
    (g : (Fin d → Fin W) → ℂ) :
    ‖(∑ x, g (gridSubchart offset hoff x)) / (s^d : ℂ) -
      (∑ y, g y) / (W^d : ℂ)‖ ≤
        (ratio : ℝ)^d * Real.sqrt ((d : ℝ) * gridSquareCharge g / (W : ℝ)) := by
  classical
  let emb := gridSubchart offset hoff
  let S := Finset.univ.map emb
  haveI : NeZero s := ⟨hs.ne'⟩
  have hS : S.Nonempty := ⟨emb (fun _ => 0), by simp [S]⟩
  have hcard : S.card = s^d := by simp [S, Fintype.card_fun]
  have hsum : (∑ x ∈ S, g x) = ∑ x, g (emb x) := Finset.sum_map ..
  have hcharge : 0 ≤ gridSquareCharge g := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hWp : (0 : ℝ) < W := by exact_mod_cast NeZero.pos W
  have hsp : (0 : ℝ) < s := by exact_mod_cast hs
  have hW : (W : ℝ) ≤ ratio * s := by exact_mod_cast hsize
  have hbound := grid_subaverage_norm_le_squareCharge g S hS
  rw [hsum, hcard] at hbound
  push_cast at hbound
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hbound
  refine hbound.trans ?_
  have hcoeff : ((W : ℝ) / (s : ℝ)^d) ≤ (ratio : ℝ)^d * ((W : ℝ) / (W : ℝ)^d) := by
    have hpow := pow_le_pow_left₀ (show (0 : ℝ) ≤ W by positivity) hW d
    rw [mul_pow] at hpow
    have hh : (W : ℝ)^d ≤ (ratio : ℝ)^d * ((s : ℝ)^d) := hpow
    calc
      _ = (W : ℝ) * (1 / (s : ℝ)^d) := by ring
      _ ≤ (W : ℝ) * ((ratio : ℝ)^d / (W : ℝ)^d) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by simpa using hh)
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hpow : (W : ℝ)^3 ≤ (W : ℝ)^d :=
    pow_le_pow_right₀ (by exact_mod_cast (NeZero.pos W)) hd
  have hrad : 0 ≤ (d : ℝ) * (W : ℝ)^d * gridSquareCharge g := by positivity
  have hrad' : 0 ≤ (d : ℝ) * gridSquareCharge g / (W : ℝ) := by positivity
  have hD : (0 : ℝ) < (W : ℝ)^d := by positivity
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt hrad, Real.sq_sqrt hrad', div_pow]
  apply (le_div_iff₀ hWp).2
  calc
    _ = ((W : ℝ)^3 / (W : ℝ)^d) * ((d : ℝ) * gridSquareCharge g) := by
      field_simp
    _ ≤ 1 * ((d : ℝ) * gridSquareCharge g) :=
      mul_le_mul_of_nonneg_right ((div_le_one hD).2 hpow) (by positivity)
    _ = _ := one_mul _


/-- Half-width specialization for successive dyadic subcubes. -/
theorem grid_subchart_average_le {d s W : ℕ} [NeZero W]
    (hd : 3 ≤ d) (hs : 0 < s) (hsize : W ≤ 2 * s)
    (offset : Fin d → ℕ) (hoff : ∀ i, offset i + s ≤ W)
    (g : (Fin d → Fin W) → ℂ) :
    ‖(∑ x, g (gridSubchart offset hoff x)) / (s^d : ℂ) -
      (∑ y, g y) / (W^d : ℂ)‖ ≤
        (2 : ℝ)^d * Real.sqrt ((d : ℝ) * gridSquareCharge g / (W : ℝ)) :=
  grid_subchart_average_le_of_ratio hd hs 2 hsize offset hoff g


end LorentzMirror.Homogenization
