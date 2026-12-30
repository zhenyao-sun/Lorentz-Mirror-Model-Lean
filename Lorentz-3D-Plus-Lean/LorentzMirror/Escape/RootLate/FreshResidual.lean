import LorentzMirror.Escape.RootLate.SpatialCoercivity

open scoped BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Retention

variable {ι : Type*} [Fintype ι] {d : ℕ}

noncomputable def latticeNorm (f : ι × Port d → ℝ) : ℝ := Real.sqrt (latticeNormSq f)

theorem latticeNormSq_nonneg (f : ι × Port d → ℝ) : 0 ≤ latticeNormSq f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem latticeNorm_nonneg (f : ι × Port d → ℝ) : 0 ≤ latticeNorm f := Real.sqrt_nonneg _

theorem latticeNorm_squared (f : ι × Port d → ℝ) : latticeNorm f ^ 2 = latticeNormSq f :=
  Real.sq_sqrt (latticeNormSq_nonneg _)

theorem angularEnergy_nonneg (f : ι × Port d → ℝ) : 0 ≤ angularEnergy f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem freshPull_contract (L : ExteriorLinks ι d) (hd : 2 ≤ d)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (f : ι × Port d → ℝ) :
    latticeNormSq (freshPull L p f) ≤ latticeNormSq f := by
  have h := killed_angular_dissipation L hd hp f
  have h₀ : 0 ≤ p/2 := div_nonneg hp.1 (by norm_num)
  linarith [mul_nonneg h₀ (angularEnergy_nonneg (routePull L f))]

theorem latticeNorm_loss_le (f g : ι × Port d → ℝ) (hg : latticeNormSq g ≤ latticeNormSq f) :
    latticeNormSq f-latticeNormSq g ≤
      2*latticeNorm f*latticeNorm (fun a => f a-g a) := by
  let r := fun a => f a-g a
  let s := fun a => f a+g a
  have h₁ : latticeNormSq f-latticeNormSq g = ∑ a, r a*s a := by
    unfold latticeNormSq
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    dsimp [r,s]
    ring
  have h₂ := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × Port d)) r s
  change (∑ a, r a*s a)^2 ≤ latticeNormSq r*latticeNormSq s at h₂
  have h₃ : latticeNormSq s ≤ 4*latticeNormSq f :=
    (latticeNormSq_add_le f g).trans (by linarith)
  have h₄ := mul_le_mul_of_nonneg_left h₃ (latticeNormSq_nonneg r)
  have h₅ : (latticeNormSq f - latticeNormSq g)^2 ≤ (2*latticeNorm f*latticeNorm r)^2 := by
    rw [h₁,mul_pow,mul_pow,latticeNorm_squared,latticeNorm_squared]
    exact h₂.trans (by linarith only [h₄])
  have h₀ : 0 ≤ 2*latticeNorm f*latticeNorm r :=
    mul_nonneg (mul_nonneg (by norm_num) (latticeNorm_nonneg f)) (latticeNorm_nonneg r)
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) h₀ h₅

private theorem sq_residual_imp {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : x^2 ≤ a*y^2+b*x*y) :
    x ≤ (Real.sqrt (2*a)+2*b)*y := by
  by_cases hh : x ≤ 2*b*y
  · nlinarith [Real.sqrt_nonneg (2*a),mul_nonneg (Real.sqrt_nonneg (2*a)) hy]
  · have hg := le_of_lt (lt_of_not_ge hh)
    have haux := mul_le_mul_of_nonneg_left hg hx
    have hx' : x^2 ≤ (Real.sqrt (2*a)*y)^2 := by
      rw [mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) ha)]
      nlinarith only [h,haux]
    have hx'' := le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (mul_nonneg (Real.sqrt_nonneg _) hy) hx'
    nlinarith [mul_nonneg hb hy]

/-- Turn the actual spatial row coercivity into a resolvent estimate
for the killed fresh walk. The two constants show the distinct
costs of the gradient and the angular relaxation. -/
theorem fresh_residual_coercivity (L : ExteriorLinks ι d) (hd : 2 ≤ d)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    {B K : ℝ} (hK : 0 ≤ K)
    (hSpatial : ∀ f : ι × Port d → ℝ, latticeNormSq f ≤
      K*(angularEnergy f + B^2*latticeNormSq (fun a => f a - straightPull L f a)))
    (f : ι × Port d → ℝ) :
    latticeNorm f ≤
      (Real.sqrt (4*K*(1+B^2)) + 16*K*(1+4*p^2*B^2)/p) *
        latticeNorm (fun a => f a-freshPull L p f a) := by
  let r := fun a => f a-freshPull L p f a
  let U := angularEnergy (routePull L f)
  have hp' : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le,hp.2⟩
  have hD : p/2*U ≤ 2*latticeNorm f*latticeNorm r :=
    (killed_angular_dissipation L hd hp' f).trans
      (latticeNorm_loss_le f _ (freshPull_contract L hd hp' f))
  have hU : U ≤ (4/p)*latticeNorm f*latticeNorm r := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply (le_div_iff₀ hp.1).mpr
    linarith
  let a := 2*K*(1+B^2)
  let b := 8*K*(1+4*p^2*B^2)/p
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hp₀ := hp.1
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have he := killed_residual_energy L hd hp' f
  change angularEnergy f ≤ 2*(latticeNormSq r+U) ∧
    latticeNormSq (fun a => f a-straightPull L f a) ≤ 2*(latticeNormSq r+4*p^2*U) at he
  have he' := mul_le_mul_of_nonneg_left he.2 (sq_nonneg B)
  have hBound : latticeNorm f ^ 2 ≤ a*latticeNorm r^2 + b*latticeNorm f*latticeNorm r := by
    rw [latticeNorm_squared,latticeNorm_squared]
    calc
      _ ≤ K*(angularEnergy f + B^2*latticeNormSq (fun a => f a-straightPull L f a)) := hSpatial f
      _ ≤ a*latticeNormSq r + (2*K*(1+4*p^2*B^2))*U := by
        have ht := add_le_add he.1 he'
        have ht' := mul_le_mul_of_nonneg_left ht hK
        dsimp [a]
        nlinarith only [ht']
      _ ≤ _ := by
        have ht := mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ 2*K*(1+4*p^2*B^2))
        calc
          _ ≤ a*latticeNormSq r + (2*K*(1+4*p^2*B^2))*((4/p)*latticeNorm f*latticeNorm r) :=
            add_le_add_right ht _
          _ = _ := by dsimp [b]; ring
  have h := sq_residual_imp (latticeNorm_nonneg f) (latticeNorm_nonneg r) ha hb hBound
  have hea : 2*a = 4*K*(1+B^2) := by dsimp [a]; ring
  have heb : 2*b = 16*K*(1+4*p^2*B^2)/p := by dsimp [b]; ring
  simpa only [hea,heb,r] using h

/-- The killed fresh resolvent on an actual grid with the recorded
grounded rows, using their occupied volume fraction. -/
theorem grid_resolvent_bound {B : ℕ} (L : ExteriorLinks (Grid d B) d)
    (hd : 2 ≤ d) (hB : 0 < B) (R : RoutedRows L hB) (j : Fin d)
    (arms : Finset (Row hB j)) {α p : ℝ} (hα : 0 < α)
    (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (hkill : ∀ r ∈ arms, L.move
      (rowPoint hB j (R.order j) r ⟨B-1,by omega⟩,(R.port j).opposite) = none)
    (hS : α * Fintype.card (Grid d B) ≤ (RoutedRows.groundSites hB j arms).card)
    (f : Grid d B × Port d → ℝ) :
    let K := 2 + 4*(Fintype.card (Port d):ℝ)*(8*(d:ℝ)^2 +
      (2/α)*(2+8*(d:ℝ)^2))
    latticeNorm f ≤ (Real.sqrt (4*K*(1+(B:ℝ)^2)) +
      16*K*(1+4*p^2*(B:ℝ)^2)/p) *
        latticeNorm (fun a => f a-freshPull L p f a) := by
  dsimp only
  refine fresh_residual_coercivity L hd hp (by positivity) ?_ f
  intro g
  exact R.spatial_coercivity L hB j arms hkill hα hS g

theorem freshPull_norm_contract (L : ExteriorLinks ι d) (hd : 2 ≤ d)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (f : ι × Port d → ℝ) :
    latticeNorm (freshPull L p f) ≤ latticeNorm f :=
  Real.sqrt_le_sqrt (freshPull_contract L hd hp f)

theorem latticeNorm_sub_le (f g : ι × Port d → ℝ) :
    latticeNorm (fun a => f a-g a) ≤ latticeNorm f+latticeNorm g := by
  have hi := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × Port d)) f g
  change (∑ a, f a*g a)^2 ≤ latticeNormSq f*latticeNormSq g at hi
  have hcs : -(∑ a, f a*g a) ≤ latticeNorm f*latticeNorm g := by
    have hh : (-(∑ a, f a*g a))^2 ≤ (latticeNorm f*latticeNorm g)^2 := by
      rw [neg_sq,mul_pow,latticeNorm_squared,latticeNorm_squared]
      exact hi
    exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
      (mul_nonneg (latticeNorm_nonneg f) (latticeNorm_nonneg g)) hh
  have he : latticeNormSq (fun a => f a-g a) =
      latticeNormSq f + latticeNormSq g - 2*(∑ a, f a*g a) := by
    have h (a : ι × Port d) : (f a-g a)^2 = (f a)^2+(g a)^2-2*(f a*g a) := by ring
    unfold latticeNormSq
    simp_rw [h,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  have hs : latticeNorm (fun a => f a-g a)^2 ≤ (latticeNorm f+latticeNorm g)^2 := by
    rw [latticeNorm_squared,he,add_sq,latticeNorm_squared,latticeNorm_squared]
    linarith only [hcs]
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
    (add_nonneg (latticeNorm_nonneg f) (latticeNorm_nonneg g)) hs

/-- The finite partial sums of the killed fresh transition are bounded
by twice the resolvent constant, with no assumption of reversibility. -/
theorem fresh_partial_sum_norm_bound (L : ExteriorLinks ι d) (hd : 2 ≤ d)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {C : ℝ} (hC : 0 ≤ C)
    (hres : ∀ f : ι × Port d → ℝ,
      latticeNorm f ≤ C*latticeNorm (fun a => f a - freshPull L p f a))
    (f : ι × Port d → ℝ) (n : ℕ) :
    latticeNorm (fun a => ∑ j ∈ Finset.range n, ((freshPull L p)^[j] f) a) ≤
      2*C*latticeNorm f := by
  let P := freshPull L p
  let v := fun a => ∑ j ∈ Finset.range n, (P^[j] f) a
  have he (a : ι × Port d) : P v a = ∑ j ∈ Finset.range n, (P^[j+1] f) a := by
    simp only [v,P,freshPull,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Function.iterate_succ_apply']
    rfl
  have htel : (fun a => v a-P v a) = fun a => f a-(P^[n] f) a := by
    funext a
    have hh := Finset.sum_range_sub (f := fun j => (P^[j] f) a) n
    rw [he]
    change (∑ j ∈ Finset.range n, (P^[j] f) a) - _ = _
    rw [Finset.sum_sub_distrib] at hh
    simp only [Function.iterate_zero_apply] at hh
    linarith [hh]
  have hP (m : ℕ) : latticeNorm (P^[m] f) ≤ latticeNorm f := by
    induction m with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (freshPull_norm_contract L hd hp _).trans ih
  have hv := hres v
  change latticeNorm v ≤ C*latticeNorm (fun a => v a-P v a) at hv
  rw [htel] at hv
  exact hv.trans ((mul_le_mul_of_nonneg_left (latticeNorm_sub_le f _) hC).trans
    (by nlinarith [mul_le_mul_of_nonneg_left (hP n) hC]))

end LorentzMirror.Escape.RootLate
