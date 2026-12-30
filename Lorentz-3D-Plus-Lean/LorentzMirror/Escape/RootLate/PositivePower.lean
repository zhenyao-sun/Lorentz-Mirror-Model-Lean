import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

open Matrix
open scoped BigOperators Matrix Classical

namespace LorentzMirror.Escape.RootLate

variable {E : Type*} [Fintype E] [DecidableEq E]

noncomputable def finiteNorm (f : E → ℝ) : ℝ := Real.sqrt (∑ x, f x ^ 2)

theorem finiteNorm_nonneg (f : E → ℝ) : 0 ≤ finiteNorm f := Real.sqrt_nonneg _

theorem finiteNorm_sq (f : E → ℝ) : finiteNorm f ^ 2 = ∑ x, f x^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem sum_product_le_sqrt {I : Type*} (S : Finset I) (f g : I → ℝ) :
    (∑ i ∈ S, f i*g i) ≤ Real.sqrt (∑ i ∈ S, f i^2) * Real.sqrt (∑ i ∈ S, g i^2) := by
  have hf : 0 ≤ ∑ i ∈ S, f i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg : 0 ≤ ∑ i ∈ S, g i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt hf,Real.sq_sqrt hg]
  exact Finset.sum_mul_sq_le_sq_mul_sq S f g

theorem dot_finiteNorm_le (f g : E → ℝ) :
    f ⬝ᵥ g ≤ finiteNorm f * finiteNorm g :=
  sum_product_le_sqrt Finset.univ f g

private theorem powers_nonneg (P : Matrix E E ℝ) (hP : ∀ a b, 0 ≤ P a b) :
    ∀ (n : ℕ) a b, 0 ≤ (P^n) a b := by
  intro n
  induction n with
  | zero => intro a b; simp [Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    intro a b
    rw [pow_succ,Matrix.mul_apply]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (ih a i) (hP i b)

private theorem split_pair_power (P : Matrix E E ℝ) (f g : E → ℝ)
    (m a i : ℕ) (ha : a ≤ m) (hi : i ≤ m) :
    (P^a *ᵥ (P^i *ᵥ f)) ⬝ᵥ ((P.transpose)^(2*m-a-i) *ᵥ g) =
      g ⬝ᵥ (P^(2*m) *ᵥ f) := by
  rw [← Matrix.transpose_pow, Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← pow_add, ← pow_add]
  congr 3
  omega

private theorem squareFunction_bound (P : Matrix E E ℝ) (f : E → ℝ)
    (h : ∀ n : ℕ, finiteNorm (P^n *ᵥ f) ≤ finiteNorm f) (m : ℕ) :
    let F := fun x => Real.sqrt (∑ i ∈ Finset.range m, (P^i *ᵥ f) x ^ 2)
    finiteNorm F ≤ Real.sqrt m * finiteNorm f := by
  let F := fun x => Real.sqrt (∑ i ∈ Finset.range m, (P^i *ᵥ f) x ^ 2)
  change finiteNorm F ≤ _
  have he : finiteNorm F^2 = ∑ i ∈ Finset.range m, finiteNorm (P^i *ᵥ f)^2 := by
    rw [finiteNorm_sq]
    simp_rw [F,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [Finset.sum_comm]
    simp_rw [finiteNorm_sq]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
    (mul_nonneg (Real.sqrt_nonneg _) (finiteNorm_nonneg _))
  rw [he,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ ∑ _ ∈ Finset.range m, finiteNorm f^2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (finiteNorm_nonneg _) (h i) _
    _ = _ := by simp [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

private theorem cross_squareFunction (P : Matrix E E ℝ) (f g : E → ℝ)
    (m a : ℕ) (ha : a ≤ m) (x y : E) :
    (∑ i ∈ Finset.range (m+1), (P^i *ᵥ f) x * ((P.transpose)^(2*m-a-i) *ᵥ g) y) ≤
      Real.sqrt (∑ i ∈ Finset.range (2*m+1), (P^i *ᵥ f) x^2) *
        Real.sqrt (∑ i ∈ Finset.range (2*m+1), ((P.transpose)^i *ᵥ g) y^2) := by
  refine (sum_product_le_sqrt _ _ _).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    exact fun _ _ _ => sq_nonneg _
  · apply Real.sqrt_le_sqrt
    let t := fun i => 2*m-a-i
    let S := Finset.range (m+1)
    have ht : Set.InjOn t (S : Set ℕ) := by
      intro i hi j hj he
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      dsimp [t] at he
      omega
    have hS : S.image t ⊆ Finset.range (2*m+1) := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      apply Finset.mem_range.mpr
      dsimp [t]
      omega
    have he : (∑ i ∈ S, ((P.transpose)^(t i) *ᵥ g) y^2) =
        ∑ i ∈ S.image t, ((P.transpose)^i *ᵥ g) y^2 := (Finset.sum_image (f := fun i => ((P.transpose)^i *ᵥ g) y^2) ht).symm
    change (∑ i ∈ S, ((P.transpose)^(t i) *ᵥ g) y^2) ≤ _
    rw [he]
    exact Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)

private theorem orbit_sum_row (P : Matrix E E ℝ) (hP : ∀ a b, 0 ≤ P a b)
    (f g : E → ℝ) (m a : ℕ) (ha : a ≤ m)
    :
    let F := fun x => Real.sqrt (∑ i ∈ Finset.range (2*m+1), (P^i *ᵥ f) x^2)
    let G := fun y => Real.sqrt (∑ i ∈ Finset.range (2*m+1), ((P.transpose)^i *ᵥ g) y^2)
    (∑ i ∈ Finset.range (m+1), (P^a *ᵥ (P^i *ᵥ f)) ⬝ᵥ ((P.transpose)^(2*m-a-i) *ᵥ g)) ≤
      (P^a *ᵥ F) ⬝ᵥ G := by
  dsimp only
  unfold dotProduct
  simp_rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  simp_rw [mul_assoc,← Finset.mul_sum]
  have hs := cross_squareFunction P f g m a ha x y
  have ht := mul_le_mul_of_nonneg_left hs (powers_nonneg P hP a y x)
  convert ht using 1 <;> rfl

/-- A positive finite killed transition may be non-self-adjoint. Its
partial-sum resolvent nevertheless gives a power bound of order 1/m
on a block of 2m decisions. The proof sums a rectangle of decompositions
of the same power and uses Cauchy--Schwarz before summing the powers. -/
theorem positivePower_even_pair_bound (P : Matrix E E ℝ)
    (hP : ∀ a b, 0 ≤ P a b)
    (hcontract : ∀ n f, finiteNorm (P^n *ᵥ f) ≤ finiteNorm f)
    (hcontractT : ∀ n f, finiteNorm ((P.transpose)^n *ᵥ f) ≤ finiteNorm f)
    {C : ℝ} (hC : 0 ≤ C)
    (hpartial : ∀ n f, finiteNorm ((∑ a ∈ Finset.range n, P^a) *ᵥ f) ≤ C*finiteNorm f)
    (m : ℕ) (f g : E → ℝ) :
    g ⬝ᵥ (P^(2*m) *ᵥ f) ≤ (2*C/(m+1))*finiteNorm f*finiteNorm g := by
  let F := fun x => Real.sqrt (∑ i ∈ Finset.range (2*m+1), (P^i *ᵥ f) x^2)
  let G := fun y => Real.sqrt (∑ i ∈ Finset.range (2*m+1), ((P.transpose)^i *ᵥ g) y^2)
  have hF : finiteNorm F ≤ Real.sqrt (2*m+1:ℕ)*finiteNorm f :=
    squareFunction_bound P f (fun n => hcontract n f) (2*m+1)
  have hG : finiteNorm G ≤ Real.sqrt (2*m+1:ℕ)*finiteNorm g :=
    squareFunction_bound P.transpose g (fun n => hcontractT n g) (2*m+1)
  have hS : ((m:ℝ)+1)^2*(g ⬝ᵥ (P^(2*m) *ᵥ f)) ≤
      ((∑ a ∈ Finset.range (m+1), P^a) *ᵥ F) ⬝ᵥ G := by
    calc
      _ = ∑ a ∈ Finset.range (m+1), ∑ i ∈ Finset.range (m+1),
          (P^a *ᵥ (P^i *ᵥ f)) ⬝ᵥ ((P.transpose)^(2*m-a-i) *ᵥ g) := by
        apply Eq.symm
        have he (a i : ℕ) (ha : a ∈ Finset.range (m+1)) (hi : i ∈ Finset.range (m+1)) :=
          split_pair_power P f g m a i (Nat.le_of_lt_succ (Finset.mem_range.mp ha))
            (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        calc
          _ = ∑ _ ∈ Finset.range (m+1), ∑ _ ∈ Finset.range (m+1), g ⬝ᵥ (P^(2*m) *ᵥ f) :=
            Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun i hi => he a i ha hi
          _ = _ := by simp [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,pow_two,mul_assoc]
      _ ≤ ∑ a ∈ Finset.range (m+1), (P^a *ᵥ F) ⬝ᵥ G :=
        Finset.sum_le_sum fun a ha =>
          orbit_sum_row P hP f g m a (Nat.le_of_lt_succ (Finset.mem_range.mp ha))
      _ = _ := by
        rw [Matrix.sum_mulVec]
        simp only [dotProduct,Finset.sum_apply,Finset.sum_mul]
        rw [Finset.sum_comm]
  have hS' := hS.trans ((dot_finiteNorm_le _ G).trans
    (mul_le_mul_of_nonneg_right (hpartial _ F) (finiteNorm_nonneg _)))
  have hprod := mul_le_mul hF hG (finiteNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (finiteNorm_nonneg _))
  have hprod' : C*finiteNorm F*finiteNorm G ≤ C*((2*m+1:ℕ):ℝ)*finiteNorm f*finiteNorm g := by
    have h : Real.sqrt (2*m+1:ℕ)*finiteNorm f * (Real.sqrt (2*m+1:ℕ)*finiteNorm g) =
        ((2*m+1:ℕ):ℝ)*finiteNorm f*finiteNorm g := by
      rw [show Real.sqrt (2*m+1:ℕ)*finiteNorm f * (Real.sqrt (2*m+1:ℕ)*finiteNorm g) =
        (Real.sqrt (2*m+1:ℕ))^2*finiteNorm f*finiteNorm g by ring, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [h] at hprod
    nlinarith only [mul_le_mul_of_nonneg_left hprod hC]
  have hpos : 0 < (m:ℝ)+1 := by positivity
  have hcoef : ((2*m+1:ℕ):ℝ) ≤ 2*((m:ℝ)+1) := by norm_num; linarith
  have hh := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hC
    (mul_nonneg (finiteNorm_nonneg f) (finiteNorm_nonneg g)))
  have hfinal := hS'.trans (hprod'.trans (by nlinarith only [hh] :
    C*((2*m+1:ℕ):ℝ)*finiteNorm f*finiteNorm g ≤ (2*((m:ℝ)+1))*C*finiteNorm f*finiteNorm g))
  have hh' : ((m:ℝ)+1)^2*((2*C/(m+1))*finiteNorm f*finiteNorm g) =
      (2*((m:ℝ)+1))*C*finiteNorm f*finiteNorm g := by field_simp
  rw [← hh'] at hfinal
  exact le_of_mul_le_mul_left hfinal (sq_pos_of_pos hpos)

theorem finiteNorm_matrix_contract (P : Matrix E E ℝ) (hP : ∀ a b, 0 ≤ P a b)
    (hrow : ∀ a, ∑ b, P a b ≤ 1) (hcol : ∀ b, ∑ a, P a b ≤ 1)
    (f : E → ℝ) : finiteNorm (P *ᵥ f) ≤ finiteNorm f := by
  suffices h : finiteNorm (P *ᵥ f)^2 ≤ finiteNorm f^2 from
    le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (finiteNorm_nonneg _) h
  rw [finiteNorm_sq,finiteNorm_sq]
  have hJ (a : E) : (P *ᵥ f) a ^ 2 ≤ ∑ b, P a b * f b ^ 2 := by
    let u := fun b => Real.sqrt (P a b)
    let v := fun b => Real.sqrt (P a b)*f b
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset E) u v
    have hu (b : E) : u b*v b = P a b*f b := by
      change Real.sqrt (P a b)*(Real.sqrt (P a b)*f b) = _
      rw [← mul_assoc,Real.mul_self_sqrt (hP a b)]
    have h₁ (b : E) : u b^2 = P a b := Real.sq_sqrt (hP a b)
    have h₂ (b : E) : v b^2 = P a b*f b^2 := by
      dsimp [v]
      rw [mul_pow,Real.sq_sqrt (hP a b)]
    simp_rw [hu,h₁,h₂] at h
    exact h.trans (mul_le_of_le_one_left
      (Finset.sum_nonneg (fun b _ => mul_nonneg (hP a b) (sq_nonneg _))) (hrow a))
  calc
    _ ≤ ∑ a, ∑ b, P a b*f b^2 := Finset.sum_le_sum (fun a _ => hJ a)
    _ = ∑ b, (∑ a, P a b)*f b^2 := by rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum (fun b _ => mul_le_of_le_one_left (sq_nonneg _) (hcol b))

theorem finiteNorm_powers_contract (P : Matrix E E ℝ) (hP : ∀ a b, 0 ≤ P a b)
    (hrow : ∀ a, ∑ b, P a b ≤ 1) (hcol : ∀ b, ∑ a, P a b ≤ 1)
    (n : ℕ) (f : E → ℝ) : finiteNorm (P^n *ᵥ f) ≤ finiteNorm f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',← Matrix.mulVec_mulVec]
    exact (finiteNorm_matrix_contract P hP hrow hcol _).trans ih

theorem positivePower_even_norm_bound (P : Matrix E E ℝ)
    (hP : ∀ a b, 0 ≤ P a b) (hrow : ∀ a, ∑ b, P a b ≤ 1)
    (hcol : ∀ b, ∑ a, P a b ≤ 1)
    {C : ℝ} (hC : 0 ≤ C)
    (hpartial : ∀ n f, finiteNorm ((∑ a ∈ Finset.range n, P^a) *ᵥ f) ≤ C*finiteNorm f)
    (m : ℕ) (f : E → ℝ) :
    finiteNorm (P^(2*m) *ᵥ f) ≤ (2*C/(m+1))*finiteNorm f := by
  let g := P^(2*m) *ᵥ f
  have h := positivePower_even_pair_bound P hP (finiteNorm_powers_contract P hP hrow hcol)
    (finiteNorm_powers_contract P.transpose (fun a b => hP b a) hcol hrow) hC hpartial m f g
  change g ⬝ᵥ g ≤ (2*C/(m+1))*finiteNorm f*finiteNorm g at h
  have hs : g ⬝ᵥ g = finiteNorm g*finiteNorm g := by
    rw [← pow_two,finiteNorm_sq]
    unfold dotProduct
    simp [pow_two]
  rw [hs] at h
  have hg := finiteNorm_nonneg g
  rcases hg.eq_or_lt with he | hp
  · rw [show finiteNorm (P^(2*m) *ᵥ f) = 0 from he.symm]
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hC) (by positivity)) (finiteNorm_nonneg _)
  · exact le_of_mul_le_mul_right h hp

end LorentzMirror.Escape.RootLate
