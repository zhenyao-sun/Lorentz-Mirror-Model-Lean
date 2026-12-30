import LorentzMirror.Escape.RootLate.PositivePower
import LorentzMirror.Escape.RootLate.FreshResidual

open Matrix
open scoped BigOperators Matrix Classical

namespace LorentzMirror.Escape.RootLate

open Retention

variable {ι : Type*} [Fintype ι] {d : ℕ}

noncomputable def freshMatrix (L : ExteriorLinks ι d) (p : ℝ) :
    Matrix (ι × Port d) (ι × Port d) ℝ := fun x y => L.kernel p x y

theorem freshMatrix_mulVec (L : ExteriorLinks ι d) (p : ℝ) (f : ι × Port d → ℝ) :
    freshMatrix L p *ᵥ f = freshPull L p f := rfl

theorem freshMatrix_row_sum_le (L : ExteriorLinks ι d) (p : ℝ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (x : ι × Port d) :
    ∑ y, freshMatrix L p x y ≤ 1 := by
  simp only [freshMatrix,ExteriorLinks.kernel]
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum (g := freshScatter p x.2) ?_) (freshScatter_row_sum p x.2).le
  intro b _
  cases he : L.move (x.1,b) with
  | none =>
    have hNon : 0 ≤ freshScatter p x.2 b := by
      rw [freshScatter_eq_siteLaw hp]
      exact ENNReal.toReal_nonneg
    simpa [he] using hNon
  | some y => simp [he]

theorem freshMatrix_col_sum_le (L : ExteriorLinks ι d) (p : ℝ) (y : ι × Port d) :
    ∑ x, freshMatrix L p x y ≤ 1 := by
  simp only [freshMatrix,L.kernel_col_sum]
  split <;> norm_num

theorem freshMatrix_pow_mulVec (L : ExteriorLinks ι d) (p : ℝ)
    (n : ℕ) (f : ι × Port d → ℝ) :
    (freshMatrix L p)^n *ᵥ f = (freshPull L p)^[n] f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',← Matrix.mulVec_mulVec, ih,freshMatrix_mulVec,Function.iterate_succ_apply']

theorem fresh_decay_block (L : ExteriorLinks ι d) (hd : 2 ≤ d)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {C : ℝ} (hC : 0 ≤ C)
    (hres : ∀ f : ι × Port d → ℝ,
      latticeNorm f ≤ C*latticeNorm (fun a => f a-freshPull L p f a))
    (m : ℕ) (f : ι × Port d → ℝ) :
    latticeNorm ((freshPull L p)^[2*m] f) ≤ (4*C/(m+1))*latticeNorm f := by
  have hpartial (n : ℕ) (f : ι × Port d → ℝ) :
      finiteNorm ((∑ a ∈ Finset.range n, (freshMatrix L p)^a) *ᵥ f) ≤ 2*C*finiteNorm f := by
    rw [Matrix.sum_mulVec]
    simp_rw [freshMatrix_pow_mulVec]
    have he : (∑ a ∈ Finset.range n, (freshPull L p)^[a] f) =
        fun y => ∑ a ∈ Finset.range n, (freshPull L p)^[a] f y := by
      funext y
      simp only [Finset.sum_apply]
    rw [he]
    exact fresh_partial_sum_norm_bound L hd hp hC hres f n
  have h := positivePower_even_norm_bound (freshMatrix L p) (L.kernel_nonneg hp)
    (freshMatrix_row_sum_le L p hp) (freshMatrix_col_sum_le L p)
    (mul_nonneg (by norm_num) hC) hpartial m f
  rw [freshMatrix_pow_mulVec] at h
  rw [show 2*(2*C) = 4*C by ring] at h
  exact h

theorem fresh_decay_blocks (L : ExteriorLinks ι d) (hd : 2 ≤ d)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {C : ℝ} (hC : 0 ≤ C)
    (hres : ∀ f : ι × Port d → ℝ,
      latticeNorm f ≤ C*latticeNorm (fun a => f a-freshPull L p f a))
    (m q : ℕ) (hm : 8*C ≤ (m:ℝ)+1) (f : ι × Port d → ℝ) :
    latticeNorm ((freshPull L p)^[q*(2*m)] f) ≤ (1/2:ℝ)^q*latticeNorm f := by
  have hb (g : ι × Port d → ℝ) : latticeNorm ((freshPull L p)^[2*m] g) ≤ (1/2:ℝ)*latticeNorm g := by
    refine (fresh_decay_block L hd hp hC hres m g).trans (mul_le_mul_of_nonneg_right ?_ (latticeNorm_nonneg g))
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,Nat.add_comm,Function.iterate_add_apply,pow_succ']
    exact (hb _).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ih (by norm_num : 0 ≤ (1/2:ℝ)))

private theorem survival_mass_eq (L : ExteriorLinks ι d) (p : ℝ) (mass : ι × Port d → ℝ)
    (n : ℕ) :
    ∑ y, (propagateMass (L.kernel p))^[n] mass y =
      mass ⬝ᵥ ((freshMatrix L p)^n *ᵥ (fun _ => 1)) := by
  have he (mu : ι × Port d → ℝ) : propagateMass (L.kernel p) mu =
      (freshMatrix L p).transpose *ᵥ mu := by
    funext y
    unfold propagateMass Matrix.mulVec dotProduct
    simp [freshMatrix,mul_comm]
  have hpow (n : ℕ) : (propagateMass (L.kernel p))^[n] mass =
      (freshMatrix L p).transpose^n *ᵥ mass := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',he,ih,Matrix.mulVec_mulVec,pow_succ']
  rw [hpow,← Matrix.transpose_pow]
  have h := Matrix.dotProduct_transpose_mulVec ((freshMatrix L p)^n)
    (fun _ : ι × Port d => (1:ℝ)) mass
  exact (by simpa [dotProduct] using h)

theorem fresh_survival_after_blocks (L : ExteriorLinks ι d) (hd : 2 ≤ d)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {C : ℝ} (hC : 0 ≤ C)
    (hres : ∀ f : ι × Port d → ℝ,
      latticeNorm f ≤ C*latticeNorm (fun a => f a-freshPull L p f a))
    (mass : ι × Port d → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hmass : ∀ x, 0 ≤ mass x ∧ mass x ≤ A) (htotal : ∑ x, mass x ≤ 1)
    (m q : ℕ) (hm : 8*C ≤ (m:ℝ)+1) :
    (∑ y, (propagateMass (L.kernel p))^[q*(2*m)] mass y) ≤
      (1/2:ℝ)^q * Real.sqrt (A*Fintype.card (ι × Port d)) := by
  rw [survival_mass_eq,freshMatrix_pow_mulVec]
  let g := (freshPull L p)^[q*(2*m)] (fun _ => 1)
  have hmu : latticeNorm mass ≤ Real.sqrt A := by
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ∑ x, A*mass x := Finset.sum_le_sum fun x _ => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hmass x).2 (hmass x).1
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right hA htotal
  have hg : latticeNorm g ≤ (1/2:ℝ)^q*Real.sqrt (Fintype.card (ι × Port d)) := by
    have hh := fresh_decay_blocks L hd hp hC hres m q hm (fun _ => 1)
    simpa [g,latticeNorm,latticeNormSq] using hh
  have ht : mass ⬝ᵥ g ≤ latticeNorm mass*latticeNorm g :=
    dot_finiteNorm_le mass g
  exact ht.trans ((mul_le_mul hmu hg (latticeNorm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by
    rw [Real.sqrt_mul hA]
    ring))

theorem fresh_survival_antitone (L : ExteriorLinks ι d) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (mass : ι × Port d → ℝ) (hmu : ∀ x, 0 ≤ mass x) :
    Antitone (fun n => ∑ y, (propagateMass (L.kernel p))^[n] mass y) := by
  let P := propagateMass (L.kernel p)
  have hpos (n : ℕ) (x : ι × Port d) : 0 ≤ (P^[n] mass) x := by
    induction n generalizing x with
    | zero => exact hmu x
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact Finset.sum_nonneg fun y _ => mul_nonneg (ih y) (L.kernel_nonneg hp y x)
  apply antitone_nat_of_succ_le
  intro n
  simp only [Function.iterate_succ_apply']
  change (∑ y, ∑ x, (P^[n] mass) x * L.kernel p x y) ≤ _
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (hpos n x) (freshMatrix_row_sum_le L p hp x)

end LorentzMirror.Escape.RootLate
