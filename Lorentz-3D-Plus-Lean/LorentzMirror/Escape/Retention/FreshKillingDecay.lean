import LorentzMirror.Escape.Retention.FreshPotentialSum
import LorentzMirror.Escape.Retention.PositiveKernelDecay

namespace LorentzMirror.Retention.ExteriorLinks

open Matrix
open scoped Classical BigOperators Matrix

variable {ι : Type*} [Fintype ι] {d : ℕ} (links : ExteriorLinks ι d)

/-- The actual fixed-exterior fresh matrix in velocity coordinates. -/
noncomputable def forwardMatrix (p : ℝ) : Matrix (ι × Port d) (ι × Port d) ℝ :=
  fun x y => links.kernel p (turnVelocity x) (turnVelocity y)

theorem forwardMatrix_mulVec (p : ℝ) (f : ι × Port d → ℝ) :
    links.forwardMatrix p *ᵥ f = links.forwardApply p f := by
  funext x
  rw [links.forwardApply_formula]
  change (∑ y, links.kernel p (turnVelocity x) (turnVelocity y) * f y) = _
  have h := Equiv.sum_comp turnVelocity (fun y => links.kernel p (turnVelocity x) y * f (turnVelocity y))
  have hh (y : ι × Port d) : turnVelocity (turnVelocity y) = y := turnVelocity.left_inv y
  simpa only [hh] using h

theorem forwardMatrix_pow_mulVec [DecidableEq ι] (p : ℝ) (f : ι × Port d → ℝ) (k : ℕ) :
    (links.forwardMatrix p)^k *ᵥ f = (links.forwardApply p)^[k] f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',← Matrix.mulVec_mulVec,ih,links.forwardMatrix_mulVec,Function.iterate_succ_apply']

private theorem forwardMatrix_row_le {p : ℝ} (hp : p ∈ Set.Icc 0 1) (x : ι × Port d) :
    ∑ y, links.forwardMatrix p x y ≤ 1 :=
  (Equiv.sum_comp turnVelocity (fun y => links.kernel p (turnVelocity x) y)).le.trans
    (links.kernel_row_sum_le hp _)

theorem forwardMatrix_col_le {p : ℝ} (y : ι × Port d) :
    ∑ x, links.forwardMatrix p x y ≤ 1 := by
  have he := Equiv.sum_comp turnVelocity (fun x => links.kernel p x (turnVelocity y))
  refine he.le.trans ?_
  rw [links.kernel_col_sum]
  split <;> norm_num

theorem forwardMatrix_transpose_norm_le {p : ℝ} (hp : p ∈ Set.Icc 0 1) (f : ι × Port d → ℝ) :
    countNorm ((links.forwardMatrix p)ᵀ *ᵥ f) ≤ countNorm f := by
  let P := (links.forwardMatrix p)ᵀ
  have hn (x y) : 0 ≤ P x y := links.kernel_nonneg hp _ _
  have ha (x : ι × Port d) : (P *ᵥ f) x ^ 2 ≤ ∑ y, P x y * (f y)^2 := by
    change (∑ y, P x y * f y)^2 ≤ _
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (f := P x) (g := fun y => P x y * (f y)^2)
      (fun y _ => hn x y) (fun y _ => mul_nonneg (hn x y) (sq_nonneg _))
      (r := fun y => P x y * f y) (fun _ _ => le_of_eq (by ring))).trans ?_
    have hc : (∑ y, P x y) ≤ 1 := links.forwardMatrix_col_le (p := p) x
    exact (mul_le_mul_of_nonneg_right hc
      (Finset.sum_nonneg fun y _ => mul_nonneg (hn x y) (sq_nonneg (f y)))).trans_eq (one_mul _)
  unfold countNorm
  apply Real.sqrt_le_sqrt
  refine (Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => ha x).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_mul]
  have hr : (∑ x, P x y) ≤ 1 := links.forwardMatrix_row_le hp y
  exact (mul_le_mul_of_nonneg_right hr (sq_nonneg (f y))).trans_eq (one_mul _)

/-- Iterate a half-norm time block for the actual fixed-exterior
fresh matrix. This form applies to both cubes and clipped rectangles. -/
theorem fresh_block_decay_of_potential [DecidableEq ι] {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (R : ℝ) (hR : 0 ≤ R)
    (potential : ∀ (N : ℕ) (f : ι × Port d → ℝ),
      countNorm (links.freshPotential p f N) ≤ R*countNorm f)
    (m k : ℕ) (hm : 2*R ≤ ((m+1 : ℕ) : ℝ)) (f : ι × Port d → ℝ) :
    countNorm ((links.forwardApply p)^[2*m*k] f) ≤ (1/2 : ℝ)^k * countNorm f := by
  let P := links.forwardMatrix p
  have hn (x y) : 0 ≤ P x y := links.kernel_nonneg hp _ _
  have hc (f : ι × Port d → ℝ) : countNorm (P *ᵥ f) ≤ countNorm f := by
    unfold countNorm
    rw [links.forwardMatrix_mulVec]
    exact Real.sqrt_le_sqrt (links.forwardApply_norm_sq_le hp f)
  have ha (f : ι × Port d → ℝ) : countNorm (Pᵀ *ᵥ f) ≤ countNorm f :=
    links.forwardMatrix_transpose_norm_le hp f
  have hpot (k : ℕ) (f : ι × Port d → ℝ) :
      countNorm (fun x => ∑ j ∈ Finset.range (k+1), ((P^j) *ᵥ f) x) ≤ R*countNorm f := by
    unfold P countNorm
    simp_rw [links.forwardMatrix_pow_mulVec]
    exact potential (k+1) f
  rw [← links.forwardMatrix_pow_mulVec]
  exact positiveKernel_block_decay P hn hc ha R hR hpot m hm f k

variable {B : ℕ} (box : ExteriorLinks (IndexedBox d B) d)

/-- Exponential killing at integer blocks for the actual fixed-exterior
fresh chain in a cubical cell with physically armed rows. The half-life
is linear in the potential bound and therefore in the arm-volume ratio. -/
theorem cubicalFresh_block_decay [NeZero B] (hd : 2 ≤ d) (p : ℝ)
    (hp : p ∈ Set.Icc 0 1) (hb : 1 ≤ (B : ℝ)*p) (hstep : box.BoxInteriorSteps)
    (i : Fin d) (rows : Finset (IndexedBox d B)) (hne : rows.Nonempty)
    (hrows : ∀ x ∈ rows, x i = 0)
    (hkill : ∀ x ∈ rows, ∀ j : Fin B, j.val+1 = B →
      box.move (Function.update x i j,(i,true)) = none)
    (m k : ℕ) (f : IndexedBox d B × Port d → ℝ) :
    let θ := (Fintype.card (IndexedBox d B) : ℝ) / ((armedBoxSites i rows).card : ℝ)
    let C := 2+16*(d : ℝ)^2*(1+2*θ)+16*(d : ℝ)*θ
    440*C*(B : ℝ)^2*p ≤ ((m+1 : ℕ) : ℝ) →
    countNorm ((box.forwardApply p)^[2*m*k] f) ≤ (1/2 : ℝ)^k * countNorm f := by
  intro θ C hm
  let R := 220*C*(B : ℝ)^2*p
  have hθ : 0 ≤ θ := by positivity
  have hC : 0 ≤ C := by positivity
  have hR : 0 ≤ R := by dsimp [R]; have hp0 := hp.1; positivity
  exact box.fresh_block_decay_of_potential hp R hR
    (fun N f => box.box_freshPotential_norm_le hd p hp hb hstep i rows hne hrows hkill f N)
    m k (by linarith only [hm]) f

end LorentzMirror.Retention.ExteriorLinks
