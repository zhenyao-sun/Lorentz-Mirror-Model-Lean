import LorentzMirror.Escape.Retention.BoxArmCoercivity

namespace LorentzMirror.Retention.ExteriorLinks

open scoped Classical BigOperators

variable {ι : Type*} [Fintype ι] {d : ℕ} (links : ExteriorLinks ι d)

def turnVelocity : (ι × Port d) ≃ (ι × Port d) where
  toFun a := (a.1,a.2.opposite)
  invFun a := (a.1,a.2.opposite)
  left_inv a := by simp
  right_inv a := by simp

theorem forwardApply_formula (p : ℝ) (f : ι × Port d → ℝ) (a : ι × Port d) :
    links.forwardApply p f a = ∑ y, links.kernel p (turnVelocity a) y * f (turnVelocity y) := by
  rw [links.kernel_apply_eq_scatterApply_pull]
  rfl

theorem forwardApply_norm_sq_le {p : ℝ} (hp : p ∈ Set.Icc 0 1) (f : ι × Port d → ℝ) :
    (∑ a, (links.forwardApply p f a)^2) ≤ ∑ a, (f a)^2 := by
  let g := f ∘ (turnVelocity : (ι × Port d) ≃ (ι × Port d))
  have h := links.kernel_apply_sq_le hp g
  have ht := Equiv.sum_comp turnVelocity (fun a => (∑ y, links.kernel p a y * g y)^2)
  have hu := Equiv.sum_comp turnVelocity (fun a => (f a)^2)
  change (∑ a, (∑ y, links.kernel p (turnVelocity a) y * f (turnVelocity y))^2) =
    (∑ a, (∑ y, links.kernel p a y * g y)^2) at ht
  simp_rw [← links.forwardApply_formula p f] at ht
  rw [ht]
  exact h.trans_eq hu

theorem forwardApply_iterate_norm_sq_le {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (f : ι × Port d → ℝ) (k : ℕ) :
    (∑ a, ((links.forwardApply p)^[k] f a)^2) ≤ ∑ a, (f a)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (links.forwardApply_norm_sq_le hp _).trans ih

/-- The partial potential sum of the actual fixed-exterior fresh walk. -/
noncomputable def freshPotential (p : ℝ) (f : ι × Port d → ℝ) (N : ℕ) (a : ι × Port d) : ℝ :=
  ∑ k ∈ Finset.range N, (links.forwardApply p)^[k] f a

theorem freshPotential_residual (p : ℝ) (f : ι × Port d → ℝ) (N : ℕ) (a : ι × Port d) :
    links.freshPotential p f N a - links.forwardApply p (links.freshPotential p f N) a =
      f a - (links.forwardApply p)^[N] f a := by
  have hsum : links.forwardApply p (links.freshPotential p f N) a =
      ∑ k ∈ Finset.range N, (links.forwardApply p)^[k+1] f a := by
    rw [links.forwardApply_formula]
    simp_rw [freshPotential,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Function.iterate_succ_apply',links.forwardApply_formula]
  rw [freshPotential,hsum,← Finset.sum_sub_distrib,Finset.sum_range_sub']
  simp

/-- A resolvent bound controls the partial potential sums uniformly
in the horizon, by contraction and the exact potential residual. -/
theorem freshPotential_norm_le_of_resolvent (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (R : ℝ) (hR : 0 ≤ R)
    (resolvent : ∀ g : ι × Port d → ℝ,
      Real.sqrt (∑ x, (g x)^2) ≤ R * Real.sqrt (∑ x, (g x-links.forwardApply p g x)^2))
    (f : ι × Port d → ℝ) (N : ℕ) :
    Real.sqrt (∑ x, (links.freshPotential p f N x)^2) ≤ 2*R*Real.sqrt (∑ x, (f x)^2) := by
  let g := links.freshPotential p f N
  let F := ∑ x, (f x)^2
  have hF : 0 ≤ F := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hi := links.forwardApply_iterate_norm_sq_le hp f N
  have hres : (∑ x, (g x-links.forwardApply p g x)^2) ≤ 4*F := by
    simp_rw [g,links.freshPotential_residual]
    calc
      _ ≤ ∑ x, (2*(f x)^2+2*((links.forwardApply p)^[N] f x)^2) := by
        refine Finset.sum_le_sum fun x _ => ?_
        nlinarith only [sq_nonneg (f x+(links.forwardApply p)^[N] f x)]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
        change (2*F+2*∑ a, ((links.forwardApply p)^[N] f a)^2) ≤ _
        linarith
  have hs : Real.sqrt (∑ x, (g x-links.forwardApply p g x)^2) ≤ 2*Real.sqrt F := by
    refine (Real.sqrt_le_sqrt hres).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact (resolvent g).trans ((mul_le_mul_of_nonneg_left hs hR).trans_eq (by ring))

variable {B : ℕ} (linksBox : ExteriorLinks (IndexedBox d B) d)

/-- A uniform partial potential bound for the cubical fresh operator.
This is the bound used before the finite-time killing iteration. -/
theorem box_freshPotential_norm_le [NeZero B] (hd : 2 ≤ d) (p : ℝ)
    (hp : p ∈ Set.Icc 0 1) (hb : 1 ≤ (B : ℝ)*p) (hstep : linksBox.BoxInteriorSteps)
    (i : Fin d) (rows : Finset (IndexedBox d B)) (hne : rows.Nonempty)
    (hrows : ∀ x ∈ rows, x i = 0)
    (hkill : ∀ x ∈ rows, ∀ j : Fin B, j.val+1 = B →
      linksBox.move (Function.update x i j,(i,true)) = none)
    (f : IndexedBox d B × Port d → ℝ) (N : ℕ) :
    let θ := (Fintype.card (IndexedBox d B) : ℝ) / ((armedBoxSites i rows).card : ℝ)
    let C := 2+16*(d : ℝ)^2*(1+2*θ)+16*(d : ℝ)*θ
    Real.sqrt (∑ x, (linksBox.freshPotential p f N x)^2) ≤
      220*C*(B : ℝ)^2*p * Real.sqrt (∑ x, (f x)^2) := by
  intro θ C
  have hθ : 0 ≤ θ := by positivity
  have hC : 0 ≤ C := by positivity
  have hR : 0 ≤ 110*C*(B : ℝ)^2*p := by have hp0 := hp.1; positivity
  have H := linksBox.freshPotential_norm_le_of_resolvent p hp _ hR
    (fun g => linksBox.box_arm_resolvent hd p hp hb hstep i rows hne hrows hkill g) f N
  exact H.trans_eq (by ring)

end LorentzMirror.Retention.ExteriorLinks
