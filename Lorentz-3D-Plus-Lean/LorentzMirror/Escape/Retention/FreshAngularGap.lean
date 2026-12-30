import LorentzMirror.Escape.Retention.ExteriorKernel
import LorentzMirror.Escape.Retention.LineExpansion
import Mathlib.Analysis.Real.Sqrt

namespace LorentzMirror.Retention

open scoped Classical BigOperators

variable {d : ℕ}

/-- Apply the actual fresh scattering matrix to a function of the
departing half-port. -/
noncomputable def scatterApply (p : ℝ) (f : Port d → ℝ) (a : Port d) : ℝ :=
  ∑ b, freshScatter p a b * f b

/-- Removing the constant angular mode leaves a combination of the
identity and reversal. Both operators preserve the counting norm. -/
theorem scatterApply_of_sum_zero (p : ℝ) (f : Port d → ℝ) (hf : ∑ b, f b = 0)
    (a : Port d) :
    scatterApply p f a = (1-p)*f a.opposite -
      (p / ((Fintype.card (Port d) : ℝ)-1))*f a := by
  unfold scatterApply freshScatter
  simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  rw [← Finset.sum_erase_add (s := (Finset.univ : Finset (Port d)))
    (f := fun b => if b ≠ a then p / ((Fintype.card (Port d) : ℝ)-1) * f b else 0)
    (Finset.mem_univ a)]
  simp only [ne_eq,not_true_eq_false,ite_false,add_zero]
  rw [Finset.sum_congr rfl
    (g := fun b => p / ((Fintype.card (Port d) : ℝ)-1) * f b)
    (fun b hb => ite_eq_left (Finset.ne_of_mem_erase hb)), ← Finset.mul_sum]
  have he : (∑ b ∈ (Finset.univ : Finset (Port d)).erase a, f b) = -f a := by
    have ht := Finset.sum_erase_add (s := (Finset.univ : Finset (Port d)))
      (f := f) (Finset.mem_univ a)
    rw [hf] at ht
    linarith
  rw [he]
  ring

/-- The exact fresh scattering law loses at least `p/2` of squared
counting norm on its angular mean-zero part in dimension at least two. -/
theorem scatterApply_gap_of_sum_zero (hd : 2 ≤ d) (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (f : Port d → ℝ) (hf : ∑ b, f b = 0) :
    (∑ a, (scatterApply p f a)^2) ≤ (1-p/2)*(∑ a, (f a)^2) := by
  let A := 1-p
  let D : ℝ := (Fintype.card (Port d) : ℝ)-1
  let B := p / D
  have hD : 2 ≤ D := by
    have hcard : Fintype.card (Port d) = 2*d := by simp [Port,Fintype.card_prod,Nat.mul_comm]
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [D]
    rw [hcard,Nat.cast_mul,Nat.cast_ofNat]
    linarith
  have hA : 0 ≤ A := sub_nonneg.mpr hp.2
  have hB : 0 ≤ B := div_nonneg hp.1 (by linarith)
  have hBd : B ≤ p/2 := by
    change p/D ≤ _
    rw [div_le_div_iff₀ (by linarith : 0 < D) (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hD hp.1
  have hsum : A+B ≤ 1-p/2 := by dsimp [A]; linarith
  have hsum1 : A+B ≤ 1 := hsum.trans (by linarith [hp.1])
  have hsq : (A+B)^2 ≤ 1-p/2 := by
    calc
      _ ≤ A+B := by nlinarith [mul_nonneg (add_nonneg hA hB) (sub_nonneg.mpr hsum1)]
      _ ≤ _ := hsum
  have hrev : (∑ a : Port d, (f a.opposite)^2) = ∑ a, (f a)^2 := by
    let rev : Port d ≃ Port d := ⟨Port.opposite, Port.opposite, Port.opposite_opposite, Port.opposite_opposite⟩
    exact Equiv.sum_comp rev (fun a => (f a)^2)
  calc
    _ ≤ ∑ a : Port d, (A+B)*(A*(f a.opposite)^2 + B*(f a)^2) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [scatterApply_of_sum_zero p f hf]
      change (A*f a.opposite - B*f a)^2 ≤ _
      nlinarith [mul_nonneg (mul_nonneg hA hB) (sq_nonneg (f a.opposite + f a))]
    _ = (A+B)^2 * (∑ a, (f a)^2) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hrev]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Additive constants are fixed by fresh scattering. -/
theorem scatterApply_add_const (p : ℝ) (f : Port d → ℝ) (c : ℝ) (a : Port d) :
    scatterApply p (fun b => f b + c) a = scatterApply p f a + c := by
  unfold scatterApply
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,freshScatter_row_sum,one_mul]

/-- Fresh scattering preserves the angular sum. -/
theorem scatterApply_sum (p : ℝ) (f : Port d → ℝ) :
    (∑ a, scatterApply p f a) = ∑ a, f a := by
  unfold scatterApply
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,freshScatter_col_sum,one_mul]

/-- Squared counting norm splits into centered angular variation and
the squared norm of the angular mean. -/
theorem scatterApply_gap (hd : 2 ≤ d) (p : ℝ) (hp : p ∈ Set.Icc 0 1) (f : Port d → ℝ) :
    let m := (∑ a, f a)/(Fintype.card (Port d) : ℝ)
    (p/2)*(∑ a, (f a-m)^2) ≤ (∑ a, (f a)^2) - ∑ a, (scatterApply p f a)^2 := by
  intro m
  have hn : (Fintype.card (Port d) : ℝ) ≠ 0 := by
    rw [show Fintype.card (Port d) = 2*d by simp [Port,Fintype.card_prod,Nat.mul_comm]]
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    push_cast
    positivity
  let g (a : Port d) := f a-m
  have hg : (∑ a, g a) = 0 := by
    simp only [g,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    dsimp [m]
    field_simp
    ring
  have hsplit (u : Port d → ℝ) (hu : ∑ a, u a = 0) :
      (∑ a, (u a + m)^2) = (∑ a, (u a)^2) + (Fintype.card (Port d) : ℝ)*m^2 := by
    calc
      _ = ∑ a, ((u a)^2 + (2*m*u a + m^2)) := Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hu,mul_zero,zero_add,
          Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  have hf (a : Port d) : f a = g a + m := by simp [g]
  have hs (a : Port d) : scatterApply p f a = scatterApply p g a + m := by
    rw [← scatterApply_add_const]
    exact congrArg (fun u => scatterApply p u a) (funext hf)
  have hfE : (∑ a, (f a)^2) = (∑ a, (g a)^2) + (Fintype.card (Port d) : ℝ)*m^2 := by
    conv_lhs => enter [2,a]; rw [hf a]
    exact hsplit g hg
  have hsE : (∑ a, (scatterApply p f a)^2) =
      (∑ a, (scatterApply p g a)^2) + (Fintype.card (Port d) : ℝ)*m^2 := by
    conv_lhs => enter [2,a]; rw [hs a]
    exact hsplit _ (by rw [scatterApply_sum,hg])
  have hgap := scatterApply_gap_of_sum_zero hd p hp g hg
  rw [hfE,hsE]
  change (p/2)*(∑ a, (g a)^2) ≤ _
  linarith

/-- Index the incoming port by the physical direction of motion.
With this convention the blank part of scattering is the identity. -/
noncomputable def scatterForward (p : ℝ) (f : Port d → ℝ) (a : Port d) : ℝ :=
  scatterApply p f a.opposite

/-- Fresh scattering in velocity coordinates differs from the
identity only on the angular mean-zero part and at order `p`. -/
theorem scatterForward_sub_sq_le (hd : 2 ≤ d) (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (f : Port d → ℝ) :
    let m := (∑ a, f a)/(Fintype.card (Port d) : ℝ)
    (∑ a, (scatterForward p f a-f a)^2) ≤ (4*p^2)*(∑ a, (f a-m)^2) := by
  intro m
  let n : ℝ := Fintype.card (Port d)
  let q := p/(n-1)
  have hn : 2 ≤ n := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [n]
    rw [show Fintype.card (Port d) = 2*d by simp [Port,Fintype.card_prod,Nat.mul_comm]]
    push_cast
    linarith
  have hn0 : n ≠ 0 := by linarith
  have hq0 : 0 ≤ q := div_nonneg hp.1 (by linarith)
  have hq : q ≤ p := by
    change p/(n-1) ≤ _
    apply (div_le_iff₀ (by linarith : 0 < n-1)).mpr
    nlinarith only [mul_nonneg hp.1 (show 0 ≤ n-2 by linarith)]
  let g (a : Port d) := f a-m
  have hg : (∑ a, g a) = 0 := by
    simp only [g,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    change _ - n * (_ / n) = 0
    field_simp
    ring
  have hrev : (∑ a : Port d, (g a.opposite)^2) = ∑ a, (g a)^2 := by
    let rev : Port d ≃ Port d := ⟨Port.opposite,Port.opposite,Port.opposite_opposite,Port.opposite_opposite⟩
    exact Equiv.sum_comp rev (fun a => (g a)^2)
  have hpoint (a : Port d) :
      scatterForward p f a - f a = -(p * g a + q * g a.opposite) := by
    unfold scatterForward
    have hfa : f = fun a => g a + m := by funext x; simp [g]
    rw [show scatterApply p f a.opposite = scatterApply p g a.opposite + m by
      rw [← scatterApply_add_const,← hfa],
      scatterApply_of_sum_zero p g hg,Port.opposite_opposite]
    change (1-p)*g a-q*g a.opposite+m-f a = _
    have he : f a = g a+m := congrFun hfa a
    rw [he]
    ring
  have hc : (p+q)^2 ≤ 4*p^2 := by
    have h := pow_le_pow_left₀ (add_nonneg hp.1 hq0) (show p+q ≤ 2*p by linarith) 2
    nlinarith only [h]
  calc
    _ ≤ ∑ a : Port d, (p+q)*(p*(g a)^2 + q*(g a.opposite)^2) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [hpoint]
      nlinarith only [mul_nonneg (mul_nonneg hp.1 hq0) (sq_nonneg (g a-g a.opposite))]
    _ = (p+q)^2*(∑ a, (g a)^2) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hrev]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ => sq_nonneg _)

namespace ExteriorLinks

variable {ι : Type*} [Fintype ι] (links : ExteriorLinks ι d)

/-- Killing removes exactly the scattering contributions of ports
without a live destination. -/
theorem kernel_row_sum_le {p : ℝ} (hp : p ∈ Set.Icc 0 1) (a : ι × Port d) :
    (∑ y, links.kernel p a y) ≤ 1 := by
  unfold kernel
  rw [Finset.sum_comm,← freshScatter_row_sum p a.2]
  refine Finset.sum_le_sum fun b _ => ?_
  cases h : links.move (a.1,b) with
  | none => simpa [h] using freshScatter_nonneg hp a.2 b
  | some y =>
    simp [h]

/-- The fresh substochastic operator is a contraction on squared
counting norm for every fixed exterior partial permutation. -/
theorem kernel_apply_sq_le {p : ℝ} (hp : p ∈ Set.Icc 0 1) (f : ι × Port d → ℝ) :
    (∑ a, (∑ y, links.kernel p a y * f y)^2) ≤ ∑ y, (f y)^2 := by
  have ha (a : ι × Port d) :
      (∑ y, links.kernel p a y * f y)^2 ≤ ∑ y, links.kernel p a y * (f y)^2 := by
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (f := links.kernel p a) (g := fun y => links.kernel p a y * (f y)^2)
      (fun y _ => links.kernel_nonneg hp a y)
      (fun y _ => mul_nonneg (links.kernel_nonneg hp a y) (sq_nonneg _))
      (r := fun y => links.kernel p a y * f y) (fun _ _ => le_of_eq (by ring))).trans ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (links.kernel_row_sum_le hp a)
      (Finset.sum_nonneg fun y _ => mul_nonneg (links.kernel_nonneg hp a y) (sq_nonneg _))
  refine (Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => ha a).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_mul,links.kernel_col_sum]
  split <;> simp [sq_nonneg]

/-- Pull back an arrival test through the fixed exterior, assigning
zero to killed departures. -/
noncomputable def pull (f : ι × Port d → ℝ) (a : ι × Port d) : ℝ :=
  (links.move a).elim 0 f

theorem pull_norm_sq_le (f : ι × Port d → ℝ) :
    (∑ a, (links.pull f a)^2) ≤ ∑ y, (f y)^2 := by
  have hval (a : ι × Port d) :
      (links.pull f a)^2 = ∑ y, if links.move a = some y then (f y)^2 else 0 := by
    cases h : links.move a <;> simp [pull,h]
  simp_rw [hval]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h : ∃ a, links.move a = some y
  · obtain ⟨a,ha⟩ := h
    have he (b : ι × Port d) : links.move b = some y ↔ b = a :=
      ⟨fun hb => links.injective_on_live hb ha,fun hb => hb.symm ▸ ha⟩
    simp only [he,Finset.sum_ite_eq',Finset.mem_univ,ite_true,le_refl]
  · have he (b : ι × Port d) : links.move b ≠ some y := fun hb => h ⟨b,hb⟩
    simpa only [he,ite_false,Finset.sum_const_zero] using sq_nonneg (f y)

theorem kernel_apply_eq_scatterApply_pull (p : ℝ) (f : ι × Port d → ℝ)
    (a : ι × Port d) :
    (∑ y, links.kernel p a y * f y) = scatterApply p (fun b => links.pull f (a.1,b)) a.2 := by
  simp only [kernel,scatterApply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  cases h : links.move (a.1,b) <;> simp [pull,h,ite_mul]

/-- The fresh operator loses a quantitative amount of energy whenever
the exterior pullback has nonzero centered angular variation. This
holds on the full product of interior sites and ports, including
killing at any unmatched departure. -/
theorem kernel_angular_loss (hd : 2 ≤ d) (p : ℝ) (hp : p ∈ Set.Icc 0 1) (f : ι × Port d → ℝ) :
    let avg (i : ι) := (∑ a : Port d, links.pull f (i,a)) / (Fintype.card (Port d) : ℝ)
    (p/2)*(∑ a, (links.pull f a-avg a.1)^2) ≤
      (∑ a, (f a)^2) - ∑ a, (∑ y, links.kernel p a y * f y)^2 := by
  intro avg
  have hlocal (i : ι) :
      (p/2)*(∑ a : Port d, (links.pull f (i,a)-avg i)^2) ≤
        (∑ a : Port d, (links.pull f (i,a))^2) -
        ∑ a : Port d, (scatterApply p (fun b => links.pull f (i,b)) a)^2 :=
    scatterApply_gap hd p hp (fun b => links.pull f (i,b))
  have hglobal :
      (p/2)*(∑ a, (links.pull f a-avg a.1)^2) ≤
        (∑ a, (links.pull f a)^2) - ∑ a, (∑ y, links.kernel p a y * f y)^2 := by
    simp_rw [links.kernel_apply_eq_scatterApply_pull]
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => hlocal i
  exact hglobal.trans (sub_le_sub_right (links.pull_norm_sq_le f) _)

/-- Bound the centered exterior pullback by the test norm times its
fresh-walk residual norm, in the original finite counting measure. -/
theorem kernel_angular_residual (hd : 2 ≤ d) (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (f : ι × Port d → ℝ) :
    let avg (i : ι) := (∑ a : Port d, links.pull f (i,a)) / (Fintype.card (Port d) : ℝ)
    let residual (a : ι × Port d) := f a - ∑ y, links.kernel p a y * f y
    p*(∑ a, (links.pull f a-avg a.1)^2) ≤
      4 * Real.sqrt (∑ a, (f a)^2) * Real.sqrt (∑ a, (residual a)^2) := by
  intro avg r
  have hgap := links.kernel_angular_loss hd p hp f
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ f r
  have hpoint (a : ι × Port d) : (f a)^2 - (∑ y, links.kernel p a y * f y)^2 =
      2 * (f a * r a) - (r a)^2 := by
    dsimp [r]
    ring
  have hsum :
      (∑ a, (f a)^2) - (∑ a, (∑ y, links.kernel p a y * f y)^2) =
      2 * (∑ a, (f a * r a)) - (∑ a, (r a)^2) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hpoint]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  change (p/2)*(∑ a, (links.pull f a-avg a.1)^2) ≤ _ at hgap
  rw [hsum] at hgap
  nlinarith only [hgap,hcs,Finset.sum_nonneg (s := Finset.univ) fun a _ => sq_nonneg (r a)]

private def reverseVelocity : (ι × Port d) ≃ (ι × Port d) where
  toFun a := (a.1,a.2.opposite)
  invFun a := (a.1,a.2.opposite)
  left_inv a := by simp [Port.opposite_opposite]
  right_inv a := by simp [Port.opposite_opposite]

/-- The killing transport in velocity coordinates. The exterior link
stores the outward half-port at the next arrival, so reverse it when
evaluating a velocity-indexed test. -/
noncomputable def forwardPull (f : ι × Port d → ℝ) : ι × Port d → ℝ :=
  links.pull (f ∘ reverseVelocity)

/-- The full fresh step in velocity coordinates, including killing. -/
noncomputable def forwardApply (p : ℝ) (f : ι × Port d → ℝ) (a : ι × Port d) : ℝ :=
  scatterForward p (fun b => links.forwardPull f (a.1,b)) a.2

/-- The spatial transport defect of a test has squared norm
controlled by its fresh-step residual and the centered angular
variation after transport. -/
theorem forwardPull_residual_sq_le (hd : 2 ≤ d) (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (f : ι × Port d → ℝ) :
    let avg (i : ι) := (∑ a : Port d, links.forwardPull f (i,a)) / (Fintype.card (Port d) : ℝ)
    (∑ a, (f a-links.forwardPull f a)^2) ≤
      2*(∑ a, (f a-links.forwardApply p f a)^2) +
      8*p^2*(∑ a, (links.forwardPull f a-avg a.1)^2) := by
  intro avg
  have hb : (∑ a, (links.forwardApply p f a-links.forwardPull f a)^2) ≤
      4*p^2*(∑ a, (links.forwardPull f a-avg a.1)^2) := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      scatterForward_sub_sq_le hd p hp (fun b => links.forwardPull f (i,b))
  calc
    _ ≤ ∑ a, (2*(f a-links.forwardApply p f a)^2 +
        2*(links.forwardApply p f a-links.forwardPull f a)^2) := by
      refine Finset.sum_le_sum fun a _ => ?_
      nlinarith only [sq_nonneg (f a-2*links.forwardApply p f a+links.forwardPull f a)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      linarith only [show _ ≤ _ from mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)]

/-- The angular residual estimate in velocity coordinates, with
both residual and norm taken for the very same test. -/
theorem forward_angular_residual (hd : 2 ≤ d) (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (f : ι × Port d → ℝ) :
    let avg (i : ι) := (∑ a : Port d, links.forwardPull f (i,a)) / (Fintype.card (Port d) : ℝ)
    p*(∑ a, (links.forwardPull f a-avg a.1)^2) ≤
      4 * Real.sqrt (∑ a, (f a)^2) * Real.sqrt (∑ a, (f a-links.forwardApply p f a)^2) := by
  intro avg
  let fhalf := f ∘ (reverseVelocity : (ι × Port d) ≃ (ι × Port d))
  have h := links.kernel_angular_residual hd p hp fhalf
  change p*(∑ a, (links.forwardPull f a-avg a.1)^2) ≤
    4 * Real.sqrt (∑ a, (fhalf a)^2) *
      Real.sqrt (∑ a, (fhalf a-∑ y, links.kernel p a y * fhalf y)^2) at h
  have hf : (∑ a, (fhalf a)^2) = ∑ a, (f a)^2 :=
    Equiv.sum_comp reverseVelocity (fun a => (f a)^2)
  have hP (a : ι × Port d) : (∑ y, links.kernel p a y * fhalf y) =
      links.forwardApply p f (reverseVelocity a) := by
    rw [links.kernel_apply_eq_scatterApply_pull]
    simp [forwardApply,scatterForward,reverseVelocity,forwardPull,fhalf,Port.opposite_opposite]
  simp_rw [hf,hP] at h
  have hr : (∑ a, (fhalf a-links.forwardApply p f (reverseVelocity a))^2) =
      ∑ a, (f a-links.forwardApply p f a)^2 :=
    Equiv.sum_comp reverseVelocity (fun a => (f a-links.forwardApply p f a)^2)
  rwa [hr] at h

/-- Coercivity before the geometric row-to-arm comparison. The
angular deviation of the original test and its transport defect are
controlled by the residual of the actual fresh walk. -/
theorem forward_energy_le_residual (hd : 2 ≤ d) (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (f : ι × Port d → ℝ) :
    let avg (i : ι) := (∑ a : Port d, f (i,a)) / (Fintype.card (Port d) : ℝ)
    let r (a : ι × Port d) := f a-links.forwardApply p f a
    p^2*(∑ a, (f a-avg a.1)^2) + (∑ a, (f a-links.forwardPull f a)^2) ≤
      6*(∑ a, (r a)^2) + 104*p*Real.sqrt (∑ a, (f a)^2)*Real.sqrt (∑ a, (r a)^2) := by
  intro avg r
  let vavg (i : ι) := (∑ a : Port d, links.forwardPull f (i,a)) / (Fintype.card (Port d) : ℝ)
  let A := ∑ a, (f a-avg a.1)^2
  let B := ∑ a, (f a-links.forwardPull f a)^2
  let V := ∑ a, (links.forwardPull f a-vavg a.1)^2
  let R := ∑ a, (r a)^2
  let F := ∑ a, (f a)^2
  have hBV : B ≤ 2*R + 8*p^2*V := links.forwardPull_residual_sq_le hd p hp f
  have hVR : p*V ≤ 4*Real.sqrt F*Real.sqrt R := links.forward_angular_residual hd p hp f
  have ha : A ≤ ∑ a, (f a-vavg a.1)^2 := by
    unfold A
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun i _ => line_mean_minimizes_sq (fun a => f (i,a)) (vavg i)
  have ha' : A ≤ 2*B+2*V := by
    refine ha.trans ?_
    unfold B V
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    nlinarith only [sq_nonneg (f a-2*links.forwardPull f a+vavg a.1)]
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp2 : p^2 ≤ 1 := by nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hp.2),hp.2]
  change p^2*A+B ≤ 6*R+104*p*Real.sqrt F*Real.sqrt R
  calc
    _ ≤ p^2*(2*B+2*V)+B := add_le_add (mul_le_mul_of_nonneg_left ha' (sq_nonneg p)) le_rfl
    _ ≤ 3*B+2*p^2*V := by nlinarith only [mul_le_mul_of_nonneg_right hp2 hB0]
    _ ≤ 6*R+26*p^2*V := by linarith only [hBV]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hVR hp.1]

end ExteriorLinks

end LorentzMirror.Retention
