import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

namespace LorentzMirror.Retention

open Matrix
open scoped Classical BigOperators Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Counting-measure Euclidean norm on finite state tests. -/
noncomputable def countNorm (f : X → ℝ) : ℝ := Real.sqrt (∑ x, (f x)^2)

private theorem countNorm_sq (f : X → ℝ) : countNorm f ^ 2 = ∑ x, (f x)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem countNorm_nonneg (f : X → ℝ) : 0 ≤ countNorm f := Real.sqrt_nonneg _

private theorem pow_entry_nonneg (P : Matrix X X ℝ) (hP : ∀ x y, 0 ≤ P x y) (k : ℕ) :
    ∀ x y, 0 ≤ (P^k) x y := by
  induction k with
  | zero =>
    intro x y
    rw [pow_zero,Matrix.one_apply]
    split <;> norm_num
  | succ k ih =>
    intro x y
    rw [pow_succ,Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (ih _ _) (hP _ _)

private theorem mulVec_entry_nonneg (P : Matrix X X ℝ) (hP : ∀ x y, 0 ≤ P x y)
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (x : X) : 0 ≤ (P *ᵥ f) x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hP x y) (hf y)

private theorem transpose_power (P : Matrix X X ℝ) (k : ℕ) : (Pᵀ)^k = (P^k)ᵀ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',ih,pow_succ,Matrix.transpose_mul]

private noncomputable def squareTest (u : ℕ → X → ℝ) (m : ℕ) (x : X) : ℝ :=
  Real.sqrt (∑ k ∈ Finset.range (m+1), (u k x)^2)

private theorem squareTest_norm_le (u : ℕ → X → ℝ) (m : ℕ) (F : ℝ) (hF : 0 ≤ F)
    (hu : ∀ k ≤ m, countNorm (u k) ≤ F) :
    countNorm (squareTest u m) ≤ Real.sqrt (m+1 : ℕ) * F := by
  have h (x : X) : squareTest u m x ^ 2 = ∑ k ∈ Finset.range (m+1), (u k x)^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold countNorm
  simp_rw [h]
  rw [Finset.sum_comm]
  have hs : (∑ k ∈ Finset.range (m+1), ∑ x, (u k x)^2) ≤ ((m+1 : ℕ) : ℝ)*F^2 := by
    calc
      _ ≤ ∑ k ∈ Finset.range (m+1), F^2 := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [← countNorm_sq]
        exact pow_le_pow_left₀ (countNorm_nonneg _) (hu k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) 2
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]
  exact (Real.sqrt_le_sqrt hs).trans_eq (by rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hF])

private def timeSlice (m k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (m+1)).product (Finset.range (m+1))).filter fun q => k+q.1+q.2=2*m

private theorem timeSlice_mem {m k : ℕ} {q : ℕ × ℕ} :
    q ∈ timeSlice m k ↔ q.1 ≤ m ∧ q.2 ≤ m ∧ k+q.1+q.2=2*m := by
  simp [timeSlice,Finset.mem_product,Nat.lt_succ_iff, and_assoc]

private theorem timeSlice_pair_bound (m k : ℕ) (f g : ℕ → ℝ) (F G : ℝ)
    (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : F^2 = ∑ i ∈ Finset.range (m+1), (f i)^2)
    (hg : G^2 = ∑ j ∈ Finset.range (m+1), (g j)^2) :
    (∑ q ∈ timeSlice m k, f q.1*g q.2) ≤ F*G := by
  let S := timeSlice m k
  have h₁ : Set.InjOn Prod.fst (↑S : Set (ℕ × ℕ)) := by
    intro a ha b hb he
    have hsa := timeSlice_mem.mp ha
    have hsb := timeSlice_mem.mp hb
    exact Prod.ext he (by omega)
  have h₂ : Set.InjOn Prod.snd (↑S : Set (ℕ × ℕ)) := by
    intro a ha b hb he
    have hsa := timeSlice_mem.mp ha
    have hsb := timeSlice_mem.mp hb
    exact Prod.ext (by omega) he
  have ha : (∑ q ∈ S, (f q.1)^2) ≤ F^2 := by
    rw [← Finset.sum_image (f := fun z => (f z)^2) h₁,hf]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro i hi
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (timeSlice_mem.mp hq).1)
  have hb : (∑ q ∈ S, (g q.2)^2) ≤ G^2 := by
    rw [← Finset.sum_image (f := fun z => (g z)^2) h₂,hg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro i hi
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (timeSlice_mem.mp hq).2.1)
  calc
    _ ≤ Real.sqrt (∑ q ∈ S, (f q.1)^2)*Real.sqrt (∑ q ∈ S, (g q.2)^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt S (f ∘ Prod.fst) (g ∘ Prod.snd)
    _ ≤ _ := by
      rw [← Real.sqrt_sq hF,← Real.sqrt_sq hG]
      exact mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Positive kernels with a uniform finite potential bound contract at
a time of order the potential bound. The rectangular time summation
uses both the forward powers and the adjoint powers, avoiding a
quadratic loss in the time scale. -/
theorem positiveKernel_bilinear_decay (P : Matrix X X ℝ) (hP : ∀ x y, 0 ≤ P x y)
    (hcontract : ∀ f, countNorm (P *ᵥ f) ≤ countNorm f)
    (hdual : ∀ f, countNorm (Pᵀ *ᵥ f) ≤ countNorm f)
    (R : ℝ) (hR : 0 ≤ R)
    (hpot : ∀ (m : ℕ) (f : X → ℝ),
      countNorm (fun x => ∑ k ∈ Finset.range (m+1), ((P^k) *ᵥ f) x) ≤ R*countNorm f)
    (f g : X → ℝ) (m : ℕ) :
    ((m+1 : ℕ) : ℝ)*(∑ x, ((P^(2*m)) *ᵥ f) x * g x) ≤
      R*countNorm f*countNorm g := by
  let U k := (P^k) *ᵥ f
  let V k := ((Pᵀ)^k) *ᵥ g
  let F := squareTest U m
  let G := squareTest V m
  let H := ∑ x, U (2*m) x*g x
  have hu (i : ℕ) : countNorm (U i) ≤ countNorm f := by
    induction i with
    | zero => simp [U]
    | succ i ih =>
      unfold U
      rw [pow_succ',← Matrix.mulVec_mulVec]
      exact (hcontract _).trans ih
  have hv (i : ℕ) : countNorm (V i) ≤ countNorm g := by
    induction i with
    | zero => simp [V]
    | succ i ih =>
      unfold V
      rw [pow_succ',← Matrix.mulVec_mulVec]
      exact (hdual _).trans ih
  have hF := squareTest_norm_le U m (countNorm f) (countNorm_nonneg f) (fun i _ => hu i)
  have hG := squareTest_norm_le V m (countNorm g) (countNorm_nonneg g) (fun i _ => hv i)
  let mass (k i j : ℕ) : ℝ := ∑ x, ((P^k) *ᵥ U i) x * V j x
  have hmass (k i j : ℕ) (h : k+i+j=2*m) : mass k i j = H := by
    unfold mass U V H
    have he : (∑ x, ((P^k) *ᵥ ((P^i) *ᵥ f)) x * (((Pᵀ)^j) *ᵥ g) x) =
        ∑ x, ((P^j) *ᵥ ((P^k) *ᵥ ((P^i) *ᵥ f))) x * g x := by
      rw [transpose_power]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [he,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← pow_add,← pow_add]
    have hj : j+k+i=2*m := by omega
    rw [hj]
  have hs (k : ℕ) :
      (∑ q ∈ timeSlice m k, mass k q.1 q.2) ≤ ∑ x, ((P^k) *ᵥ F) x*G x := by
    unfold mass
    simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    calc
      _ = (P^k) x y * ∑ q ∈ timeSlice m k, U q.1 y * V q.2 x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (pow_entry_nonneg P hP k x y)
        exact timeSlice_pair_bound m k (fun i => U i y) (fun i => V i x) (F y) (G x)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hgroup :
      (∑ k ∈ Finset.range (2*m+1), ∑ q ∈ timeSlice m k, mass k q.1 q.2) =
        ((m+1 : ℕ) : ℝ)^2*H := by
    simp only [timeSlice,Finset.sum_filter]
    rw [Finset.sum_comm]
    have hev (q : ℕ × ℕ) (hq : q ∈ (Finset.range (m+1)).product (Finset.range (m+1))) :
        (∑ k ∈ Finset.range (2*m+1), if k+q.1+q.2=2*m then mass k q.1 q.2 else 0) = H := by
      obtain ⟨hq₁,hq₂⟩ := Finset.mem_product.mp hq
      have h₁ := Finset.mem_range.mp hq₁
      have h₂ := Finset.mem_range.mp hq₂
      have hidx (k : ℕ) : k+q.1+q.2=2*m ↔ k=2*m-(q.1+q.2) := by omega
      simp only [hidx,Finset.sum_ite_eq',Finset.mem_range,show 2*m-(q.1+q.2)<2*m+1 by omega,ite_true]
      exact hmass _ _ _ (by omega)
    rw [Finset.sum_congr rfl hev]
    rw [Finset.sum_const,nsmul_eq_mul]
    rw [show ((Finset.range (m+1)).product (Finset.range (m+1))).card =
      (Finset.range (m+1)).card * (Finset.range (m+1)).card from Finset.card_product _ _]
    simp only [Finset.card_range,Nat.cast_mul]
    ring
  let W (x : X) := ∑ k ∈ Finset.range (2*m+1), ((P^k) *ᵥ F) x
  have hpair : (∑ x, W x*G x) ≤ R*countNorm F*countNorm G :=
    (Real.sum_mul_le_sqrt_mul_sqrt _ W G).trans
      (mul_le_mul_of_nonneg_right (hpot (2*m) F) (countNorm_nonneg G))
  have hmain : ((m+1 : ℕ) : ℝ)^2*H ≤ R*countNorm F*countNorm G := by
    rw [← hgroup]
    refine (Finset.sum_le_sum fun k _ => hs k).trans ?_
    change _ ≤ _
    simpa [W,Finset.sum_mul,Finset.sum_comm (s := Finset.univ)] using hpair
  have hmul : R*countNorm F*countNorm G ≤
      ((m+1 : ℕ) : ℝ)*(R*countNorm f*countNorm g) := by
    calc
      _ ≤ (R*(Real.sqrt (m+1 : ℕ)*countNorm f))*(Real.sqrt (m+1 : ℕ)*countNorm g) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hF hR) hG (countNorm_nonneg G)
          (mul_nonneg hR (mul_nonneg (Real.sqrt_nonneg _) (countNorm_nonneg f)))
      _ = (Real.sqrt (m+1 : ℕ))^2*(R*countNorm f*countNorm g) := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]
  change ((m+1 : ℕ) : ℝ)*H ≤ _
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < ((m+1 : ℕ) : ℝ) by positivity)
  simpa only [pow_two,mul_assoc] using hmain.trans hmul

/-- Norm decay at a single even time, for every finite counting
test. No pointwise upper bound on the test is needed. -/
theorem positiveKernel_norm_decay (P : Matrix X X ℝ) (hP : ∀ x y, 0 ≤ P x y)
    (hcontract : ∀ f, countNorm (P *ᵥ f) ≤ countNorm f)
    (hdual : ∀ f, countNorm (Pᵀ *ᵥ f) ≤ countNorm f)
    (R : ℝ) (hR : 0 ≤ R)
    (hpot : ∀ (m : ℕ) (f : X → ℝ),
      countNorm (fun x => ∑ k ∈ Finset.range (m+1), ((P^k) *ᵥ f) x) ≤ R*countNorm f)
    (f : X → ℝ) (m : ℕ) :
    countNorm ((P^(2*m)) *ᵥ f) ≤ (R/((m+1 : ℕ) : ℝ))*countNorm f := by
  let u := (P^(2*m)) *ᵥ f
  have hu := positiveKernel_bilinear_decay P hP hcontract hdual R hR hpot f u m
  change ((m+1 : ℕ) : ℝ)*(∑ x, u x*u x) ≤ R*countNorm f*countNorm u at hu
  simp only [← pow_two] at hu
  rw [← countNorm_sq] at hu
  change countNorm u ≤ _
  by_cases hz : countNorm u = 0
  · rw [hz]
    exact mul_nonneg (div_nonneg hR (by positivity)) (countNorm_nonneg _)
  · have hp := lt_of_le_of_ne (countNorm_nonneg u) (Ne.symm hz)
    have hm : (0 : ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hm).mpr
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [hu]

/-- Integer block form of exponential survival decay. For a block
of length `2*m` with `m+1 ≥ 2*R`, each block halves the norm. -/
theorem positiveKernel_block_decay (P : Matrix X X ℝ) (hP : ∀ x y, 0 ≤ P x y)
    (hcontract : ∀ f, countNorm (P *ᵥ f) ≤ countNorm f)
    (hdual : ∀ f, countNorm (Pᵀ *ᵥ f) ≤ countNorm f)
    (R : ℝ) (hR : 0 ≤ R)
    (hpot : ∀ (m : ℕ) (f : X → ℝ),
      countNorm (fun x => ∑ k ∈ Finset.range (m+1), ((P^k) *ᵥ f) x) ≤ R*countNorm f)
    (m : ℕ) (hm : 2*R ≤ ((m+1 : ℕ) : ℝ)) (f : X → ℝ) (blocks : ℕ) :
    countNorm ((P^((2*m)*blocks)) *ᵥ f) ≤ (1/2 : ℝ)^blocks * countNorm f := by
  have hhalf : R/((m+1 : ℕ) : ℝ) ≤ (1/2 : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  induction blocks with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm ((2*m)*k),pow_add,← Matrix.mulVec_mulVec]
    have hi := positiveKernel_norm_decay P hP hcontract hdual R hR hpot ((P^((2*m)*k)) *ᵥ f) m
    calc
      _ ≤ (1/2 : ℝ)*countNorm ((P^((2*m)*k)) *ᵥ f) :=
        hi.trans (mul_le_mul_of_nonneg_right hhalf (countNorm_nonneg _))
      _ ≤ _ := by
        rw [pow_succ',mul_assoc]
        simpa only [Nat.mul_assoc,mul_assoc] using
          (mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ 1/2 by norm_num))

end LorentzMirror.Retention
