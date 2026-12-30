import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

open Filter Set
open scoped BigOperators Topology

namespace LorentzMirror.Moments

private theorem hasDerivAt_signed_absPower (x p : ℝ) (hp : 0 < p) :
    HasDerivAt (fun v : ℝ => |v| ^ p * v) ((p + 1) * |x| ^ p) x := by
  rcases lt_trichotomy x 0 with hn | hz | hpos
  · have habs : |x| = -x := abs_of_neg hn
    have hd := (((hasDerivAt_abs_neg hn).rpow_const (p := p) (Or.inl (abs_ne_zero.mpr hn.ne))).mul
      (hasDerivAt_id x))
    convert hd using 1
    · rfl
    · simp only [id]
      rw [Real.rpow_sub (abs_pos.mpr hn.ne), Real.rpow_one, habs]
      field_simp [hn.ne]
  · subst x
    simp only [abs_zero, Real.zero_rpow hp.ne', mul_zero]
    rw [hasDerivAt_iff_tendsto_slope]
    have hc : Tendsto (fun y : ℝ => |y| ^ p) (𝓝[≠] 0) (𝓝 0) := by
      have h : Continuous (fun y : ℝ => |y| ^ p) :=
        (Real.continuous_rpow_const hp.le).comp continuous_abs
      simpa [Real.zero_rpow hp.ne'] using h.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    apply hc.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy₀ : y ≠ 0 := hy
    simp [slope_fun_def_field, hy₀]
  · have habs : |x| = x := abs_of_pos hpos
    have hd := (((hasDerivAt_abs_pos hpos).rpow_const (p := p) (Or.inl (abs_ne_zero.mpr hpos.ne'))).mul
      (hasDerivAt_id x))
    convert hd using 1
    · rfl
    · simp only [id]
      rw [Real.rpow_sub (abs_pos.mpr hpos.ne'), Real.rpow_one, habs]
      field_simp [hpos.ne']

/-- The remainder after subtracting the linear term from a power increment
is controlled by the square of the increment and the maximum of the two
endpoint sizes. This is the deterministic estimate used before conditional
centering in the finite martingale argument. -/
theorem absPower_taylor_bound {r : ℝ} (hr : 2 < r) (x y : ℝ) :
    abs (|y| ^ r - |x| ^ r - r * |x| ^ (r - 2) * x * (y - x)) ≤
      r * (r - 1) * (max |x| |y|) ^ (r - 2) * (y - x) ^ 2 := by
  let p := r - 2
  let v (t : ℝ) := x + t * (y - x)
  let g (w : ℝ) := r * (|w| ^ p * w)
  let C := r * (r - 1) * (max |x| |y|) ^ p
  have hp : 0 < p := sub_pos.mpr hr
  have hr₁ : 1 < r := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hv (t : ℝ) : HasDerivAt v (y - x) t := by
    simpa [v] using ((hasDerivAt_id t).mul_const (y - x)).const_add x
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |v t| ≤ max |x| |y| := by
    have h₁ := sub_nonneg.mpr ht.2
    have h₂ := ht.1
    calc
      _ = |(1 - t) * x + t * y| := by congr 1; dsimp [v]; ring
      _ ≤ (1 - t) * |x| + t * |y| := by
        simpa [abs_mul, abs_of_nonneg h₁, abs_of_nonneg h₂] using
          abs_add_le ((1 - t) * x) (t * y)
      _ ≤ max |x| |y| := by
        calc
          _ ≤ (1 - t) * (max |x| |y|) + t * (max |x| |y|) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h₁)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) h₂)
          _ = _ := by ring
  have hg (t : ℝ) : HasDerivAt g (r * (r - 1) * |t| ^ p) t := by
    convert (hasDerivAt_signed_absPower t p hp).const_mul r using 1
    dsimp [p]
    ring
  have hstep (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      |g (v t) - g x| ≤ C * |y - x| := by
    have hh (a : ℝ) : HasDerivAt (fun z => g (v (t * z)))
        (r * (r - 1) * |v (t * a)| ^ p * (y - x) * t) a := by
      simpa only [Function.comp_def, mul_one] using
        (((hg _).comp _ (hv (t * a))).comp a ((hasDerivAt_id a).const_mul t))
    have hh' (a : ℝ) (ha : a ∈ Ico 0 1) :
        ‖r * (r - 1) * |v (t * a)| ^ p * (y - x) * t‖ ≤ C * |y - x| := by
      have ha' : t * a ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg ht.1 ha.1, (mul_le_of_le_one_right ht.1 ha.2.le).trans ht.2.le⟩
      have hpower := Real.rpow_le_rpow (abs_nonneg (v (t * a))) (hb _ ha') hp.le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ht.1,
        abs_of_nonneg (by positivity : 0 ≤ r * (r - 1) * |v (t * a)| ^ p)]
      calc
        _ ≤ (r * (r - 1) * |v (t * a)| ^ p * |y - x|) * 1 :=
          mul_le_mul_of_nonneg_left ht.2.le (by positivity)
        _ ≤ C * |y - x| := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpower (by positivity)) (abs_nonneg _)
    simpa [Real.norm_eq_abs, v] using
      norm_image_sub_le_of_norm_deriv_le_segment_01' (fun a _ => (hh a).hasDerivWithinAt) hh'
  have hh (t : ℝ) : HasDerivAt (fun a => |v a| ^ r - g x * a * (y - x))
      ((g (v t) - g x) * (y - x)) t := by
    convert ((hasDerivAt_abs_rpow (v t) hr₁).comp t (hv t)).sub
      (((hasDerivAt_id t).const_mul (g x)).mul_const (y - x)) using 1
    · rfl
    · dsimp [g, p]
      ring
  have hh' (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖(g (v t) - g x) * (y - x)‖ ≤ C * (y - x) ^ 2 := by
    rw [Real.norm_eq_abs, abs_mul, ← sq_abs, pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hstep t ht) (abs_nonneg _)
  have out := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hh t).hasDerivWithinAt) hh'
  have h1 : v 1 = y := by dsimp [v]; ring
  have h0 : v 0 = x := by simp [v]
  rw [Real.norm_eq_abs, h1, h0] at out
  convert out using 1
  congr 1
  dsimp [g, p]
  ring

/-- Taylor remainders for a finite stopped prefix, with cancellation of the
predictable linear terms written as weighted finite expectations. -/
theorem finite_centeredPower_le_quadratic {Ω : Type*} [Fintype Ω]
    {r : ℝ} (hr : 2 < r) (n : ℕ) (m M : Ω → ℝ) (S : ℕ → Ω → ℝ)
    (hm : ∀ ω, 0 ≤ m ω) (hS₀ : ∀ ω, S 0 ω = 0)
    (hM : ∀ ω j, j ≤ n → |S j ω| ≤ M ω)
    (hcenter : ∀ j < n, (∑ ω, m ω *
      (r * |S j ω| ^ (r - 2) * S j ω * (S (j + 1) ω - S j ω))) = 0) :
    (∑ ω, m ω * |S n ω| ^ r) ≤
      r * (r - 1) * ∑ ω, m ω * M ω ^ (r - 2) *
        ∑ j ∈ Finset.range n, (S (j + 1) ω - S j ω) ^ 2 := by
  classical
  let linear (j : ℕ) (ω : Ω) := r * |S j ω| ^ (r - 2) * S j ω * (S (j + 1) ω - S j ω)
  let q (j : ℕ) (ω : Ω) := (S (j + 1) ω - S j ω) ^ 2
  let C := r * (r - 1)
  have hC : 0 ≤ C := mul_nonneg (by linarith) (by linarith)
  have hstep (ω : Ω) (j : ℕ) (hj : j ∈ Finset.range n) :
      |S (j + 1) ω| ^ r - |S j ω| ^ r ≤
        linear j ω + C * M ω ^ (r - 2) * q j ω := by
    have hlt := Finset.mem_range.mp hj
    have hmax := max_le (hM ω j hlt.le) (hM ω (j + 1) (Nat.succ_le_of_lt hlt))
    have hp := Real.rpow_le_rpow (le_trans (abs_nonneg _) (le_max_left _ _)) hmax (by linarith : 0 ≤ r - 2)
    have ht := (le_abs_self _).trans (absPower_taylor_bound hr (S j ω) (S (j + 1) ω))
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC)
      (sq_nonneg (S (j + 1) ω - S j ω))
    dsimp [linear, q, C] at *
    exact sub_le_iff_le_add'.mp (ht.trans hh)
  have hprefix (ω : Ω) : |S n ω| ^ r ≤
      (∑ j ∈ Finset.range n, linear j ω) +
        C * M ω ^ (r - 2) * ∑ j ∈ Finset.range n, q j ω := by
    have hs := Finset.sum_le_sum (fun j hj => hstep ω j hj)
    rw [Finset.sum_range_sub (fun j => |S j ω| ^ r), hS₀ ω, abs_zero,
      Real.zero_rpow (by linarith : r ≠ 0), sub_zero, Finset.sum_add_distrib,
      ← Finset.mul_sum] at hs
    exact hs
  have hcancel : (∑ ω, m ω * ∑ j ∈ Finset.range n, linear j ω) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun j hj => hcenter j (Finset.mem_range.mp hj))
  calc
    _ ≤ ∑ ω, m ω * ((∑ j ∈ Finset.range n, linear j ω) +
          C * M ω ^ (r - 2) * ∑ j ∈ Finset.range n, q j ω) :=
      Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hprefix ω) (hm ω))
    _ = _ := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, hcancel, zero_add, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      dsimp [C, q]
      ring

private theorem weighted_squareHolder {Ω : Type*} [Fintype Ω] (m M Q : Ω → ℝ)
    (hm : ∀ ω, 0 ≤ m ω) (hM : ∀ ω, 0 ≤ M ω) (hQ : ∀ ω, 0 ≤ Q ω) :
    (∑ ω, m ω * M ω ^ (1 / 20 : ℝ) * Q ω) ≤
      (∑ ω, m ω * M ω ^ (41 / 20 : ℝ)) ^ (1 / 41 : ℝ) *
        (∑ ω, m ω * Q ω ^ (41 / 40 : ℝ)) ^ (40 / 41 : ℝ) := by
  let f (ω : Ω) := (m ω * M ω ^ (41 / 20 : ℝ)) ^ (1 / 41 : ℝ)
  let g (ω : Ω) := (m ω * Q ω ^ (41 / 40 : ℝ)) ^ (40 / 41 : ℝ)
  have hf (ω : Ω) : 0 ≤ m ω * M ω ^ (41 / 20 : ℝ) := mul_nonneg (hm ω) (Real.rpow_nonneg (hM ω) _)
  have hg (ω : Ω) : 0 ≤ m ω * Q ω ^ (41 / 40 : ℝ) := mul_nonneg (hm ω) (Real.rpow_nonneg (hQ ω) _)
  have hf' (ω : Ω) : f ω ^ (41 : ℝ) = m ω * M ω ^ (41 / 20 : ℝ) := by
    dsimp [f]
    rw [← Real.rpow_mul (hf ω)]
    norm_num
  have hg' (ω : Ω) : g ω ^ (41 / 40 : ℝ) = m ω * Q ω ^ (41 / 40 : ℝ) := by
    dsimp [g]
    rw [← Real.rpow_mul (hg ω)]
    norm_num
  have hfg (ω : Ω) : f ω * g ω = m ω * M ω ^ (1 / 20 : ℝ) * Q ω := by
    dsimp [f, g]
    rw [Real.mul_rpow (hm _) (Real.rpow_nonneg (hM _) _), Real.mul_rpow (hm _) (Real.rpow_nonneg (hQ _) _),
      ← Real.rpow_mul (hM _), ← Real.rpow_mul (hQ _),
      show (41 / 20 : ℝ) * (1 / 41) = 1 / 20 by norm_num,
      show (41 / 40 : ℝ) * (40 / 41) = 1 by norm_num, Real.rpow_one]
    calc
      _ = (m ω ^ (1 / 41 : ℝ) * m ω ^ (40 / 41 : ℝ)) * (M ω ^ (1 / 20 : ℝ) * Q ω) := by ring
      _ = _ := by
        rw [← Real.rpow_add_of_nonneg (hm _) (by norm_num : (0 : ℝ) ≤ 1 / 41)
          (by norm_num : (0 : ℝ) ≤ 40 / 41),
          show (1 / 41 + 40 / 41 : ℝ) = 1 by norm_num, Real.rpow_one, mul_assoc]
  have hc : Real.HolderConjugate 41 (41 / 40) := by norm_num [Real.HolderConjugate, Real.holderTriple_iff]
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ (f := f) (g := g) hc
    (fun ω _ => Real.rpow_nonneg (hf ω) _) (fun ω _ => Real.rpow_nonneg (hg ω) _)
  simpa only [hfg, hf', hg', show (1 / (41 / 40) : ℝ) = 40 / 41 by norm_num] using h

/-- The finite (41/20)-moment estimate follows from the maximal-moment
bound at the same exponent. Here `hDoob` isolates that maximal estimate
from the stopped-walk filtration and conditional centering. -/
theorem finite_squareFunction_41_20_of_maximal {Ω : Type*} [Fintype Ω]
    (n : ℕ) (m M : Ω → ℝ) (S : ℕ → Ω → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hm : ∀ ω, 0 ≤ m ω) (hS₀ : ∀ ω, S 0 ω = 0)
    (hM : ∀ ω j, j ≤ n → |S j ω| ≤ M ω)
    (hcenter : ∀ j < n, (∑ ω, m ω *
      ((41 / 20 : ℝ) * |S j ω| ^ (1 / 20 : ℝ) * S j ω * (S (j + 1) ω - S j ω))) = 0)
    (hDoob : (∑ ω, m ω * M ω ^ (41 / 20 : ℝ)) ≤
      D * ∑ ω, m ω * |S n ω| ^ (41 / 20 : ℝ)) :
    (∑ ω, m ω * |S n ω| ^ (41 / 20 : ℝ)) ≤
      (((41 / 20 : ℝ) * (21 / 20)) * D ^ (1 / 41 : ℝ)) ^ (41 / 40 : ℝ) *
        ∑ ω, m ω * (∑ j ∈ Finset.range n, (S (j + 1) ω - S j ω) ^ 2) ^ (41 / 40 : ℝ) := by
  let A := ∑ ω, m ω * |S n ω| ^ (41 / 20 : ℝ)
  let Q (ω : Ω) := ∑ j ∈ Finset.range n, (S (j + 1) ω - S j ω) ^ 2
  let B := ∑ ω, m ω * Q ω ^ (41 / 40 : ℝ)
  let C := (41 / 20 : ℝ) * (21 / 20)
  have hA : 0 ≤ A :=
    Finset.sum_nonneg (fun ω _ => mul_nonneg (hm ω) (Real.rpow_nonneg (abs_nonneg _) _))
  have hQ (ω : Ω) : 0 ≤ Q ω := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB : 0 ≤ B :=
    Finset.sum_nonneg (fun ω _ => mul_nonneg (hm ω) (Real.rpow_nonneg (hQ ω) _))
  have hM₀ (ω : Ω) : 0 ≤ M ω := (abs_nonneg _).trans (hM ω 0 (Nat.zero_le _))
  have ht : A ≤ C * ∑ ω, m ω * M ω ^ (1 / 20 : ℝ) * Q ω := by
    simpa only [A, C, Q, show (41 / 20 - 2 : ℝ) = 1 / 20 by norm_num,
      show (41 / 20 - 1 : ℝ) = 21 / 20 by norm_num] using
      finite_centeredPower_le_quadratic (r := 41 / 20) (by norm_num) n m M S hm hS₀ hM
        (by simpa only [show (41 / 20 - 2 : ℝ) = 1 / 20 by norm_num] using hcenter)
  change A ≤ (C * D ^ (1 / 41 : ℝ)) ^ (41 / 40 : ℝ) * B
  by_cases h : A = 0
  · rw [h]
    positivity
  have hpos : 0 < A := lt_of_le_of_ne hA (Ne.symm h)
  have h₁ : A ≤ C * ((D * A) ^ (1 / 41 : ℝ) * B ^ (40 / 41 : ℝ)) := by
    have hh := weighted_squareHolder m M Q hm hM₀ hQ
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg (fun ω _ => mul_nonneg (hm ω) (Real.rpow_nonneg (hM₀ ω) _)))
      hDoob (by norm_num : (0 : ℝ) ≤ 1 / 41)
    exact ht.trans ((mul_le_mul_of_nonneg_left hh (by norm_num : 0 ≤ C)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity))
        (by norm_num : 0 ≤ C)))
  rw [Real.mul_rpow hD hA] at h₁
  have h₂ : A ^ (40 / 41 : ℝ) ≤ (C * D ^ (1 / 41 : ℝ)) * B ^ (40 / 41 : ℝ) := by
    rw [show (40 / 41 : ℝ) = 1 - 1 / 41 by norm_num, Real.rpow_sub hpos, Real.rpow_one]
    apply (div_le_iff₀ (by positivity)).2
    convert h₁ using 1
    ring_nf
  have h₃ := Real.rpow_le_rpow (by positivity : 0 ≤ A ^ (40 / 41 : ℝ)) h₂
    (by norm_num : (0 : ℝ) ≤ 41 / 40)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hA, ← Real.rpow_mul hB] at h₃
  norm_num at h₃
  rw [show C = (861 / 400 : ℝ) by norm_num [C]]
  exact h₃

end LorentzMirror.Moments
