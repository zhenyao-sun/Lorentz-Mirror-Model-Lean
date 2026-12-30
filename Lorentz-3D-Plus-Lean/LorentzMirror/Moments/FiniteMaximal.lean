import LorentzMirror.Moments.MartingaleTaylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set
open scoped BigOperators

namespace LorentzMirror.Moments

noncomputable section

variable {Ω : Type*} [Fintype Ω]

def weightedTail (m M : Ω → ℝ) (t : ℝ) : ℝ :=
  ∑ ω, (Iic (M ω)).indicator (fun _ => m ω) t

private theorem weightedTail_mul_power (m M : Ω → ℝ) (u t : ℝ) :
    t ^ u * weightedTail m M t =
      ∑ ω, m ω * (Iic (M ω)).indicator (fun t => t ^ u) t := by
  classical
  simp only [weightedTail, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : t ≤ M ω <;> simp [indicator, h, mul_comm]

private theorem intervalIntegrable_weightedIndicator (m M B u : ℝ) (hu : -1 < u) :
    IntervalIntegrable (fun t => m * (Iic M).indicator (fun t => t ^ u) t) volume 0 B := by
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := B) hu
  exact (intervalIntegrable_iff.2 (hi.def'.indicator measurableSet_Iic)).const_mul _

private theorem intervalIntegrable_tailPower (m M : Ω → ℝ) {B u : ℝ} (hu : -1 < u) :
    IntervalIntegrable (fun t => t ^ u * weightedTail m M t) volume 0 B := by
  simp_rw [weightedTail_mul_power]
  have he :
      (fun t : ℝ => ∑ ω, m ω * (Iic (M ω)).indicator (fun a => a ^ u) t) =
        ∑ ω, (fun t : ℝ => m ω * (Iic (M ω)).indicator (fun a => a ^ u) t) := by
    funext t
    simp only [Finset.sum_apply]
  rw [he]
  exact IntervalIntegrable.sum Finset.univ (fun ω _ =>
    intervalIntegrable_weightedIndicator (m ω) (M ω) B u hu)

private theorem integral_tailPower (m M : Ω → ℝ) {B u : ℝ} (hu : -1 < u)
    (hM : ∀ ω, M ω ∈ Icc 0 B) :
    (∫ t in (0 : ℝ)..B, t ^ u * weightedTail m M t) =
      ∑ ω, m ω * (M ω ^ (u + 1) / (u + 1)) := by
  classical
  simp_rw [weightedTail_mul_power]
  rw [intervalIntegral.integral_finsetSum
    (fun ω _ => intervalIntegrable_weightedIndicator (m ω) (M ω) B u hu)]
  apply Finset.sum_congr rfl
  intro ω _
  rw [intervalIntegral.integral_const_mul]
  change m ω * (∫ x in (0 : ℝ)..B, {x | x ≤ M ω}.indicator (fun t => t ^ u) x) = _
  rw [intervalIntegral.integral_indicator (hM ω), integral_rpow (.inl hu),
    Real.zero_rpow (by linarith : u + 1 ≠ 0), sub_zero]

/-- Integrating the first-crossing tail inequality over a finite sample
produces the layer-cake form of the maximal inequality. -/
theorem finite_maximal_of_crossing_tail {r : ℝ} (hr : 2 < r) (m M Z : Ω → ℝ)
    (hM : ∀ ω, 0 ≤ M ω)
    (hcross : ∀ t ≥ (0 : ℝ), t * weightedTail m M t ≤ weightedTail (fun ω => m ω * Z ω) M t) :
    (∑ ω, m ω * M ω ^ r) ≤ (r / (r - 1)) * ∑ ω, m ω * Z ω * M ω ^ (r - 1) := by
  classical
  let B := ∑ ω, M ω
  have hB : 0 ≤ B := Finset.sum_nonneg fun ω _ => hM ω
  have hb (ω : Ω) : M ω ∈ Icc 0 B :=
    ⟨hM ω, Finset.single_le_sum (fun ω _ => hM ω) (Finset.mem_univ _)⟩
  have huu : (r - 2) + 1 = r - 1 := by ring
  have huv : (r - 1) + 1 = r := by ring
  have hleft := integral_tailPower m M (B := B) (u := r - 1) (by linarith) hb
  have hright := integral_tailPower (fun ω => m ω * Z ω) M (B := B) (u := r - 2) (by linarith) hb
  rw [huv] at hleft
  rw [huu] at hright
  have h := intervalIntegral.integral_mono_on hB
    (intervalIntegrable_tailPower m M (B := B) (u := r - 1) (by linarith))
    (intervalIntegrable_tailPower (fun ω => m ω * Z ω) M (B := B) (u := r - 2) (by linarith))
    (fun t ht => by
      have hc := mul_le_mul_of_nonneg_left (hcross t ht.1) (Real.rpow_nonneg ht.1 (r - 2))
      have hs : t ^ (r - 2) * t = t ^ (r - 1) := by
        have hh := Real.rpow_add_of_nonneg ht.1 (by linarith : 0 ≤ r - 2) zero_le_one
        rw [huu, Real.rpow_one] at hh
        exact hh.symm
      rwa [← mul_assoc, hs] at hc)
  rw [hleft, hright] at h
  simp_rw [← mul_div_assoc, ← Finset.sum_div] at h
  have h' := (div_le_iff₀ (by linarith : 0 < r)).mp h
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h'

/-- By time `n` the path has reached the given threshold. -/
def crossed (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) : Prop :=
  ∃ j ≤ n, t ≤ X j ω

open Classical in
private theorem crossing_path_inequality (X : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) (n : ℕ) :
    (∑ k ∈ Finset.range n, if crossed X k t ω then X (k + 1) ω - X k ω else 0) ≤
      if crossed X n t ω then X n ω - t else 0 := by
  classical
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    split
    · rename_i h
      obtain ⟨j, hj, hj'⟩ := h
      simpa only [Nat.eq_zero_of_le_zero hj] using sub_nonneg.mpr hj'
    · exact le_rfl
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases h : crossed X n t ω
    · have hs : crossed X (n + 1) t ω := by
        obtain ⟨j, hj, hj'⟩ := h
        exact ⟨j, hj.trans (Nat.le_succ _), hj'⟩
      simp only [ite_eq_left h] at ih
      simp only [ite_eq_left h, ite_eq_left hs]
      linarith
    · simp only [ite_eq_right h] at ih
      simp only [ite_eq_right h, add_zero]
      refine ih.trans ?_
      split
      · rename_i hs
        obtain ⟨j, hj, hj'⟩ := hs
        have he : j = n + 1 := by
          by_contra! hne
          exact h ⟨j, by omega, hj'⟩
        exact sub_nonneg.mpr (he ▸ hj')
      · exact le_rfl

open Classical in
/-- A finite submartingale's increments have nonnegative expectation on
each event that the threshold has already been reached. This suffices
for the crossing tail inequality with arbitrary nonnegative sample masses. -/
theorem weightedTail_crossing (m M : Ω → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ)
    (hm : ∀ ω, 0 ≤ m ω)
    (hM : ∀ t ω, t ≤ M ω ↔ crossed X n t ω)
    (hsub : ∀ k < n, ∀ t, 0 ≤
      ∑ ω, m ω * (if crossed X k t ω then X (k + 1) ω - X k ω else 0)) (t : ℝ) :
    t * weightedTail m M t ≤ weightedTail (fun ω => m ω * X n ω) M t := by
  classical
  have hsum : 0 ≤ (∑ ω, m ω *
      ∑ k ∈ Finset.range n, if crossed X k t ω then X (k + 1) ω - X k ω else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_nonneg (fun k hk => hsub k (Finset.mem_range.mp hk) t)
  have hle := Finset.sum_le_sum (s := Finset.univ)
    (fun ω _ => mul_le_mul_of_nonneg_left (crossing_path_inequality X t ω n) (hm ω))
  have hterm (ω : Ω) : m ω * (if crossed X n t ω then X n ω - t else 0) =
      (Iic (M ω)).indicator (fun _ => m ω * X n ω) t -
        t * (Iic (M ω)).indicator (fun _ => m ω) t := by
    by_cases ht : t ≤ M ω
    · simp only [ite_eq_left ((hM t ω).1 ht), indicator_of_mem (show t ∈ Iic (M ω) from ht)]
      ring
    · simp only [ite_eq_right ((hM t ω).not.mp ht),
        indicator_of_notMem (show t ∉ Iic (M ω) from ht), mul_zero, sub_zero]
  simp_rw [hterm] at hle
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hle
  exact sub_nonneg.mp (hsum.trans hle)

private theorem weighted_maximalHolder (m M Z : Ω → ℝ)
    (hm : ∀ ω, 0 ≤ m ω) (hM : ∀ ω, 0 ≤ M ω) (hZ : ∀ ω, 0 ≤ Z ω) :
    (∑ ω, m ω * Z ω * M ω ^ (21 / 20 : ℝ)) ≤
      (∑ ω, m ω * Z ω ^ (41 / 20 : ℝ)) ^ (20 / 41 : ℝ) *
        (∑ ω, m ω * M ω ^ (41 / 20 : ℝ)) ^ (21 / 41 : ℝ) := by
  let f (ω : Ω) := (m ω * Z ω ^ (41 / 20 : ℝ)) ^ (20 / 41 : ℝ)
  let g (ω : Ω) := (m ω * M ω ^ (41 / 20 : ℝ)) ^ (21 / 41 : ℝ)
  have hf (ω : Ω) : 0 ≤ m ω * Z ω ^ (41 / 20 : ℝ) :=
    mul_nonneg (hm ω) (Real.rpow_nonneg (hZ ω) _)
  have hg (ω : Ω) : 0 ≤ m ω * M ω ^ (41 / 20 : ℝ) :=
    mul_nonneg (hm ω) (Real.rpow_nonneg (hM ω) _)
  have hf' (ω : Ω) : f ω ^ (41 / 20 : ℝ) = m ω * Z ω ^ (41 / 20 : ℝ) := by
    dsimp [f]
    rw [← Real.rpow_mul (hf ω)]
    norm_num
  have hg' (ω : Ω) : g ω ^ (41 / 21 : ℝ) = m ω * M ω ^ (41 / 20 : ℝ) := by
    dsimp [g]
    rw [← Real.rpow_mul (hg ω)]
    norm_num
  have hfg (ω : Ω) : f ω * g ω = m ω * Z ω * M ω ^ (21 / 20 : ℝ) := by
    dsimp [f, g]
    rw [Real.mul_rpow (hm _) (Real.rpow_nonneg (hZ _) _),
      Real.mul_rpow (hm _) (Real.rpow_nonneg (hM _) _), ← Real.rpow_mul (hZ _),
      ← Real.rpow_mul (hM _), show (41 / 20 : ℝ) * (20 / 41) = 1 by norm_num, Real.rpow_one,
      show (41 / 20 : ℝ) * (21 / 41) = 21 / 20 by norm_num]
    calc
      _ = (m ω ^ (20 / 41 : ℝ) * m ω ^ (21 / 41 : ℝ)) * Z ω * M ω ^ (21 / 20 : ℝ) := by ring
      _ = _ := by
        rw [← Real.rpow_add_of_nonneg (hm _) (by norm_num : (0 : ℝ) ≤ 20 / 41)
          (by norm_num : (0 : ℝ) ≤ 21 / 41),
          show (20 / 41 + 21 / 41 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hc : Real.HolderConjugate (41 / 20) (41 / 21) := by
    norm_num [Real.HolderConjugate, Real.holderTriple_iff]
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ (f := f) (g := g) hc
    (fun ω _ => Real.rpow_nonneg (hf ω) _) (fun ω _ => Real.rpow_nonneg (hg ω) _)
  simpa only [hfg, hf', hg', show (1 / (41 / 20) : ℝ) = 20 / 41 by norm_num,
    show (1 / (41 / 21) : ℝ) = 21 / 41 by norm_num] using h

/-- Doob's finite maximal moment at the exponent used by the traversal
estimate, derived from the first-crossing tail inequality. -/
theorem finite_maximal_41_20 (m M Z : Ω → ℝ)
    (hm : ∀ ω, 0 ≤ m ω) (hM : ∀ ω, 0 ≤ M ω) (hZ : ∀ ω, 0 ≤ Z ω)
    (hcross : ∀ t ≥ (0 : ℝ), t * weightedTail m M t ≤ weightedTail (fun ω => m ω * Z ω) M t) :
    (∑ ω, m ω * M ω ^ (41 / 20 : ℝ)) ≤
      (41 / 21 : ℝ) ^ (41 / 20 : ℝ) * ∑ ω, m ω * Z ω ^ (41 / 20 : ℝ) := by
  let A := ∑ ω, m ω * M ω ^ (41 / 20 : ℝ)
  let B := ∑ ω, m ω * Z ω ^ (41 / 20 : ℝ)
  have hA : 0 ≤ A :=
    Finset.sum_nonneg (fun ω _ => mul_nonneg (hm ω) (Real.rpow_nonneg (hM ω) _))
  have hB : 0 ≤ B :=
    Finset.sum_nonneg (fun ω _ => mul_nonneg (hm ω) (Real.rpow_nonneg (hZ ω) _))
  change A ≤ (41 / 21 : ℝ) ^ (41 / 20 : ℝ) * B
  by_cases h : A = 0
  · rw [h]
    positivity
  have hpos : 0 < A := lt_of_le_of_ne hA (Ne.symm h)
  have h₀ : A ≤ (41 / 21 : ℝ) * ∑ ω, m ω * Z ω * M ω ^ (21 / 20 : ℝ) := by
    simpa only [A, show (41 / 20 - 1 : ℝ) = 21 / 20 by norm_num,
      show ((41 / 20) / (21 / 20) : ℝ) = 41 / 21 by norm_num] using
      finite_maximal_of_crossing_tail (r := 41 / 20) (by norm_num) m M Z hM hcross
  have h₁ : A ≤ (41 / 21 : ℝ) * (B ^ (20 / 41 : ℝ) * A ^ (21 / 41 : ℝ)) :=
    h₀.trans (mul_le_mul_of_nonneg_left (weighted_maximalHolder m M Z hm hM hZ) (by norm_num))
  have hpow : A ^ (20 / 41 : ℝ) = A / A ^ (21 / 41 : ℝ) := by
    rw [show (20 / 41 : ℝ) = 1 - 21 / 41 by norm_num, Real.rpow_sub hpos, Real.rpow_one]
  have h₂ : A ^ (20 / 41 : ℝ) ≤ (41 / 21 : ℝ) * B ^ (20 / 41 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ (by positivity)).2
    simpa only [← mul_assoc] using h₁
  have h₃ := Real.rpow_le_rpow (by positivity : 0 ≤ A ^ (20 / 41 : ℝ)) h₂
    (by norm_num : (0 : ℝ) ≤ 41 / 20)
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hA, ← Real.rpow_mul hB] at h₃
  simpa only [show (20 / 41 * (41 / 20) : ℝ) = 1 by norm_num, Real.rpow_one] using h₃

/-- The square-function bound for a finite martingale under arbitrary
nonnegative sample masses. The finite martingale premise is the vanishing
of each increment against functions of its prefix. -/
theorem finite_martingale_squareFunction_41_20 (m : Ω → ℝ)
    (n : ℕ) (S : ℕ → Ω → ℝ)
    (hm : ∀ ω, 0 ≤ m ω) (hS₀ : ∀ ω, S 0 ω = 0)
    (hstep : ∀ k < n, ∀ g : Ω → ℝ,
      (∀ ω ω', (∀ j ≤ k, S j ω = S j ω') → g ω = g ω') →
        (∑ ω, m ω * (g ω * (S (k + 1) ω - S k ω))) = 0) :
    (∑ ω, m ω * |S n ω| ^ (41 / 20 : ℝ)) ≤
      (((41 / 20 : ℝ) * (21 / 20)) *
        ((41 / 21 : ℝ) ^ (41 / 20 : ℝ)) ^ (1 / 41 : ℝ)) ^ (41 / 40 : ℝ) *
        ∑ ω, m ω * (∑ j ∈ Finset.range n, (S (j + 1) ω - S j ω) ^ 2) ^ (41 / 40 : ℝ) := by
  classical
  let X (j : ℕ) (ω : Ω) := |S j ω|
  let M (ω : Ω) := (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => X k ω)
  have hM (t : ℝ) (ω : Ω) : t ≤ M ω ↔ crossed X n t ω := by
    simp only [M, Finset.le_sup'_iff, Finset.mem_range, Nat.lt_succ_iff, crossed]
  have hle (ω : Ω) (j : ℕ) (hj : j ≤ n) : |S j ω| ≤ M ω :=
    (hM _ _).2 ⟨j, hj, le_rfl⟩
  have hsub (k : ℕ) (hk : k < n) (t : ℝ) : 0 ≤
      ∑ ω, m ω * (if crossed X k t ω then X (k + 1) ω - X k ω else 0) := by
    let g (ω : Ω) : ℝ := if crossed X k t ω then (if 0 ≤ S k ω then 1 else -1) else 0
    have htest := hstep k hk g (fun ω ω' hw => by
      have he : crossed X k t ω ↔ crossed X k t ω' := by
        constructor <;> rintro ⟨j, hj, ht⟩ <;>
          exact ⟨j, hj, by simpa only [X, hw j hj] using ht⟩
      simp only [g, he, hw k le_rfl])
    calc
      0 = ∑ ω, m ω * (g ω * (S (k + 1) ω - S k ω)) := htest.symm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro ω _
        apply mul_le_mul_of_nonneg_left _ (hm ω)
        by_cases hc : crossed X k t ω
        · by_cases hs : 0 ≤ S k ω
          · simp only [g, ite_eq_left hc, ite_eq_left hs, one_mul, X, abs_of_nonneg hs]
            linarith [le_abs_self (S (k + 1) ω)]
          · simp only [g, ite_eq_left hc, ite_eq_right hs, neg_one_mul, X,
              abs_of_neg (lt_of_not_ge hs)]
            linarith [neg_le_abs (S (k + 1) ω)]
        · simp [g, hc]
  have hDoob := finite_maximal_41_20 m M (X n) hm
    (fun ω => (abs_nonneg _).trans (hle ω 0 (Nat.zero_le n))) (fun _ => abs_nonneg _)
    (fun t _ => weightedTail_crossing m M X n hm hM hsub t)
  refine finite_squareFunction_41_20_of_maximal n m M S _ (by positivity) hm hS₀ hle ?_ hDoob
  intro j hj
  exact hstep j hj (fun ω => (41 / 20 : ℝ) * |S j ω| ^ (1 / 20 : ℝ) * S j ω)
    (fun ω ω' he => by rw [he j le_rfl])

end

end LorentzMirror.Moments
