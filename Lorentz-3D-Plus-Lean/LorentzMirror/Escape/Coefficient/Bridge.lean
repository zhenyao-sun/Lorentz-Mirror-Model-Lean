import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace LorentzMirror.Escape.Coefficient

noncomputable section

/-- Mass of a nonzero signed geometric length with turn parameter `t`. -/
def signedMass (t : ℝ) (x : ℤ) : ℝ :=
  if x = 0 then 0 else t / 2 * (1 - t) ^ (x.natAbs - 1)

theorem signedMass_nonneg {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (x : ℤ) :
    0 ≤ signedMass t x := by
  unfold signedMass
  split
  · rfl
  · exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr ht1) _)

theorem signedMass_le {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (x : ℤ) :
    signedMass t x ≤ t / 2 := by
  unfold signedMass
  split
  · positivity
  · exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (sub_nonneg.mpr ht1) (by linarith))

theorem signedMass_even (t : ℝ) : Function.Even (signedMass t) := by
  intro x
  simp [signedMass]

private theorem hasSum_int_even {f : ℤ → ℝ} {s : ℝ}
    (hf : Function.Even f) (h0 : f 0 = 0) (hs : HasSum (fun n : ℕ => f ((n : ℤ) + 1)) s) :
    HasSum f (s + s) := by
  apply HasSum.of_nat_of_neg_add_one
  · have h := (hasSum_nat_add_iff (f := fun n : ℕ => f (n : ℤ)) (g := s) 1).mp
      (by simpa only [Nat.cast_add, Nat.cast_one] using hs)
    simpa [h0] using h
  · convert hs using 1
    exact funext fun n : ℕ => hf ((n : ℤ) + 1)

@[simp] theorem signedMass_natSucc (t : ℝ) (n : ℕ) :
    signedMass t (↑(n + 1) : ℤ) = t / 2 * (1 - t) ^ n := by
  have h : (↑(n + 1) : ℤ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [signedMass, h, ite_false, Int.natAbs_natCast, Nat.add_sub_cancel]

theorem signedMass_hasSum {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    HasSum (signedMass t) 1 := by
  have h := (hasSum_geometric_of_lt_one (sub_nonneg.mpr ht1 : 0 ≤ 1 - t)
    (by linarith : 1 - t < 1)).mul_left (t / 2)
  have hs : HasSum (fun n : ℕ => signedMass t ((n : ℤ) + 1)) (1 / 2) := by
    convert h using 1
    · ext n
      rw [← Int.natCast_succ]
      exact signedMass_natSucc t n
    · rw [show 1 - (1 - t) = t by ring]
      field_simp
  convert hasSum_int_even (signedMass_even t) (by simp [signedMass]) hs using 1
  norm_num

/-- The expected unsigned length is the mean of a positive geometric variable. -/
theorem signedMass_weighted_hasSum {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    HasSum (fun x : ℤ => (x.natAbs : ℝ) * signedMass t x) (1 / t) := by
  have hn : ‖1 - t‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1)]
    linarith
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hn).mul_left (t / 2)
  have hs : HasSum (fun n : ℕ => (((n : ℤ) + 1).natAbs : ℝ) * signedMass t ((n : ℤ) + 1))
      (1 / (2 * t)) := by
    convert h using 1
    · ext n
      rw [← Int.natCast_succ]
      simp only [signedMass_natSucc, Int.natAbs_natCast, Nat.choose_one_right]
      ring
    · rw [show 1 - (1 - t) = t by ring]
      norm_num
      field_simp
  have he : Function.Even (fun x : ℤ => (x.natAbs : ℝ) * signedMass t x) := by
    intro x
    simp only [Int.natAbs_neg, signedMass_even t x]
  have hh := hasSum_int_even he (by simp) hs
  convert hh using 1
  ring

/-- One step of convolution for independent integer-valued lengths. -/
def convolve (f g : ℤ → ℝ) (x : ℤ) : ℝ :=
  ∑' y : ℤ, f y * g (x - y)

private theorem convolve_nonneg {f g : ℤ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ convolve f g :=
  fun _ => tsum_nonneg fun y => mul_nonneg (hf y) (hg _)

private theorem convolve_hasSum {f g : ℤ → ℝ} (hf₀ : 0 ≤ f) (hg₀ : 0 ≤ g)
    (hf : HasSum f 1) (hg : HasSum g 1) :
    HasSum (convolve f g) 1 := by
  have hright (y : ℤ) : HasSum (fun x : ℤ => f y * g (x - y)) (f y) := by
    simpa using (((Equiv.subRight y).hasSum_iff.mpr hg).mul_left (f y))
  let F : ℤ × ℤ → ℝ := fun p => f p.1 * g (p.2 - p.1)
  have hF : Summable F := by
    refine (summable_prod_of_nonneg (f := F) fun p => mul_nonneg (hf₀ _) (hg₀ _)).mpr
      ⟨fun y => (hright y).summable, ?_⟩
    simpa only [F, (hright _).tsum_eq] using hf.summable
  have htotal : HasSum F 1 := by
    convert hF.hasSum using 1
    rw [hF.tsum_prod]
    simpa only [F, (hright _).tsum_eq] using hf.tsum_eq.symm
  have hswap := (Equiv.prodComm ℤ ℤ).hasSum_iff.mpr htotal
  exact hswap.prod_fiberwise (fun x => (hswap.summable.prod_factor x).hasSum)

/-- Distribution of the sum of `n + 1` independent signed lengths. -/
def signedSum (t : ℝ) : ℕ → ℤ → ℝ
  | 0 => signedMass t
  | n + 1 => convolve (signedSum t n) (signedMass t)

theorem signedSum_nonneg {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) :
    0 ≤ signedSum t n := by
  induction n with
  | zero => exact signedMass_nonneg ht ht1
  | succ n ih => exact convolve_nonneg ih (signedMass_nonneg ht ht1)

theorem signedSum_hasSum {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ) :
    HasSum (signedSum t n) 1 := by
  induction n with
  | zero => exact signedMass_hasSum ht ht1
  | succ n ih =>
    exact convolve_hasSum (signedSum_nonneg ht.le ht1 _) (signedMass_nonneg ht.le ht1)
      ih (signedMass_hasSum ht ht1)

theorem signedSum_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ) (x : ℤ) :
    signedSum t n x ≤ t / 2 := by
  cases n with
  | zero => exact signedMass_le ht.le ht1 x
  | succ n =>
    change (∑' y : ℤ, signedSum t n y * signedMass t (x - y)) ≤ t / 2
    have h₀ := signedSum_nonneg ht.le ht1 n
    have h₁ : ∀ y : ℤ, signedSum t n y * signedMass t (x - y) ≤ signedSum t n y * (t / 2) :=
      fun y => mul_le_mul_of_nonneg_left (signedMass_le ht.le ht1 _) (h₀ y)
    have hs := (signedSum_hasSum ht ht1 n).mul_right (t / 2)
    rw [← one_mul (t / 2), ← hs.tsum_eq]
    exact (Summable.of_nonneg_of_le (fun y => mul_nonneg (h₀ y) (signedMass_nonneg ht.le ht1 _))
      h₁ hs.summable).tsum_le_tsum h₁ hs.summable

/-- Closing probability for `n + 2` independent signed geometric runs. -/
def bridgeMass (t : ℝ) (n : ℕ) : ℝ := signedSum t (n + 1) 0

/-- Closing mass weighted by the length of the first run. The other `n + 1`
runs must cancel that first signed length. -/
def bridgeMoment (t : ℝ) (n : ℕ) : ℝ :=
  ∑' x : ℤ, (x.natAbs : ℝ) * signedMass t x * signedSum t n (-x)

theorem bridgeMoment_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ) :
    bridgeMoment t n ≤ 1 / 2 := by
  let w := fun x : ℤ => (x.natAbs : ℝ) * signedMass t x
  have h₀ (x : ℤ) : 0 ≤ w x := mul_nonneg (by positivity) (signedMass_nonneg ht.le ht1 x)
  have h₁ (x : ℤ) : w x * signedSum t n (-x) ≤ w x * (t / 2) :=
    mul_le_mul_of_nonneg_left (signedSum_le ht ht1 n _) (h₀ x)
  have hs := (signedMass_weighted_hasSum ht ht1).mul_right (t / 2)
  have he : (1 / t) * (t / 2) = 1 / 2 := by field_simp
  rw [← he, ← hs.tsum_eq]
  exact (Summable.of_nonneg_of_le (fun x => mul_nonneg (h₀ x) (signedSum_nonneg ht.le ht1 n _))
    h₁ hs.summable).tsum_le_tsum h₁ hs.summable

end

end LorentzMirror.Escape.Coefficient
