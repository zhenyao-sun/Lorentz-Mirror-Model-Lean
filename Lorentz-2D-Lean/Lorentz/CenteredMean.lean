module

public import Lorentz.CenteredMean.PackingTranslation
public import Lorentz.LongCountCover
public import Lorentz.PackingExits
public import Lorentz.ScaleComparison
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.CenteredMean

open MeasureTheory LocalCounts PackingExits
open scoped BigOperators
open Classical

private theorem squarePoints_mono (c : Vertex) {r R : ℕ} (h : r ≤ R) :
    squarePoints c r ⊆ squarePoints c R := by
  intro p hp
  change (c.1 : ℝ) - r ≤ p.1 ∧ p.1 ≤ c.1 + r ∧
      (c.2 : ℝ) - r ≤ p.2 ∧ p.2 ≤ c.2 + r at hp
  have hh : (r : ℝ) ≤ R := by exact_mod_cast h
  exact ⟨by linarith [hp.1], by linarith [hp.2.1],
    by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩

/-- An expected packing in a radius-(2\cdot 2^w) translated square with span (2^w)
is bounded by the canonical packing mean at index `w`. -/
theorem mean_smallPacking_le_kappa (q : ℝ) (hq : 0 < q ∧ q < 1)
    (w : ℕ) (c : Vertex) :
    (∫ ω, (packingNumber ω (square c (2 * 2 ^ w + 1))
        (squarePoints c (2 * 2 ^ w)) (2 ^ w) : ℝ) ∂iidLaw q hq) ≤ κ q hq w := by
  let r : ℕ := 2 ^ w
  rw [mean_squarePacking_translate]
  have hr : 2 * r ≤ 8 * r := by omega
  have hp (ω : Config) : (packingNumber ω (square 0 (2 * r + 1))
      (squarePoints 0 (2 * r)) (2 ^ w) : ℝ) ≤ scalePacking ω w := by
    apply Nat.cast_le.mpr
    change packingNumber ω (square 0 (2 * r + 1)) (squarePoints 0 (2 * r)) (2 ^ w) ≤
      packingNumber ω (square 0 (8 * r + 1)) (squarePoints 0 (8 * r)) (2 ^ w)
    exact Geometry.packingNumber_mono ω (square_mono 0 (by omega)) (squarePoints_mono 0 hr) le_rfl
  calc
    _ ≤ ∫ ω, (scalePacking ω w : ℝ) ∂iidLaw q hq :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => Nat.cast_nonneg _)
        (integrable_scalePacking _ _) (ae_of_all _ hp)
    _ ≤ _ := by unfold κ; linarith

private theorem tail_of_inwardStub_mem_succ {c : Vertex} {r : ℕ}
    (a : CutStub (square c r)) : a.dart.tail ∈ square c (r + 1) := by
  rcases a with ⟨⟨⟨x, y⟩, d⟩, h, _⟩
  cases d <;> simp [Dart.head, Direction.step, mem_square] at h ⊢ <;> omega

/-- For `u = w + 2`, the centered cut-square count at span `2^u` is covered by
a fixed number of packings with span `2^w`. This estimate is unconditional. -/
theorem centeredLongCount_mean_le_kappa (q : ℝ) (hq : 0 < q ∧ q < 1) (w : ℕ) :
    (∫ ω, (longCount (square 0 (2 * 2 ^ (w + 2)))
        (cutSquare 0 (2 * 2 ^ (w + 2))) ((2 ^ (w + 2) : ℕ) : ℝ) ω : ℝ) ∂iidLaw q hq) ≤
      (Fintype.card GridIndex : ℝ) * κ q hq w := by
  let r : ℕ := 2 ^ w
  have hr : 0 < r := by positivity
  let inside := square 0 (2 * 2 ^ (w + 2))
  let region := cutSquare 0 (2 * 2 ^ (w + 2))
  let center := gridCenter r
  have hu : (2 : ℕ) ^ (w + 2) = 4 * r := by simp [r, pow_add, mul_comm]
  have hnear (a : CutStub inside) : ∃ j, a.dart.tail ∈ square (center j) r := by
    have ht := tail_of_inwardStub_mem_succ a
    apply core_grid_covers r hr
    apply square_mono 0 (show 2 * 2 ^ (w + 2) + 1 ≤ 128 * r + 1 by rw [hu]; omega)
    exact ht
  choose home hhome using hnear
  let P (j : GridIndex) (ω : Config) := (packingNumber ω (square (center j) (2 * r + 1))
    (squarePoints (center j) (2 * r)) (r : ℝ) : ℝ)
  have hspan : ((2 ^ (w + 2) : ℕ) : ℝ) = 4 * (r : ℝ) := by exact_mod_cast hu
  change (∫ ω, (longCount inside region ((2 ^ (w + 2) : ℕ) : ℝ) ω : ℝ) ∂iidLaw q hq) ≤ _
  rw [hspan]
  calc
    _ ≤ (1 : ℝ) * ∑ j, ∫ ω, P j ω ∂iidLaw q hq := by
      apply mean_le_of_cover (iidLaw q hq)
        (fun ω => (longCount inside region (4 * (r : ℝ)) ω : ℝ)) P 1
        (fun _ => Nat.cast_nonneg _)
        (fun j => integrable_squarePacking _ (center j) (2 * r) (r : ℝ))
      intro ω
      rw [one_mul]
      have h := Geometry.longCount_le_packingCover inside region ω Finset.univ home center r r hr
        (fun _ => Finset.mem_univ _) hhome
      rw [← two_mul] at h
      change (longCount inside region (4 * (r : ℝ)) ω : ℝ) ≤
        ∑ j, (packingNumber ω (square (center j) (2 * r + 1))
          (squarePoints (center j) (2 * r)) (r : ℝ) : ℝ)
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr h
    _ ≤ (1 : ℝ) * ∑ _j : GridIndex, κ q hq w := by
      apply mul_le_mul_of_nonneg_left _ zero_le_one
      apply Finset.sum_le_sum
      intro j _
      simpa only [P, r, Nat.cast_pow, Nat.cast_ofNat] using mean_smallPacking_le_kappa q hq w (center j)
    _ = _ := by rw [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A uniform deterministic bound for the centered counts at indices zero and one. -/
noncomputable def smallCenteredCountCap : ℕ :=
  (Finset.range 2).sup fun u => Fintype.card (CutStub (square 0 (2 * 2 ^ u)))

theorem centeredLongCount_mean_small (q : ℝ) (hq : 0 < q ∧ q < 1) {u : ℕ} (hu : u < 2) :
    (∫ ω, (longCount (square 0 (2 * 2 ^ u))
        (cutSquare 0 (2 * 2 ^ u)) ((2 ^ u : ℕ) : ℝ) ω : ℝ) ∂iidLaw q hq) ≤ smallCenteredCountCap := by
  have hcap (ω : Config) :
      longCount (square 0 (2 * 2 ^ u)) (cutSquare 0 (2 * 2 ^ u)) ((2 ^ u : ℕ) : ℝ) ω ≤
        smallCenteredCountCap := by
    calc
      _ ≤ Fintype.card (CutStub (square 0 (2 * 2 ^ u))) :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq Finset.card_univ
      _ ≤ _ := Finset.le_sup (f := fun u => Fintype.card (CutStub (square 0 (2 * 2 ^ u))))
        (Finset.mem_range.mpr hu)
  have h := integral_mono_of_nonneg (μ := iidLaw q hq)
    (ae_of_all _ fun ω => Nat.cast_nonneg (longCount (square 0 (2 * 2 ^ u))
      (cutSquare 0 (2 * 2 ^ u)) ((2 ^ u : ℕ) : ℝ) ω))
    (integrable_const (smallCenteredCountCap : ℝ))
    (ae_of_all _ fun ω => Nat.cast_le.mpr (hcap ω))
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h

/-- One coefficient for the two finite exceptions and the six-scale comparison. -/
noncomputable def centeredMeanConstant (B : ℝ) : ℝ :=
  (smallCenteredCountCap : ℝ) + Fintype.card GridIndex * B

theorem centeredMeanConstant_nonneg {B : ℝ} (hB : 0 ≤ B) : 0 ≤ centeredMeanConstant B :=
  add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hB)

/-- The centered mean needs only the backward comparison across a gap of six,
when that gap exists. In the two smaller long-count cases the finite cutoff suffices. -/
theorem centeredLongCount_mean_le_of_six_gap (q : ℝ) (hq : 0 < q ∧ q < 1)
    (u : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hgap : ∀ w, u = w + 2 → κ q hq w ≤ B * κ q hq (u + 4)) :
    (∫ ω, (longCount (square 0 (2 * 2 ^ u))
        (cutSquare 0 (2 * 2 ^ u)) ((2 ^ u : ℕ) : ℝ) ω : ℝ) ∂iidLaw q hq) ≤
      centeredMeanConstant B * κ q hq (u + 4) := by
  rcases lt_or_ge u 2 with hu | hu
  · refine (centeredLongCount_mean_small q hq hu).trans ?_
    have hκ := one_le_κ q hq (u + 4)
    calc
      _ ≤ centeredMeanConstant B := le_add_of_nonneg_right (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (centeredMeanConstant_nonneg hB) hκ
  · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hu
    rw [Nat.add_comm 2] at hgap ⊢
    calc
      _ ≤ (Fintype.card GridIndex : ℝ) * κ q hq w := centeredLongCount_mean_le_kappa q hq w
      _ ≤ (Fintype.card GridIndex : ℝ) * (B * κ q hq (w + 2 + 4)) :=
        mul_le_mul_of_nonneg_left (hgap w rfl) (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ ((one_le_κ q hq _).trans' zero_le_one)
        exact le_add_of_nonneg_left (Nat.cast_nonneg _)

/-- At a regular packing scale the required centered mean follows from the checked
long-count cover and the exact iid packing translation law. -/
theorem centeredLongCount_mean_le_of_regularAt (q : ℝ) (hq : 0 < q ∧ q < 1) (a : ℝ)
    (u : ℕ) (hreg : RegularAt q hq a (u + 4)) :
    (∫ ω, (longCount (square 0 (2 * 2 ^ u))
        (cutSquare 0 (2 * 2 ^ u)) ((2 ^ u : ℕ) : ℝ) ω : ℝ) ∂iidLaw q hq) ≤
      centeredMeanConstant ((2 : ℝ) ^ (a * 6)) * κ q hq (u + 4) := by
  apply centeredLongCount_mean_le_of_six_gap q hq u _ (by positivity)
  intro w hu
  have h := hreg w (by omega)
  simpa only [show u + 4 - w = 6 by omega, Nat.cast_ofNat] using h

/-- The packing moment only needs the six-step comparison at large scales.
The statement uses a single comparison at the chosen scale, and small scales
need no comparison. -/
theorem scalePacking_second_moment_of_six_gap (q : ℝ) (hq : 0 < q ∧ q < 1)
    (v : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hgap : ∀ w, v = w + 6 → κ q hq w ≤ B * κ q hq v) :
    (∫ ω, (scalePacking ω v : ℝ) ^ 2 ∂iidLaw q hq) ≤
      secondMomentConstant (centeredMeanConstant B) * (κ q hq v) ^ 2 := by
  apply PackingExits.scalePacking_second_moment q hq v
    (centeredMeanConstant B) (centeredMeanConstant_nonneg hB)
  intro u hv
  rw [hv]
  apply centeredLongCount_mean_le_of_six_gap q hq u B hB
  intro w hu
  have h := hgap w (by omega)
  rwa [hv] at h

/-- The regular-scale packing second moment, including the exceptional small scales. -/
theorem scalePacking_second_moment_of_regularAt (q : ℝ) (hq : 0 < q ∧ q < 1) (a : ℝ)
    (v : ℕ) (hreg : RegularAt q hq a v) :
    (∫ ω, (scalePacking ω v : ℝ) ^ 2 ∂iidLaw q hq) ≤
      secondMomentConstant (centeredMeanConstant ((2 : ℝ) ^ (a * 6))) * (κ q hq v) ^ 2 := by
  apply scalePacking_second_moment_of_six_gap q hq v _ (by positivity)
  intro w hv
  have h := hreg w (by omega)
  simpa only [show v - w = 6 by omega, Nat.cast_ofNat] using h

/-- The scaled form of exponent-one regularity used in the geometric comparison
implies the backward-ratio form used by local counts. -/
theorem regularAt_one_of_regularOne (q : ℝ) (hq : 0 < q ∧ q < 1) (v : ℕ)
    (hreg : Geometry.RegularOne (κ q hq) v) : RegularAt q hq 1 v := by
  intro w hw
  rw [one_mul, Real.rpow_natCast]
  apply (mul_le_mul_iff_left₀ (pow_pos (by norm_num : (0 : ℝ) < 2) w)).mp
  have he : (2 : ℝ) ^ (v - w) * 2 ^ w = 2 ^ v := by rw [← pow_add, Nat.sub_add_cancel hw]
  calc
    _ = 2 ^ w * κ q hq w := mul_comm _ _
    _ ≤ 2 ^ v * κ q hq v := hreg w hw
    _ = _ := by rw [← he]; ring

theorem scalePacking_second_moment_of_regularOne (q : ℝ) (hq : 0 < q ∧ q < 1) (v : ℕ)
    (hreg : Geometry.RegularOne (κ q hq) v) :
    (∫ ω, (scalePacking ω v : ℝ) ^ 2 ∂iidLaw q hq) ≤
      secondMomentConstant (centeredMeanConstant 64) * (κ q hq v) ^ 2 := by
  simpa only [one_mul, show (2 : ℝ) ^ (6 : ℝ) = 64 by norm_num] using
    scalePacking_second_moment_of_regularAt q hq 1 v (regularAt_one_of_regularOne q hq v hreg)

end Lorentz.CenteredMean
