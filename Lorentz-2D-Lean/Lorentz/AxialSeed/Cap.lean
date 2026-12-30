module

public import Lorentz.AxialSeed.Mean
public import Lorentz.CenteredMean
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.AxialSeed

open Classical MeasureTheory Lorentz.Geometry Lorentz.LocalCounts Lorentz.PackingExits
open scoped BigOperators

/-- The same grid used for the centered cut-square cover contains every
inward stub of the steep rectangle at these dyadic widths. -/
theorem steepStub_grid (r : ℕ) (hr : 0 < r) (a : SeedStub (4 * (r : ℤ))) :
    ∃ j : GridIndex, a.dart.tail ∈ square (gridCenter r j) r := by
  apply core_grid_covers r hr
  have h := (mem_rectangle_iff_depth .left _ _ _ a.dart.head).mp a.head_inside
  change (0 ≤ a.dart.head.1 ∧ a.dart.head.1 ≤ 20*(4*(r : ℤ))) ∧
    -(4*(r : ℤ)) ≤ a.dart.head.2 ∧ a.dart.head.2 ≤ 11*(4*(r : ℤ)) at h
  rcases a with ⟨⟨⟨x,y⟩,d⟩,_,_⟩
  cases d <;> (simp [Dart.head, Direction.step, mem_square] at h ⊢; omega)

/-- The actual steep rectangle has a long-count mean at the smaller
dyadic packing scale, with the fixed grid multiplicity. -/
theorem steep_long_mean (q : ℝ) (hq : 0 < q ∧ q < 1) (w : ℕ) :
    let s : ℤ := 4 * (2 : ℤ)^w
    (∫ ω, (longCount (steepCut s) (steepRegion s) (s : ℝ) ω : ℝ) ∂iidLaw q hq) ≤
      (Fintype.card GridIndex : ℝ) * κ q hq w := by
  let r : ℕ := 2^w
  let s : ℤ := 4*(r : ℤ)
  have hr : 0 < r := by positivity
  have hspan : (s : ℝ) = 4*(r : ℝ) := by
    simp [s]
  have hs : (4 * (2 : ℤ)^w) = s := by simp [s,r]
  change (∫ ω, (longCount (steepCut _) (steepRegion _) _ ω : ℝ) ∂iidLaw q hq) ≤ _
  rw [hs,hspan]
  choose home hhome using (steepStub_grid r hr)
  let P (j : GridIndex) (ω : Config) := (packingNumber ω (square (gridCenter r j) (2*r+1))
    (squarePoints (gridCenter r j) (2*r)) (r : ℝ) : ℝ)
  calc
    _ ≤ (1 : ℝ) * ∑ j, ∫ ω, P j ω ∂iidLaw q hq := by
      apply mean_le_of_cover (iidLaw q hq)
        (fun ω => (longCount (steepCut s) (steepRegion s) (4 * (r : ℝ)) ω : ℝ))
        P 1 (fun _ => Nat.cast_nonneg _)
        (fun j => CenteredMean.integrable_squarePacking _ (gridCenter r j) (2*r) (r : ℝ))
      intro ω
      rw [one_mul]
      have h := longCount_le_packingCover (steepCut s) (steepRegion s) ω Finset.univ
        home (gridCenter r) r r hr (fun _ => Finset.mem_univ _) hhome
      rw [← two_mul] at h
      simpa only [P, Nat.cast_sum] using (Nat.cast_le.mpr h : (longCount _ _ _ _ : ℝ) ≤ ↑_)
    _ ≤ (1 : ℝ) * ∑ _j : GridIndex, κ q hq w := by
      apply mul_le_mul_of_nonneg_left _ zero_le_one
      apply Finset.sum_le_sum
      intro j _
      simpa only [P,r,Nat.cast_pow,Nat.cast_ofNat] using
        CenteredMean.mean_smallPacking_le_kappa q hq w (gridCenter r j)
    _ = _ := by rw [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Both inlet events can be used jointly by controlling their two
exceptional masses and the actual clipped long-count overflow. -/
theorem steep_good_mass_lower (s : ℤ) (m q : ℝ) (hq : 0 < q ∧ q < 1) (J U : ℕ)
    (K errL errR : ℝ) (hK : 0 ≤ K) (hU : 2*K ≤ U)
    (hmean : (∫ ω, (longCount (steepCut s) (steepRegion s) (s : ℝ) ω : ℝ) ∂iidLaw q hq) ≤ K)
    (hL : (iidLaw q hq).real {ω | (sideStarts s m .left ω).card < J} ≤ errL)
    (hR : (iidLaw q hq).real {ω | (sideStarts s m .right ω).card < J} ≤ errR) :
    1 - errL - errR - Real.exp (-K/192) ≤ (iidLaw q hq).real (steepGood s m J U) := by
  let μ := iidLaw q hq
  let L : Set Config := {ω | (sideStarts s m .left ω).card < J}
  let R : Set Config := {ω | (sideStarts s m .right ω).card < J}
  let B : Set Config := {ω | 2*K ≤ (longCount (steepCut s) (steepRegion s) (s : ℝ) ω : ℝ)}
  have hB : μ.real B ≤ Real.exp (-K/192) :=
    longCount_upper_tail_twice_scale _ _ _ q hq K hK hmean
  have hsub : Set.univ ⊆ steepGood s m J U ∪ ((L ∪ R) ∪ B) := by
    intro ω _
    by_cases hl : J ≤ (sideStarts s m .left ω).card
    · by_cases hr : J ≤ (sideStarts s m .right ω).card
      · by_cases hb : longCount (steepCut s) (steepRegion s) (s : ℝ) ω ≤ U
        · exact Or.inl ⟨hl,hr,hb⟩
        · exact Or.inr (Or.inr (hU.trans (Nat.cast_le.mpr (Nat.le_of_lt (lt_of_not_ge hb)))))
      · exact Or.inr (Or.inl (Or.inr (lt_of_not_ge hr)))
    · exact Or.inr (Or.inl (Or.inl (lt_of_not_ge hl)))
  have h₀ := measureReal_mono (μ := μ) hsub
    (measure_ne_top μ (steepGood s m J U ∪ ((L ∪ R) ∪ B)))
  have h₁ := measureReal_union_le (μ := μ) (steepGood s m J U) ((L ∪ R) ∪ B)
  have h₂ := measureReal_union_le (μ := μ) (L ∪ R) B
  have h₃ := measureReal_union_le (μ := μ) L R
  rw [probReal_univ] at h₀
  change μ.real L ≤ errL at hL
  change μ.real R ≤ errR at hR
  linarith

end Lorentz.AxialSeed
