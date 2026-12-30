module

public import Lorentz.RectangleElongation.LayoutMean
public import Lorentz.CenteredMean
public import Lorentz.ForwardPacking
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.RectangleElongation

open Classical MeasureTheory Lorentz.ForwardPacking Lorentz.LocalCounts Lorentz.Surgery
open scoped BigOperators

private theorem tail_mem_square_of_head {r : ℕ} (d : Dart) (h : d.head ∈ square 0 r) :
    d.tail ∈ square 0 (r+1) := by
  rcases d with ⟨⟨x,y⟩,direction⟩
  cases direction <;> simp [Dart.head,Direction.step,mem_square] at h ⊢ <;> omega

/-- A long-path mean bound for an arbitrary finite cut in the specified
ambient lattice square. All covering packings are actual translated counts. -/
theorem regular_longCount_mean (q : ℝ) (hq : 0 < q ∧ q < 1) (a : ℝ)
    (w u B : ℕ) (hw : w ≤ u) (hB : 0 < B) (hreg : RegularAt q hq a u)
    (inside : Finset Vertex) (region : Set Point)
    (hInside : inside ⊆ square 0 (8*(2^w*B))) :
    (∫ ω, (longCount inside region (4*((2^w : ℕ) : ℝ)) ω : ℝ) ∂iidLaw q hq) ≤
      ((Fintype.card (DyadicGrid B) : ℕ) : ℝ) *
        (2 : ℝ)^(a*((u-w : ℕ) : ℝ)) * κ q hq u := by
  let r : ℕ := 2^w
  have hr : 0 < r := by dsimp [r]; positivity
  have hnear (v : CutStub inside) : ∃ j, v.dart.tail ∈ square (dyadicCenter r B j) r :=
    dyadic_grid_covers r B hr hB (tail_mem_square_of_head v.dart (hInside v.head_inside))
  choose home hhome using hnear
  have h := Geometry.mean_longCount_le_of_packingCover q hq a u hreg
    (fun _ : DyadicGrid B ↦ w) (fun _ ↦ hw) inside region home (dyadicCenter r B) r r hr hhome
    (fun j ↦ by
      simpa only [← two_mul] using CenteredMean.integrable_squarePacking
        (iidLaw q hq) (dyadicCenter r B j) (2*r) (r : ℝ))
    (fun j ↦ by
      simpa only [← two_mul, r, Nat.cast_pow,Nat.cast_ofNat] using
        CenteredMean.mean_smallPacking_le_kappa q hq w (dyadicCenter r B j))
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,r] using h

/-- An integer phase cutoff from the actual scale packing mean. -/
theorem regular_cap_rounding {A K : ℝ} (hA : 0 ≤ A) (hK : 1 ≤ K) :
    let U : ℕ := ⌈2*(A*K)⌉₊
    2*(A*K) ≤ (U : ℝ) ∧ (U : ℝ)+4 ≤ (2*A+5)*K := by
  dsimp
  have h := Nat.ceil_lt_add_one (show 0 ≤ 2*(A*K) by positivity)
  exact ⟨Nat.le_ceil _,by linarith only [h,hK]⟩

end Lorentz.RectangleElongation
