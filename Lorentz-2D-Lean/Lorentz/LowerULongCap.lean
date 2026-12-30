module

public import Lorentz.LowerUTemplate
public import Lorentz.LongCountCover
public import Lorentz.RegularSeed

@[expose] public section

namespace Lorentz.Geometry

open MeasureTheory Lorentz.LocalCounts Lorentz.CenteredMean Lorentz.ForwardPacking

private theorem dart_tail_square_succ_of_head {d : Dart} {center : Vertex} {r : ℕ}
    (h : d.head ∈ square center r) : d.tail ∈ square center (r+1) := by
  rcases d with ⟨⟨x,y⟩,k⟩
  cases k <;> simp [Dart.head, Direction.step] at h ⊢ <;> omega

private theorem square_sub_center (c w : Vertex) (r : ℕ) :
    w - c ∈ square 0 r ↔ w ∈ square c r := by
  simp only [mem_square, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add]
  omega

private theorem square_add_center (c w v : Vertex) (r : ℕ) :
    w - c ∈ square v r ↔ w ∈ square (v+c) r := by
  simp only [mem_square, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  omega

/-- Local dyadic boxes cover long terminal paths before any comparison
between packing scales is applied. -/
theorem mean_longCount_le_dyadic_cover_local (q : ℝ) (hq : 0 < q ∧ q < 1)
    (w D : ℕ) (hD : 0 < D)
    (inside : Finset Vertex) (center : Vertex) (region : Set Point)
    (hinside : inside ⊆ square center (8 * (2^w * D))) :
    (∫ ω, (longCount inside region (4 * (2 : ℝ)^w) ω : ℝ) ∂iidLaw q hq) ≤
      (Fintype.card (DyadicGrid D) : ℝ) * κ q hq w := by
  classical
  let r : ℕ := 2^w
  have hr : 0 < r := by positivity
  let c (j : DyadicGrid D) := dyadicCenter r D j + center
  have hnear (a : CutStub inside) : ∃ j : DyadicGrid D, a.dart.tail ∈ square (c j) r := by
    have hi := dart_tail_square_succ_of_head (hinside a.head_inside)
    have hi' := (square_sub_center _ _ _).mpr hi
    obtain ⟨j,hj⟩ := dyadic_grid_covers r D hr hD hi'
    exact ⟨j,(square_add_center _ _ _ _).mp hj⟩
  choose home hhome using hnear
  let P (j : DyadicGrid D) (ω : Config) : ℝ := packingNumber ω
    (square (c j) (r+r+1)) (squarePoints (c j) (r+r)) r
  have hP (j : DyadicGrid D) : Integrable (P j) (iidLaw q hq) := integrable_squarePacking _ _ _ _
  have hN : Integrable (fun ω ↦ (longCount inside region (4 * (2 : ℝ)^w) ω : ℝ)) (iidLaw q hq) :=
    integrable_longCount_comp _ _ _ _ Nat.cast
  have hrR : (r : ℝ) = (2 : ℝ)^w := by exact_mod_cast (show r = (2 : ℕ)^w from rfl)
  have hPmean (j : DyadicGrid D) : (∫ ω, P j ω ∂iidLaw q hq) ≤ κ q hq w := by
    change (∫ ω, (packingNumber ω (square (c j) (r+r+1)) (squarePoints (c j) (r+r)) r : ℝ) ∂iidLaw q hq) ≤ _
    rw [← two_mul r, hrR]
    exact mean_smallPacking_le_kappa q hq w (c j)
  have hcover (ω : Config) : (longCount inside region (4 * (2 : ℝ)^w) ω : ℝ) ≤ ∑ j, P j ω := by
    have h := longCount_le_packingCover inside region ω (Finset.univ : Finset (DyadicGrid D)) home c r r hr
      (fun _ ↦ Finset.mem_univ _) hhome
    rw [← hrR]
    simpa only [P, Nat.cast_sum] using (Nat.cast_le (α := ℝ)).2 h
  calc
    _ ≤ ∫ ω, ∑ j, P j ω ∂iidLaw q hq := integral_mono hN (integrable_finsetSum _ (fun j _ ↦ hP j)) hcover
    _ = ∑ j, ∫ ω, P j ω ∂iidLaw q hq := integral_finsetSum _ (fun j _ ↦ hP j)
    _ ≤ _ := by
      simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ
        (fun j ↦ ∫ ω, P j ω ∂iidLaw q hq) _ (fun j _ ↦ hPmean j)


/-- Bounded-diameter windows have the upper long-count mean required by
route concatenation at an exponent-one regular scale. -/
theorem mean_longCount_le_dyadic_cover (q : ℝ) (hq : 0 < q ∧ q < 1)
    (u w D : ℕ) (hwu : w ≤ u) (hD : 0 < D) (hreg : RegularOne (κ q hq) u)
    (inside : Finset Vertex) (center : Vertex) (region : Set Point)
    (hinside : inside ⊆ square center (8 * (2^w * D))) :
    (∫ ω, (longCount inside region (4 * (2 : ℝ)^w) ω : ℝ) ∂iidLaw q hq) ≤
      (Fintype.card (DyadicGrid D) : ℝ) * ((2 : ℝ)^(u-w) * κ q hq u) := by
  have hκ : κ q hq w ≤ (2 : ℝ)^(u-w) * κ q hq u := by
    have hu := hreg w hwu
    have hpow : (2 : ℝ)^w * 2^(u-w) = 2^u := by rw [← pow_add,Nat.add_sub_of_le hwu]
    rw [← hpow,mul_assoc] at hu
    exact (mul_le_mul_iff_right₀ (show (0 : ℝ) < 2^w by positivity)).mp hu
  exact (mean_longCount_le_dyadic_cover_local q hq w D hD inside center region hinside).trans
    (mul_le_mul_of_nonneg_left hκ (by positivity))

/-- The nominal U-tube cost at any dyadic mesh, including the smaller
meshes used for nominated arm losses and collisions. -/
theorem lowerUCut_mean_longCount_le_local (q : ℝ) (hq : 0 < q ∧ q < 1)
    (w : ℕ) (x y : ℤ) :
    let m : ℕ := 4 * 2^w
    (∫ ω, (longCount (lowerUCut x y m) Set.univ (m : ℝ) ω : ℝ) ∂iidLaw q hq) ≤
      (Fintype.card (DyadicGrid 64) : ℝ) * κ q hq w := by
  intro m
  have hp : (0 : ℤ) < m := by dsimp [m]; positivity
  have hbox : lowerUCut x y m ⊆ square (x,y) (8 * (2^w * 64)) := by
    intro z hz
    have hrad : ((8*(2^w*64) : ℕ) : ℤ) = 128*(m:ℤ) := by push_cast; dsimp [m]; ring
    simp only [mem_square,hrad]
    simp [lowerUCut,lowerULeft,lowerUCenter,lowerURight] at hz
    omega
  have hm : (m : ℝ) = 4*(2 : ℝ)^w := by dsimp [m]; push_cast; ring
  rw [hm]
  exact mean_longCount_le_dyadic_cover_local q hq w 64 (by decide) (lowerUCut x y m) (x,y) Set.univ hbox

/-- The actual common U-cut at its backward mesh satisfies a uniform
mean loss cap proportional to the regular packing mean. -/
theorem lowerUCut_mean_longCount_le (q : ℝ) (hq : 0 < q ∧ q < 1) (u : ℕ) (hu : 17 ≤ u)
    (hreg : RegularOne (κ q hq) u) (x y : ℤ) :
    let m : ℕ := 2^(u-15)
    (∫ ω, (longCount (lowerUCut x y m) Set.univ (m : ℝ) ω : ℝ) ∂iidLaw q hq) ≤
      ((Fintype.card (DyadicGrid 64) : ℝ) * 131072) * κ q hq u := by
  let w := u-17
  let m : ℕ := 2^(u-15)
  have hm : m = 4 * 2^w := by
    change 2^(u-15) = _
    rw [show u-15 = 2+w by dsimp [w]; omega, pow_add]
    rfl
  have hp : 0 < m := by dsimp [m]; positivity
  have hmp : (0 : ℤ) < m := by exact_mod_cast hp
  have hbox : lowerUCut x y m ⊆ square (x,y) (8 * (2^w * 64)) := by
    intro z hz
    have hrad : ((8*(2^w*64) : ℕ) : ℤ) = 128*(m:ℤ) := by
      exact_mod_cast (show (8*(2^w*64) : ℕ) = 128*m by rw [hm]; ring)
    simp only [mem_square, hrad]
    simp [lowerUCut, lowerULeft, lowerUCenter, lowerURight] at hz
    omega
  have h := mean_longCount_le_dyadic_cover q hq u w 64 (by dsimp [w]; omega) (by decide)
    hreg (lowerUCut x y m) (x,y) Set.univ hbox
  have hc : (m : ℝ) = 4 * (2 : ℝ)^w := by exact_mod_cast hm
  have hd : u-w = 17 := by dsimp [w]; omega
  rw [hd] at h
  rw [show (2 : ℝ)^17 = 131072 by norm_num] at h
  change (∫ ω, (longCount (lowerUCut x y m) Set.univ (m : ℝ) ω : ℝ) ∂iidLaw q hq) ≤ _
  rw [hc]
  calc
    _ ≤ _ := h
    _ = _ := by ring

end Lorentz.Geometry
