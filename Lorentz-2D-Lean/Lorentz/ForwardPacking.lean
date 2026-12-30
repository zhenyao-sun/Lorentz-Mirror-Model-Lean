module

public import Lorentz.ForwardPacking.Orientation
public import Lorentz.CenteredMean
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.ForwardPacking

open MeasureTheory Lorentz.Geometry Lorentz.CenteredMean Lorentz.LocalCounts

/-- A square grid with spacing (r) for the vertex window at span (rD). -/
abbrev DyadicGrid (D : ℕ) := Fin (19 * D) × Fin (19 * D)

def dyadicCenter (r D : ℕ) (j : DyadicGrid D) : Vertex :=
  ((↑j.1.val - (8 * (D : ℤ) + 1)) * r, (↑j.2.val - (8 * (D : ℤ) + 1)) * r)

private theorem dyadic_grid_coordinate (r D : ℕ) (hr : 0 < r) (hD : 0 < D) (x : ℤ)
    (hlo : -(8 * ((r : ℤ) * D) + 1) ≤ x) (hhi : x ≤ 8 * ((r : ℤ) * D) + 1) :
    ∃ j : Fin (19 * D), (↑j.val - (8 * (D : ℤ) + 1)) * r - r ≤ x ∧
      x ≤ (↑j.val - (8 * (D : ℤ) + 1)) * r + r := by
  have hr₀ : 0 < (r : ℤ) := by exact_mod_cast hr
  have hD₀ : 0 < (D : ℤ) := by exact_mod_cast hD
  let a : ℤ := 8 * (D : ℤ) + 1
  have hl : -a ≤ x / (r : ℤ) := Int.le_ediv_of_mul_le hr₀ (by dsimp [a]; nlinarith)
  have hu : x / (r : ℤ) ≤ a := Int.ediv_le_of_le_mul hr₀ (by dsimp [a]; nlinarith)
  let j := (x / (r : ℤ) + a).toNat
  have hj : (j : ℤ) = x / (r : ℤ) + a := Int.toNat_of_nonneg (by omega)
  have hfit : j < 19 * D := by
    apply Int.ofNat_lt.mp
    push_cast
    dsimp [a] at hu hj
    omega
  refine ⟨⟨j, hfit⟩, ?_⟩
  change ((j : ℤ) - a) * r - r ≤ x ∧ x ≤ ((j : ℤ) - a) * r + r
  rw [hj, add_sub_cancel_right, Int.mul_comm (x / (r : ℤ))]
  have he := Int.mul_ediv_add_emod x (r : ℤ)
  have hlr := Int.emod_nonneg x hr₀.ne'
  have hur := Int.emod_lt_of_pos x hr₀
  omega

theorem dyadic_grid_covers (r D : ℕ) (hr : 0 < r) (hD : 0 < D) {w : Vertex}
    (hw : w ∈ square 0 (8 * (r * D) + 1)) : ∃ j, w ∈ square (dyadicCenter r D j) r := by
  have h := (mem_square 0 w _).mp hw
  change 0 - ↑(8 * (r * D) + 1) ≤ w.1 ∧ w.1 ≤ 0 + ↑(8 * (r * D) + 1) ∧
    0 - ↑(8 * (r * D) + 1) ≤ w.2 ∧ w.2 ≤ 0 + ↑(8 * (r * D) + 1) at h
  push_cast at h
  obtain ⟨i, hi₀, hi₁⟩ := dyadic_grid_coordinate r D hr hD w.1
    (by simpa using h.1) (by simpa using h.2.1)
  obtain ⟨j, hj₀, hj₁⟩ := dyadic_grid_coordinate r D hr hD w.2
    (by simpa using h.2.2.1) (by simpa using h.2.2.2)
  exact ⟨(i, j), (mem_square _ _ _).mpr ⟨hi₀, hi₁, hj₀, hj₁⟩⟩

private theorem tail_mem_of_support {vertices : Finset Vertex} {path trace : List Dart}
    (hsub : TraceSegment.support path ⊆ TraceSegment.support trace)
    (hwin : ∀ d ∈ trace, d ∈ windowDarts vertices) {e : Dart} (he : e ∈ path) :
    e.tail ∈ vertices := by
  have hb := hsub (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩))
  simp only [TraceSegment.support, List.mem_toFinset, List.mem_map] at hb
  obtain ⟨d, hd, heq⟩ := hb
  obtain ⟨htail, hhead⟩ := (mem_windowDarts _ _).mp (hwin d hd)
  rcases (Dart.bond_eq_iff e d).mp heq.symm with rfl | hor
  · exact htail
  · rw [hor]
    exact hhead

/-- Every member of a maximizing packing at the larger scale contributes
(2^{v-u-1}) disjoint depth pieces to a grid of smaller windows. -/
theorem scalePacking_mul_le_sum (ω : Config) {u v : ℕ} (huv : u < v) :
    scalePacking ω v * 2 ^ (v - u - 1) ≤ ∑ j : DyadicGrid (2 ^ (v - u)),
      packingNumber ω (square (dyadicCenter (2 ^ u) (2 ^ (v - u)) j) (2 * 2 ^ u + 1))
        (squarePoints (dyadicCenter (2 ^ u) (2 ^ (v - u)) j) (2 * 2 ^ u)) (2 ^ u) := by
  classical
  let r : ℕ := 2 ^ u
  let D : ℕ := 2 ^ (v - u)
  let k : ℕ := 2 ^ (v - u - 1)
  have hr : 0 < r := by positivity
  have hD : 0 < D := by positivity
  have hk : 0 < k := by positivity
  have hscale : r * D = 2 ^ v := by
    dsimp [r, D]
    rw [← pow_add, Nat.add_sub_of_le huv.le]
  have hdouble : 2 * k = D := by
    dsimp [k, D]
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ v - u)]
  have hspanNat : 2 * (k * r) = 2 ^ v := by
    rw [← mul_assoc, hdouble, mul_comm, hscale]
  have hspan : (k : ℝ) * r ≤ (2 : ℝ) ^ v / 2 := by
    have hc : 2 * ((k : ℝ) * r) = (2 : ℝ) ^ v := by exact_mod_cast hspanNat
    linarith
  let verts := square 0 (8 * 2 ^ v + 1)
  let region := squarePoints 0 (8 * 2 ^ v)
  obtain ⟨S, hS, hcard⟩ := exists_packingFamily_card ω verts region (2 ^ v)
  have witnesses (i : S) := hS.2 i i.property
  choose trace hwin hadm hs using witnesses
  have oriented (i : S) := exists_oriented_depth ω (hadm i) k r (by positivity) hspan
  choose path start axis hfirst hfollow hnd hsub hdepth using oriented
  have cover (i : S) (d : Dart) (hd : d ∈ path i) :
      ∃ j : DyadicGrid D, d.tail ∈ square (dyadicCenter r D j) r := by
    apply dyadic_grid_covers r D hr hD
    rw [hscale]
    exact tail_mem_of_support (hsub i) (hwin i) hd
  have hdis (i j : S) (hne : i ≠ j) :
      Disjoint (TraceSegment.support (path i)) (TraceSegment.support (path j)) := by
    apply Disjoint.mono (hsub i) (hsub j)
    rw [hs i, hs j]
    exact hS.1 i.property j.property (fun h => hne (Subtype.ext h))
  have hc := forwardPackingCover_of_depth ω (Finset.univ : Finset S)
    (Finset.univ : Finset (DyadicGrid D)) path start axis k r r hr (dyadicCenter r D)
    (fun i _ d hd => let ⟨j, hj⟩ := cover i d hd; ⟨j, Finset.mem_univ j, hj⟩)
    (fun i _ => hfirst i) (fun i _ => hfollow i) (fun i _ => hnd i)
    (fun i _ j _ => hdis i j) (fun i _ => hdepth i)
  change scalePacking ω v * k ≤ ∑ j : DyadicGrid D,
    packingNumber ω (square (dyadicCenter r D j) (2 * r + 1))
      (squarePoints (dyadicCenter r D j) (2 * r)) (2 ^ u)
  rw [Finset.card_univ, Fintype.card_coe, hcard, ← two_mul] at hc
  have hrCast : (r : ℝ) = (2 : ℝ) ^ u := by simp [r]
  rwa [hrCast] at hc

/-- The canonical dyadic packing means satisfy the forward comparison at every pair of scales. -/
theorem kappa_le_forward (q : ℝ) (hq : 0 < q ∧ q < 1) {u v : ℕ} (huv : u ≤ v) :
    κ q hq v ≤ 723 * (2 : ℝ) ^ (v - u) * κ q hq u := by
  classical
  have hκ := one_le_κ q hq u
  rcases huv.eq_or_lt with rfl | huv
  · simp only [Nat.sub_self, pow_zero, mul_one]
    linarith
  let D : ℕ := 2 ^ (v - u)
  let k : ℕ := 2 ^ (v - u - 1)
  have hD : 0 < (D : ℝ) := by positivity
  have hD₁ : 1 ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by dsimp [D]; exact Nat.one_le_pow _ _ (by decide))
  have hdoubleNat : 2 * k = D := by
    dsimp [k, D]
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ v - u)]
  have hdouble : 2 * (k : ℝ) = D := by exact_mod_cast hdoubleNat
  let r : ℕ := 2 ^ u
  let c := dyadicCenter r D
  let P (j : DyadicGrid D) (ω : Config) :=
    (packingNumber ω (square (c j) (2 * r + 1)) (squarePoints (c j) (2 * r)) (2 ^ u) : ℝ)
  let M := ∫ ω, (scalePacking ω v : ℝ) ∂iidLaw q hq
  have hmean : (k : ℝ) * M ≤ ∑ j, ∫ ω, P j ω ∂iidLaw q hq := by
    have h := mean_le_of_cover (iidLaw q hq) (fun ω => (k : ℝ) * (scalePacking ω v : ℝ))
      P 1 (fun _ => by positivity) (fun j => integrable_squarePacking _ (c j) (2 * r) (2 ^ u))
      (fun ω => by
        rw [one_mul, mul_comm (k : ℝ)]
        have hp := Nat.cast_le (α := ℝ) |>.mpr (scalePacking_mul_le_sum ω huv)
        push_cast only [Nat.cast_mul, Nat.cast_sum] at hp
        exact hp)
    rw [integral_const_mul, one_mul] at h
    exact h
  have hsum : (∑ j, ∫ ω, P j ω ∂iidLaw q hq) ≤ (19 * (D : ℝ)) ^ 2 * κ q hq u := calc
    _ ≤ ∑ _j : DyadicGrid D, κ q hq u := Finset.sum_le_sum fun j _ =>
      mean_smallPacking_le_kappa q hq u (c j)
    _ = _ := by simp [DyadicGrid, pow_two]
  have hM : M ≤ 722 * (D : ℝ) * κ q hq u := by
    apply (mul_le_mul_iff_right₀ hD).mp
    calc
      (D : ℝ) * M = 2 * ((k : ℝ) * M) := by rw [← hdouble]; ring
      _ ≤ 2 * ((19 * (D : ℝ)) ^ 2 * κ q hq u) :=
        mul_le_mul_of_nonneg_left (hmean.trans hsum) (by norm_num)
      _ = _ := by ring
  have hone : 1 ≤ (D : ℝ) * κ q hq u := by
    simpa using mul_le_mul hD₁ hκ (zero_le_one : (0 : ℝ) ≤ 1) hD.le
  have hcast : (D : ℝ) = (2 : ℝ) ^ (v - u) := by simp [D]
  rw [← hcast]
  change 1 + M ≤ _
  linarith [hone, hM]

end Lorentz.ForwardPacking
