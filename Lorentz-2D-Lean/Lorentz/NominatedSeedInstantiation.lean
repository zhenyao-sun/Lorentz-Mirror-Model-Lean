module

public import Lorentz.NominatedSeedProbability
public import Lorentz.NominationInitialArms
public import Lorentz.NomineeFirstLoss
public import Lorentz.LowerULongCap

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Exposure Geometry MeasureTheory
open scoped Classical
open Surgery

/-- The tile of side twice the integer half-width, with all four
boundary lines shifted off the lattice sites. -/
noncomputable def centredNominationSquare (a : Vertex) (r : ℕ) (hr : 0 < r) :
    NominationSquare where
  rectangle := {
    left := halfIntegerCut .horizontal (a.1 - (r : ℤ))
    right := halfIntegerCut .horizontal (a.1 + (r : ℤ))
    bottom := halfIntegerCut .vertical (a.2 - (r : ℤ))
    top := halfIntegerCut .vertical (a.2 + (r : ℤ))
    left_axis := rfl
    right_axis := rfl
    bottom_axis := rfl
    top_axis := rfl
    horizontal_order := by
      dsimp [halfIntegerCut]
      push_cast
      linarith [show (0 : ℝ) < r by exact_mod_cast hr]
    vertical_order := by
      dsimp [halfIntegerCut]
      push_cast
      linarith [show (0 : ℝ) < r by exact_mod_cast hr] }
  size := 2 * r
  size_pos := by positivity
  width := by dsimp [halfIntegerCut]; push_cast; ring
  height := by dsimp [halfIntegerCut]; push_cast; ring

theorem centredNominationSquare_vertices_subset (a : Vertex) (r : ℕ) (hr : 0 < r) :
    (centredNominationSquare a r hr).rectangle.vertices ⊆ square a r := by
  intro x hx
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := ((centredNominationSquare a r hr).rectangle.mem_vertices x).mp hx
  change ((a.1 - (r : ℤ) : ℤ) : ℝ) + 1 / 2 < x.1 at h₁
  change (x.1 : ℝ) < ((a.1 + (r : ℤ) : ℤ) : ℝ) + 1 / 2 at h₂
  change ((a.2 - (r : ℤ) : ℤ) : ℝ) + 1 / 2 < x.2 at h₃
  change (x.2 : ℝ) < ((a.2 + (r : ℤ) : ℤ) : ℝ) + 1 / 2 at h₄
  refine (mem_square _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show ((a.1 - (r : ℤ) : ℤ) : ℝ) ≤ x.1 by linarith)
  · apply Int.le_of_lt_add_one
    exact_mod_cast (show (x.1 : ℝ) < ((a.1 + (r : ℤ) : ℤ) : ℝ) + 1 by linarith)
  · exact_mod_cast (show ((a.2 - (r : ℤ) : ℤ) : ℝ) ≤ x.2 by linarith)
  · apply Int.le_of_lt_add_one
    exact_mod_cast (show (x.2 : ℝ) < ((a.2 + (r : ℤ) : ℤ) : ℝ) + 1 by linarith)

/-- The exact seed cut has radius (2^{12} d). Every nominee in its
tile can test for blank returns out to the smaller radius (2^{10} d)
by reading only this seed cut. -/
theorem nominated_seed_inner_square_subset {a x : Vertex} {b : ℕ}
    (hx : x ∈ square a (2 ^ b)) :
    square x (2 ^ (b + 10)) ⊆ square a (2 ^ (b + 12)) := by
  intro y hy
  have he (j : ℕ) : ((2 ^ (b + j) : ℕ) : ℤ) = ((2 ^ b : ℕ) : ℤ) * (2 ^ j : ℤ) := by
    push_cast
    rw [pow_add]
  have hp : (0 : ℤ) ≤ ((2 ^ b : ℕ) : ℤ) := by positivity
  rw [mem_square] at hx hy ⊢
  rw [he 10] at hy
  rw [he 12]
  norm_num at hy ⊢
  push_cast at hx hy ⊢
  omega

/-- The actual axial seed crossings contribute a quadratic number of
legal nominees with no blank return at radius (2^{10} d). -/
theorem nominated_seed_choices_of_axial_crossings
    (Q : NominationSquare) (a : Vertex) (b cap : ℕ) (ω : Config)
    (hsize : 1 < Q.size) (hcap : Q.longCount ω ≤ 2 * cap)
    (hTile : Q.rectangle.vertices ⊆ square a (2 ^ b))
    (H V : Finset (CutStub (square a (2 ^ (b + 12)))))
    (hH : ∀ u ∈ H, Q.outerCentered .horizontal u ω)
    (hV : ∀ v ∈ V, Q.outerCentered .vertical v ω)
    (hHH : ∀ u ∈ H, ∀ v ∈ H, u ≠ v →
      Disjoint (TraceSegment.support (u.trace ω)) (TraceSegment.support (v.trace ω)))
    (hVV : ∀ u ∈ V, ∀ v ∈ V, u ≠ v →
      Disjoint (TraceSegment.support (u.trace ω)) (TraceSegment.support (v.trace ω)))
    (hHV : ∀ u ∈ H, ∀ v ∈ V,
      Disjoint (TraceSegment.support (u.trace ω)) (TraceSegment.support (v.trace ω))) :
    H.card * V.card ≤ ((Q.choices cap ω).filter fun x ↦ ¬ blankReturn ω x (b + 10)).card := by
  classical
  have hOuter : Q.rectangle.vertices ⊆ square a (2 ^ (b + 12)) :=
    hTile.trans (square_mono a (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)))
  obtain ⟨choices, hc, hcard, harms⟩ := Q.initialArm_choices_card_le ω cap hcap hsize
    hOuter H V hH hV hHH hVV hHV
  refine hcard.trans (Finset.card_le_card ?_)
  intro x hx
  have h := hc hx
  have hSite := hTile ((Q.mem_choices cap ω x).mp h).1
  obtain ⟨hOut, hArm⟩ := harms x hx
  refine Finset.mem_filter.mpr ⟨h, fun hReturn ↦ ?_⟩
  exact (fourBlankArms_iff_no_returnWithin ω x hOut).mp hArm
    (hReturn.mono (fun _ hv ↦ nominated_seed_inner_square_subset hSite hv) (fun _ htrue ↦ htrue))

/-- All physical bonds incident to a selected central nominee have
both endpoints inside its tile. -/
theorem nominatedChoice_dart_head_mem (Q : NominationSquare) (cap : ℕ) (ω : Config)
    (hSize : 4 ≤ Q.size) (d : Dart) (hChoice : Q.isChoice cap ω d.tail) :
    d.head ∈ Q.rectangle.vertices := by
  have h := hChoice.2.1
  rw [Prod.dist_eq] at h
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  rw [Real.dist_eq] at h₁ h₂
  obtain ⟨h₁l,h₁u⟩ := abs_le.mp h₁
  obtain ⟨h₂l,h₂u⟩ := abs_le.mp h₂
  have hh : ((d.head.1 : ℝ) - d.tail.1 ≤ 1 ∧ (d.tail.1 : ℝ) - d.head.1 ≤ 1) ∧
      ((d.head.2 : ℝ) - d.tail.2 ≤ 1 ∧ (d.tail.2 : ℝ) - d.head.2 ≤ 1) := by
    rcases d with ⟨⟨x,y⟩,e⟩
    cases e <;> simp [Dart.head, Direction.step]
  rw [Q.rectangle.mem_vertices]
  change (Q.rectangle.left.level < (d.head.1 : ℝ) ∧
      (d.head.1 : ℝ) < Q.rectangle.right.level) ∧
    (Q.rectangle.bottom.level < (d.head.2 : ℝ) ∧ (d.head.2 : ℝ) < Q.rectangle.top.level)
  change -(Q.size / 20) ≤ (Q.rectangle.left.level + Q.rectangle.right.level) / 2 -
    (d.tail.1 : ℝ) at h₁l
  change (Q.rectangle.left.level + Q.rectangle.right.level) / 2 -
    (d.tail.1 : ℝ) ≤ Q.size / 20 at h₁u
  change -(Q.size / 20) ≤ (Q.rectangle.bottom.level + Q.rectangle.top.level) / 2 -
    (d.tail.2 : ℝ) at h₂l
  change (Q.rectangle.bottom.level + Q.rectangle.top.level) / 2 -
    (d.tail.2 : ℝ) ≤ Q.size / 20 at h₂u
  exact ⟨⟨by linarith [Q.width, hh.1.2], by linarith [Q.width, hh.1.1]⟩,
    by linarith [Q.height, hh.2.2], by linarith [Q.height, hh.2.1]⟩

/-- The actual nomination-tile cap has a uniform iid first moment at
the tile scale, by the checked backward comparison. -/
theorem centredNominationSquare_longCount_mean (q : ℝ) (hq : 0 < q ∧ q < 1)
    (B : ℝ) (hBack : BackwardPackingBound q hq B) (a : Vertex) (b : ℕ) (hb : 4 ≤ b) :
    let Q := centredNominationSquare a (2 ^ (b - 1)) (by positivity)
    (∫ ω, (Q.longCount ω : ℝ) ∂iidLaw q hq) ≤
      (2 * (Fintype.card (ForwardPacking.DyadicGrid 1) : ℝ) * (16 * B)) * κ q hq b := by
  intro Q
  let w := b - 4
  have hP : (8 : ℕ) * (2 ^ w * 1) = 2 ^ (b - 1) := by
    rw [mul_one, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]
    congr 1
    dsimp [w]
    omega
  have hTile : Q.rectangle.vertices ⊆ square a (8 * (2 ^ w * 1)) := by
    rw [hP]
    exact centredNominationSquare_vertices_subset a _ _
  have hS : Q.size / 4 = 4 * (2 : ℝ)^w := by
    change 2 * ((2 ^ (b - 1) : ℕ) : ℝ) / 4 = 4 * (2 : ℝ)^w
    push_cast
    rw [show b - 1 = w + 3 by dsimp [w]; omega, pow_add]
    ring
  have he (ω : Config) : Q.longCount ω = 2 * LocalCounts.longCount Q.rectangle.vertices
      Q.closedRegion (4 * (2 : ℝ)^w) ω := by
    change LocalCounts.orientedWindowCount Q.rectangle.vertices
      (LocalCounts.spanTest Q.closedRegion (Q.size / 4)) ω = _
    rw [hS, LocalCounts.orientedLongCount_eq]
  simp_rw [he, Nat.cast_mul, Nat.cast_ofNat, integral_const_mul]
  have hp := mean_longCount_le_dyadic_cover_local q hq w 1 (by decide)
    Q.rectangle.vertices a Q.closedRegion hTile
  have hbComp := hBack w b (by dsimp [w]; omega)
  rw [show b - w = 4 by dsimp [w]; omega] at hbComp
  norm_num at hbComp
  exact (mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left hbComp (by positivity)))
    (by norm_num)).trans_eq (by ring)

end Lorentz.ArmCollisionSums
