module

public import Lorentz.RouteChainAssembly

@[expose] public section

namespace Lorentz.Geometry

/-- The seven rectangles of the normalized entrance route, in traversal
order. Outside their overlaps the rectangles have disjoint supports. -/
def entranceBand (g : ℝ) (i : ℕ) (p : Point) : Prop :=
  match i with
  | 0 => |p.1 - (g - 0.02)| ≤ 0.0002 ∧ 0.621 ≤ p.2 ∧ p.2 ≤ 1.004
  | 1 => -0.629 ≤ p.1 ∧ p.1 ≤ g - 0.016 ∧ |p.2 - 0.625| ≤ 0.0002
  | 2 => |p.1 + 0.625| ≤ 0.0002 ∧ -0.629 ≤ p.2 ∧ p.2 ≤ 0.629
  | 3 => -0.629 ≤ p.1 ∧ p.1 ≤ 0.629 ∧ |p.2 + 0.625| ≤ 0.0002
  | 4 => |p.1 - 0.625| ≤ 0.0002 ∧ -0.629 ≤ p.2 ∧ p.2 ≤ 0.629
  | 5 => g + 0.016 ≤ p.1 ∧ p.1 ≤ 0.629 ∧ |p.2 - 0.625| ≤ 0.0002
  | 6 => |p.1 - (g + 0.02)| ≤ 0.0002 ∧ 0.621 ≤ p.2 ∧ p.2 ≤ 1.004
  | _ => False

/-- Minimum longitudinal extension for each initial port. The top port
requires the exterior endpoint of the boundary bond. -/
def entranceNear (g : ℝ) (i : ℕ) (p : Point) : Prop :=
  match i with
  | 0 => 1 ≤ p.2
  | 1 => g - 0.018 ≤ p.1
  | 2 => 0.627 ≤ p.2
  | 3 => p.1 ≤ -0.627
  | 4 => p.2 ≤ -0.627
  | 5 => 0.627 ≤ p.1
  | 6 => p.2 ≤ 0.623
  | _ => False

/-- Minimum longitudinal extension for each final port. Together the two
cut lines on each leg leave room to intersect the adjacent skinny strip. -/
def entranceFar (g : ℝ) (i : ℕ) (p : Point) : Prop :=
  match i with
  | 0 => p.2 ≤ 0.623
  | 1 => p.1 ≤ -0.627
  | 2 => p.2 ≤ -0.627
  | 3 => 0.627 ≤ p.1
  | 4 => 0.627 ≤ p.2
  | 5 => p.1 ≤ g + 0.018
  | 6 => 1 ≤ p.2
  | _ => False

/-- Real coordinate of progress toward the end of a route leg. -/
def entranceLong (i : ℕ) (p : Point) : ℝ :=
  match i with
  | 0 | 2 => -p.2
  | 1 | 5 => -p.1
  | 3 => p.1
  | _ => p.2

/-- Real coordinate of progress through the next, perpendicular leg. -/
def entranceNext (i : ℕ) (p : Point) : ℝ := entranceLong (i + 1) p

noncomputable def entranceFrame (i : ℕ) (N : C(Point, Point)) : C(Point, ℂ) where
  toFun p := ⟨entranceLong i (N p), entranceNext i (N p)⟩
  continuous_toFun := by
    have h (j : ℕ) : Continuous (entranceLong j) := by
      unfold entranceLong
      split <;> fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((h i).comp N.continuous).prodMk ((h (i + 1)).comp N.continuous))

theorem entranceFrame_injective (i : ℕ) (hi : i < 6) (N : C(Point, Point))
    (hN : Function.Injective N) : Function.Injective (entranceFrame i N) := by
  intro p q h
  have hx := congrArg Complex.re h
  have hy := congrArg Complex.im h
  change entranceLong i (N p) = entranceLong i (N q) at hx
  change entranceNext i (N p) = entranceNext i (N q) at hy
  apply hN
  apply Prod.ext
  all_goals interval_cases i <;> simp [entranceNext, entranceLong] at hx hy <;> assumption

theorem entranceBand_separate (g : ℝ) (hg : |g| ≤ 0.4) (i j : ℕ)
    (hij : i + 1 < j) (hj : j ≤ 6) : Disjoint {p | entranceBand g i p} {p | entranceBand g j p} := by
  have hg' := abs_le.mp hg
  apply Set.disjoint_left.mpr
  intro p h₁ h₂
  have hi : i < 5 := by omega
  interval_cases i <;> interval_cases j <;>
    simp only [Set.mem_ofPred_eq, entranceBand, abs_le, and_assoc] at h₁ h₂ <;>
    rcases h₁ with ⟨a₁, a₂, a₃, a₄⟩ <;> rcases h₂ with ⟨b₁, b₂, b₃, b₄⟩ <;> linarith

theorem entranceBand_afterJoint (g : ℝ) (hg : |g| ≤ 0.4) (i : ℕ) (hi : 0 < i) (hi' : i < 6)
    (x p : Point) (hx : entranceBand g (i - 1) x) (hp : entranceBand g (i + 1) p) :
    entranceLong i x ≤ entranceLong i p := by
  have hg' := abs_le.mp hg
  interval_cases i <;> norm_num [entranceBand, entranceLong, abs_le, and_assoc] at hx hp ⊢ <;>
    rcases hx with ⟨a₁, a₂, a₃, a₄⟩ <;> rcases hp with ⟨b₁, b₂, b₃, b₄⟩ <;> linarith

theorem entranceBand_far (g : ℝ) (i : ℕ) (hi : i < 6) (x p : Point)
    (hx : entranceFar g i x) (hp : entranceBand g (i + 1) p) : entranceLong i p ≤ entranceLong i x := by
  interval_cases i <;> norm_num [entranceFar, entranceBand, entranceLong, abs_le, and_assoc] at hx hp ⊢ <;>
    rcases hp with ⟨b₁, b₂, b₃, b₄⟩ <;> linarith

theorem entranceBand_transverse (g : ℝ) (hg : |g| ≤ 0.4) (i : ℕ) (hi : i < 6) (x y p : Point)
    (hx : entranceNear g (i + 1) x) (hy : entranceFar g (i + 1) y) (hp : entranceBand g i p) :
    entranceNext i x < entranceNext i p ∧ entranceNext i p < entranceNext i y := by
  have hg' := abs_le.mp hg
  interval_cases i <;> norm_num [entranceNear, entranceFar, entranceBand, entranceNext, entranceLong, abs_le, and_assoc]
    at hx hy hp ⊢ <;> rcases hp with ⟨b₁, b₂, b₃, b₄⟩ <;> constructor <;> linarith

/-- A near port lies outside every other strip, including the overlapping
neighbor. It remains a boundary stub when the seven cuts are united. -/
theorem entranceNear_excludes_band (g : ℝ) (hg : |g| ≤ 0.4) (i j : ℕ)
    (hi : i ≤ 6) (hj : j ≤ 6) (hne : i ≠ j) (x : Point)
    (hx : entranceBand g i x) (hn : entranceNear g i x) : ¬ entranceBand g j x := by
  have hg' := abs_le.mp hg
  intro h
  interval_cases i <;> interval_cases j <;>
    try contradiction
  all_goals
    norm_num [entranceBand, entranceNear, abs_le, and_assoc] at hx hn h ⊢ <;>
    rcases hx with ⟨a₁, a₂, a₃, a₄⟩ <;> rcases h with ⟨b₁, b₂, b₃, b₄⟩ <;> linarith

/-- The exit port also survives passage from a single box to the union cut. -/
theorem entranceFar_excludes_band (g : ℝ) (hg : |g| ≤ 0.4) (i j : ℕ)
    (hi : i ≤ 6) (hj : j ≤ 6) (hne : i ≠ j) (x : Point)
    (hx : entranceBand g i x) (hf : entranceFar g i x) : ¬ entranceBand g j x := by
  have hg' := abs_le.mp hg
  intro h
  interval_cases i <;> interval_cases j <;>
    try contradiction
  all_goals
    norm_num [entranceBand, entranceFar, abs_le, and_assoc] at hx hf h ⊢ <;>
    rcases hx with ⟨a₁, a₂, a₃, a₄⟩ <;> rcases h with ⟨b₁, b₂, b₃, b₄⟩ <;> linarith

theorem entranceNear_excludes_far (g : ℝ) (hg : |g| ≤ 0.4) (i : ℕ) (hi : i ≤ 6) (x : Point)
    (hn : entranceNear g i x) : ¬ entranceFar g i x := by
  have hg' := abs_le.mp hg
  intro h
  interval_cases i <;> norm_num [entranceNear, entranceFar] at hn h <;> linarith

/-- The fresh leftover start is separated from the end of the preceding
leg in that preceding leg's longitudinal coordinate. The six leftovers
therefore meet the same strictly positive physical cap threshold. -/
theorem entranceBand_leftover_span (g : ℝ) (i : ℕ) (hi : i < 6) (x y : Point)
    (hx : entranceBand g (i + 1) x) (hy : entranceFar g i y) :
    0.001 ≤ entranceLong i y - entranceLong i x := by
  interval_cases i <;> norm_num [entranceBand, entranceFar, entranceLong, abs_le, and_assoc] at hx hy ⊢ <;>
    rcases hx with ⟨a₁, a₂, a₃, a₄⟩ <;> linarith

/-- The exact seven-leg geometric joins. The normalizing map may encode an
entrance cell or any translated rooted window. -/
noncomputable def entranceChainLayout {inside : Finset Vertex} (g : ℝ) (hg : |g| ≤ 0.4)
    (N : C(Point, Point)) (hN : Function.Injective N)
    (start : ℕ → CutStub inside) (last : ℕ → Dart)
    (hnear : ∀ i ≤ 6, entranceNear g i (N (start i).dart.tail.toPoint))
    (hfar : ∀ i ≤ 6, entranceFar g i (N (last i).head.toPoint)) : RouteChainLayout 6 start last where
  band i := {p | entranceBand g i (N p)}
  frame i := entranceFrame i N
  frame_injective i hi := entranceFrame_injective i hi N hN
  separate i j hij hj := Set.disjoint_left.mpr fun _ hp hq ↦
    Set.disjoint_left.mp (entranceBand_separate g hg i j hij hj) hp hq
  initial p hp := by
    have hs := hnear 0 (by decide)
    change 1 ≤ (N (start 0).dart.tail.toPoint).2 at hs
    change -(N (start 0).dart.tail.toPoint).2 ≤ -(N p).2
    change -0.629 ≤ (N p).1 ∧ (N p).1 ≤ g - 0.016 ∧ |(N p).2 - 0.625| ≤ 0.0002 at hp
    linarith [(abs_le.mp hp.2.2).2, hs]
  afterJoint i hi hi' x hx p hp := entranceBand_afterJoint g hg i hi hi' (N x) (N p) hx.1 hp
  far i hi p hp := entranceBand_far g i hi _ _ (hfar i (by omega)) hp
  transverse i hi p hp := entranceBand_transverse g hg i hi _ _ _ (hnear _ (by omega)) (hfar _ (by omega)) hp

end Lorentz.Geometry
