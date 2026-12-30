module

public import Lorentz.EntranceRouteSplice
public import Lorentz.LowerUAxialTemplates

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery LocalCounts unitInterval

/-- Normalize a window centered at the specified lattice vertex, with real
radius measured to its boundary-bond midpoints. -/
noncomputable def entranceNormalizer (c : Vertex) (R : ℝ) : C(Point, Point) where
  toFun p := ((p.1 - c.1) / R, (p.2 - c.2) / R)
  continuous_toFun := by fun_prop

theorem entranceNormalizer_injective (c : Vertex) {R : ℝ} (hR : 0 < R) :
    Function.Injective (entranceNormalizer c R) := by
  intro p q he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change (p.1 - c.1) / R = (q.1 - c.1) / R at h₁
  change (p.2 - c.2) / R = (q.2 - c.2) / R at h₂
  apply Prod.ext
  · linarith only [(div_left_inj' hR.ne').mp h₁]
  · linarith only [(div_left_inj' hR.ne').mp h₂]

/-- Choose `.003` extensions. The `.001` distance to both required bounds
absorbs rounding and the full length of a lattice boundary bond. -/
def entranceCutLimits (g : ℝ) (j : Fin 7) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ![((g - 0.02 - 0.0002, g - 0.02 + 0.0002), (0.622, 1)),
    ((-0.628, g - 0.017), (0.6248, 0.6252)),
    ((-0.6252, -0.6248), (-0.628, 0.628)),
    ((-0.628, 0.628), (-0.6252, -0.6248)),
    ((0.6248, 0.6252), (-0.628, 0.628)),
    ((g + 0.017, 0.628), (0.6248, 0.6252)),
    ((g + 0.02 - 0.0002, g + 0.02 + 0.0002), (0.622, 1))] j

def entranceCutDirection (j : Fin 7) : Direction :=
  ![.south, .west, .south, .east, .north, .west, .north] j

noncomputable def entranceIntegerLimits (c : Vertex) (R g : ℝ) (j : Fin 7) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let B := entranceCutLimits g j
  ((⌈(c.1 : ℝ) + R * B.1.1⌉, ⌊(c.1 : ℝ) + R * B.1.2⌋),
    (⌈(c.2 : ℝ) + R * B.2.1⌉, ⌊(c.2 : ℝ) + R * B.2.2⌋))

noncomputable def entranceLegCut (c : Vertex) (R g : ℝ) (j : Fin 7) : Finset Vertex :=
  let B := entranceIntegerLimits c R g j
  latticeBox B.1.1 B.1.2 B.2.1 B.2.2

noncomputable def entranceLegTest (c : Vertex) (R g : ℝ) (j : Fin 7) : List Dart → Prop :=
  let B := entranceIntegerLimits c R g j
  axialBoxGateTest (entranceCutDirection j) B.1.1 B.1.2 B.2.1 B.2.2

private theorem normalized_ceil (c : ℤ) {R : ℝ} (hR : 0 < R) (a : ℝ) :
    a ≤ ((⌈(c : ℝ) + R * a⌉ : ℤ) - (c : ℝ)) / R ∧
    ((⌈(c : ℝ) + R * a⌉ : ℤ) - (c : ℝ)) / R ≤ a + 1 / R := by
  have h₁ := Int.le_ceil ((c : ℝ) + R * a)
  have h₂ := Int.ceil_lt_add_one ((c : ℝ) + R * a)
  constructor
  · apply (le_div_iff₀ hR).mpr
    linarith
  · apply (div_le_iff₀ hR).mpr
    rw [add_mul, div_mul_cancel₀ _ hR.ne']
    linarith

private theorem normalized_floor (c : ℤ) {R : ℝ} (hR : 0 < R) (a : ℝ) :
    a - 1 / R ≤ ((⌊(c : ℝ) + R * a⌋ : ℤ) - (c : ℝ)) / R ∧
    ((⌊(c : ℝ) + R * a⌋ : ℤ) - (c : ℝ)) / R ≤ a := by
  have h₁ := Int.floor_le ((c : ℝ) + R * a)
  have h₂ := Int.sub_one_lt_floor ((c : ℝ) + R * a)
  constructor
  · apply (le_div_iff₀ hR).mpr
    rw [sub_mul, div_mul_cancel₀ _ hR.ne']
    linarith
  · apply (div_le_iff₀ hR).mpr
    linarith

/-- Interval bounds at both ends of any axial gate crossing. The short
coordinate stays inside its closed integer bounds at the boundary bond. -/
theorem axialBox_crossing_vertices (dir : Direction) (a b c e : ℤ)
    (stub : CutStub (latticeBox a b c e)) (ω : Config)
    (h : axialBoxGateTest dir a b c e (stub.trace ω)) :
    ∃ last : Dart, (stub.trace ω).getLast? = some last ∧
      (match dir with
       | .east => stub.dart.tail.1 = a-1 ∧ last.head.1 = b+1 ∧
           c ≤ stub.dart.tail.2 ∧ stub.dart.tail.2 ≤ e ∧ c ≤ last.head.2 ∧ last.head.2 ≤ e
       | .north => stub.dart.tail.2 = c-1 ∧ last.head.2 = e+1 ∧
           a ≤ stub.dart.tail.1 ∧ stub.dart.tail.1 ≤ b ∧ a ≤ last.head.1 ∧ last.head.1 ≤ b
       | .west => stub.dart.tail.1 = b+1 ∧ last.head.1 = a-1 ∧
           c ≤ stub.dart.tail.2 ∧ stub.dart.tail.2 ≤ e ∧ c ≤ last.head.2 ∧ last.head.2 ≤ e
       | .south => stub.dart.tail.2 = e+1 ∧ last.head.2 = c-1 ∧
           a ≤ stub.dart.tail.1 ∧ stub.dart.tail.1 ≤ b ∧ a ≤ last.head.1 ∧ last.head.1 ≤ b) := by
  obtain ⟨first, last, hfirst, hlast, hentry, hexit⟩ := h
  have he : first = stub.dart := Option.some.inj (hfirst.symm.trans (terminal_head?_eq _ _))
  subst first
  have hb := stub.head_inside
  have hf : last.tail ∈ latticeBox a b c e := by
    have he := (reverseStub stub ω).head_inside
    rw [reverseStub_dart_of_last _ _ _ hlast, Dart.head_reverse] at he
    exact he
  rw [mem_latticeBox] at hb hf
  refine ⟨last, hlast, ?_⟩
  cases dir
  all_goals
    generalize hD : stub.dart = d at *
    rcases d with ⟨⟨dx,dy⟩,dd⟩
    rcases last with ⟨⟨lx,ly⟩,ld⟩
    cases dd <;> cases ld <;>
      simp [Dart.head, Direction.step, axialCoordinates, axialBoxLimits] at hb hf hentry hexit ⊢ <;> omega

private theorem entranceRec_band (g : ℝ) (j : Fin 7) (p : Point)
    (hx : let B := entranceCutLimits g j
      B.1.1 - (if (entranceCutDirection j = .east ∨ entranceCutDirection j = .west) then 0.001 else 0) ≤ p.1 ∧
      p.1 ≤ B.1.2 + (if (entranceCutDirection j = .east ∨ entranceCutDirection j = .west) then 0.001 else 0))
    (hy : let B := entranceCutLimits g j
      B.2.1 - (if (entranceCutDirection j = .north ∨ entranceCutDirection j = .south) then 0.001 else 0) ≤ p.2 ∧
      p.2 ≤ B.2.2 + (if (entranceCutDirection j = .north ∨ entranceCutDirection j = .south) then 0.001 else 0)) :
    entranceBand g j.val p := by
  fin_cases j <;> norm_num [entranceCutLimits, entranceCutDirection, entranceBand, abs_le, and_assoc] at hx hy ⊢ <;>
    rcases hx with ⟨hx₁, hx₂⟩ <;> rcases hy with ⟨hy₁, hy₂⟩ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Every vertex of an actual rounded leg cut lies inside the tube band. -/
theorem entranceLegCut_mem_band (c : Vertex) {R : ℝ} (hR : 0 < R) (g : ℝ) (j : Fin 7)
    {v : Vertex} (hv : v ∈ entranceLegCut c R g j) :
    entranceBand g j.val (entranceNormalizer c R v.toPoint) := by
  let B := entranceCutLimits g j
  obtain ⟨hx₁, hx₂, hy₁, hy₂⟩ := (mem_latticeBox _ _ _ _ _).mp hv
  have hX₁ := (normalized_ceil c.1 hR B.1.1).1
  have hX₂ := (normalized_floor c.1 hR B.1.2).2
  have hY₁ := (normalized_ceil c.2 hR B.2.1).1
  have hY₂ := (normalized_floor c.2 hR B.2.2).2
  have hx₁' : (⌈(c.1 : ℝ) + R*B.1.1⌉ : ℝ) ≤ v.1 := by exact_mod_cast hx₁
  have hx₂' : (v.1 : ℝ) ≤ ⌊(c.1 : ℝ) + R*B.1.2⌋ := by exact_mod_cast hx₂
  have hy₁' : (⌈(c.2 : ℝ) + R*B.2.1⌉ : ℝ) ≤ v.2 := by exact_mod_cast hy₁
  have hy₂' : (v.2 : ℝ) ≤ ⌊(c.2 : ℝ) + R*B.2.2⌋ := by exact_mod_cast hy₂
  apply entranceRec_band g j
  · dsimp only
    exact ⟨(sub_le_self _ (by split <;> norm_num)).trans
        (hX₁.trans (div_le_div_of_nonneg_right (sub_le_sub_right hx₁' _) hR.le)),
      (div_le_div_of_nonneg_right (sub_le_sub_right hx₂' _) hR.le).trans
        (hX₂.trans (le_add_of_nonneg_right (by split <;> norm_num)))⟩
  · dsimp only
    exact ⟨(sub_le_self _ (by split <;> norm_num)).trans
        (hY₁.trans (div_le_div_of_nonneg_right (sub_le_sub_right hy₁' _) hR.le)),
      (div_le_div_of_nonneg_right (sub_le_sub_right hy₂' _) hR.le).trans
        (hY₂.trans (le_add_of_nonneg_right (by split <;> norm_num)))⟩

private theorem normalInterval_expand (c : ℤ) {R : ℝ} (hR : 0 < R) (hfine : 1 / R ≤ 0.001)
    (a b v : ℝ) (pad : Bool)
    (hlo : ((⌈(c : ℝ) + R * a⌉ : ℤ) : ℝ) - (if pad then 1 else 0) ≤ v)
    (hhi : v ≤ ((⌊(c : ℝ) + R * b⌋ : ℤ) : ℝ) + (if pad then 1 else 0)) :
    a - (if pad then 0.001 else 0) ≤ (v - c) / R ∧
      (v - c) / R ≤ b + (if pad then 0.001 else 0) := by
  have h₁ := (normalized_ceil c hR a).1
  have h₂ := (normalized_floor c hR b).2
  cases pad <;> simp only [Bool.false_eq_true, if_false, if_true, sub_zero, add_zero] at hlo hhi ⊢
  · exact ⟨h₁.trans (div_le_div_of_nonneg_right (sub_le_sub_right hlo _) hR.le),
      (div_le_div_of_nonneg_right (sub_le_sub_right hhi _) hR.le).trans h₂⟩
  · have hx := div_le_div_of_nonneg_right (sub_le_sub_right hlo (c : ℝ)) hR.le
    have hy := div_le_div_of_nonneg_right (sub_le_sub_right hhi (c : ℝ)) hR.le
    rw [show (↑(⌈↑c + R * a⌉ : ℤ) : ℝ) - 1 - c = ((↑(⌈↑c + R * a⌉ : ℤ) : ℝ) - c) - 1 by ring,
      sub_div] at hx
    rw [show (↑(⌊↑c + R * b⌋ : ℤ) : ℝ) + 1 - c = ((↑(⌊↑c + R * b⌋ : ℤ) : ℝ) - c) + 1 by ring,
      add_div] at hy
    constructor <;> linarith

private theorem normalized_outside_ceil (c : ℤ) {R : ℝ} (hR : 0 < R) (a : ℝ) :
    (((⌈(c : ℝ) + R*a⌉ : ℤ) : ℝ) - 1 - c) / R ≤ a := by
  apply (div_le_iff₀ hR).mpr
  linarith [Int.ceil_lt_add_one ((c : ℝ) + R*a)]

private theorem normalized_outside_floor (c : ℤ) {R : ℝ} (hR : 0 < R) (a : ℝ) :
    a ≤ (((⌊(c : ℝ) + R*a⌋ : ℤ) : ℝ) + 1 - c) / R := by
  apply (le_div_iff₀ hR).mpr
  linarith [Int.sub_one_lt_floor ((c : ℝ) + R*a)]

/-- An actual crossing of a rounded integer rectangle meets all the
physical band and gate conditions of the multi-leg route. -/
theorem entranceLeg_crossing (c : Vertex) {R : ℝ} (hfine : 1000 ≤ R) (g : ℝ) (j : Fin 7)
    (a : CutStub (entranceLegCut c R g j)) (ω : Config)
    (h : entranceLegTest c R g j (a.trace ω)) :
    ∃ e : Dart, (a.trace ω).getLast? = some e ∧
      entranceNear g j.val (entranceNormalizer c R a.dart.tail.toPoint) ∧
      entranceFar g j.val (entranceNormalizer c R e.head.toPoint) ∧
      (∀ d ∈ a.trace ω, ∀ t : I, entranceBand g j.val (entranceNormalizer c R (d.point t))) := by
  let B := entranceIntegerLimits c R g j
  let B₀ := entranceCutLimits g j
  let dir := entranceCutDirection j
  have hR : 0 < R := by linarith
  have hf : 1 / R ≤ 0.001 := (div_le_iff₀ hR).mpr (by linarith)
  obtain ⟨e, he, hport⟩ := axialBox_crossing_vertices dir B.1.1 B.1.2 B.2.1 B.2.2 a ω h
  let xp : Bool := decide (dir = .east ∨ dir = .west)
  let yp : Bool := decide (dir = .north ∨ dir = .south)
  let XL := B.1.1 - (if xp then (1 : ℤ) else 0)
  let XU := B.1.2 + (if xp then (1 : ℤ) else 0)
  let YL := B.2.1 - (if yp then (1 : ℤ) else 0)
  let YU := B.2.2 + (if yp then (1 : ℤ) else 0)
  have hmem (v : Vertex) (hv : v ∈ entranceLegCut c R g j) : v ∈ latticeBox XL XU YL YU := by
    have hs : B.1.1 ≤ v.1 ∧ v.1 ≤ B.1.2 ∧ B.2.1 ≤ v.2 ∧ v.2 ≤ B.2.2 :=
      (mem_latticeBox _ _ _ _ _).mp hv
    apply (mem_latticeBox _ _ _ _ _).mpr
    dsimp only [XL, XU, YL, YU]
    split <;> split <;> omega
  have hends : a.dart.tail ∈ latticeBox XL XU YL YU ∧ e.head ∈ latticeBox XL XU YL YU := by
    obtain ⟨ha₁, ha₂, ha₃, ha₄⟩ := (mem_latticeBox _ _ _ _ _).mp a.head_inside
    have hX : B.1.1 ≤ B.1.2 := ha₁.trans ha₂
    have hY : B.2.1 ≤ B.2.2 := ha₃.trans ha₄
    fin_cases j
    all_goals
      simp [XL, XU, YL, YU, xp, yp, dir, entranceCutDirection] at hport ⊢
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hport
      omega
  have hshape : entranceNear g j.val (entranceNormalizer c R a.dart.tail.toPoint) ∧
      entranceFar g j.val (entranceNormalizer c R e.head.toPoint) := by
    have hX₁ := normalized_outside_ceil c.1 hR B₀.1.1
    have hX₂ := normalized_outside_floor c.1 hR B₀.1.2
    have hY₁ := normalized_outside_ceil c.2 hR B₀.2.1
    have hY₂ := normalized_outside_floor c.2 hR B₀.2.2
    fin_cases j <;> simp [dir, entranceCutDirection] at hport
    all_goals
      obtain ⟨h₁,h₂,_,_,_,_⟩ := hport
      norm_num [entranceNear, entranceFar, entranceNormalizer, Vertex.toPoint, h₁, h₂, B, B₀,
        entranceIntegerLimits, entranceCutLimits, Int.cast_sub, Int.cast_add] at hX₁ hX₂ hY₁ hY₂ ⊢
      constructor <;> linarith
  refine ⟨e, he, hshape.1, hshape.2, ?_⟩
  intro d hd t
  obtain ⟨hd₁, hd₂⟩ := terminal_vertices_of_endpoints a ω e he
    (fun v ↦ v ∈ latticeBox XL XU YL YU) hmem hends.1 hends.2 d hd
  obtain ⟨hd₁x, hd₁x', hd₁y, hd₁y'⟩ := (mem_latticeBox _ _ _ _ _).mp hd₁
  obtain ⟨hd₂x, hd₂x', hd₂y, hd₂y'⟩ := (mem_latticeBox _ _ _ _ _).mp hd₂
  obtain ⟨hx, hx', hy, hy'⟩ := dart_point_bounds d t XL XU YL YU
    ⟨hd₁x, hd₁x', hd₂x, hd₂x'⟩ ⟨hd₁y, hd₁y', hd₂y, hd₂y'⟩
  have hXL : (XL : ℝ) = ((⌈(c.1 : ℝ) + R * B₀.1.1⌉ : ℤ) : ℝ) - (if xp then 1 else 0) := by
    unfold XL B
    cases xp <;> simp [entranceIntegerLimits, B₀]
  have hXU : (XU : ℝ) = ((⌊(c.1 : ℝ) + R * B₀.1.2⌋ : ℤ) : ℝ) + (if xp then 1 else 0) := by
    unfold XU B
    cases xp <;> simp [entranceIntegerLimits, B₀]
  have hYL : (YL : ℝ) = ((⌈(c.2 : ℝ) + R * B₀.2.1⌉ : ℤ) : ℝ) - (if yp then 1 else 0) := by
    unfold YL B
    cases yp <;> simp [entranceIntegerLimits, B₀]
  have hYU : (YU : ℝ) = ((⌊(c.2 : ℝ) + R * B₀.2.2⌋ : ℤ) : ℝ) + (if yp then 1 else 0) := by
    unfold YU B
    cases yp <;> simp [entranceIntegerLimits, B₀]
  rw [hXL] at hx
  rw [hXU] at hx'
  rw [hYL] at hy
  rw [hYU] at hy'
  apply entranceRec_band g j
  · simpa [xp, dir, entranceNormalizer, B₀] using normalInterval_expand c.1 hR hf B₀.1.1 B₀.1.2 _ xp hx hx'
  · simpa [yp, dir, entranceNormalizer, B₀] using normalInterval_expand c.2 hR hf B₀.2.1 B₀.2.2 _ yp hy hy'

theorem entranceCutLimits_unit_bounds (g : ℝ) (hg : |g| ≤ 0.4) (j : Fin 7) :
    let B := entranceCutLimits g j
    (-1 : ℝ) ≤ B.1.1 ∧ B.1.2 ≤ 1 ∧ -1 ≤ B.2.1 ∧ B.2.2 ≤ 1 := by
  have hg' := abs_le.mp hg
  fin_cases j <;> norm_num [entranceCutLimits]
  all_goals first | exact ⟨by linarith, by linarith⟩ | linarith

/-- The rounded cut of each leg is inside the test square with radius `r`.
Its top row is the same top row as the test square. -/
theorem entranceLegCut_subset_square (c : Vertex) (r : ℕ) (g : ℝ) (hg : |g| ≤ 0.4) (j : Fin 7) :
    entranceLegCut c ((r : ℝ) + 1/2) g j ⊆ square c r := by
  intro v hv
  let B := entranceCutLimits g j
  let R : ℝ := (r : ℝ)+1/2
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hB : -1 ≤ B.1.1 ∧ B.1.2 ≤ 1 ∧ -1 ≤ B.2.1 ∧ B.2.2 ≤ 1 := entranceCutLimits_unit_bounds g hg j
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (mem_latticeBox _ _ _ _ _).mp hv
  have hx₁ : (c.1 : ℝ) + R*B.1.1 ≤ v.1 := (Int.ceil_le.mp h₁)
  have hx₂ : (v.1 : ℝ) ≤ (c.1 : ℝ) + R*B.1.2 := (Int.le_floor.mp h₂)
  have hy₁ : (c.2 : ℝ) + R*B.2.1 ≤ v.2 := (Int.ceil_le.mp h₃)
  have hy₂ : (v.2 : ℝ) ≤ (c.2 : ℝ) + R*B.2.2 := (Int.le_floor.mp h₄)
  have hs₁ : (c.1 : ℝ) - R ≤ v.1 := by
    linarith [mul_le_mul_of_nonneg_left hB.1 hR]
  have hs₂ : (v.1 : ℝ) ≤ (c.1 : ℝ) + R := by
    linarith [mul_le_mul_of_nonneg_left hB.2.1 hR]
  have hs₃ : (c.2 : ℝ) - R ≤ v.2 := by
    linarith [mul_le_mul_of_nonneg_left hB.2.2.1 hR]
  have hs₄ : (v.2 : ℝ) ≤ (c.2 : ℝ) + R := by
    linarith [mul_le_mul_of_nonneg_left hB.2.2.2 hR]
  apply (mem_square _ _ _).mpr
  have t₁ : ((c.1 - r - 1 : ℤ) : ℝ) < v.1 := by push_cast; dsimp [R] at hs₁; linarith
  have t₂ : (v.1 : ℝ) < ((c.1 + r + 1 : ℤ) : ℝ) := by push_cast; dsimp [R] at hs₂; linarith
  have t₃ : ((c.2 - r - 1 : ℤ) : ℝ) < v.2 := by push_cast; dsimp [R] at hs₃; linarith
  have t₄ : (v.2 : ℝ) < ((c.2 + r + 1 : ℤ) : ℝ) := by push_cast; dsimp [R] at hs₄; linarith
  have z₁ : c.1 - (r : ℤ) - 1 < v.1 := by exact_mod_cast t₁
  have z₂ : v.1 < c.1 + (r : ℤ) + 1 := by exact_mod_cast t₂
  have z₃ : c.2 - (r : ℤ) - 1 < v.2 := by exact_mod_cast t₃
  have z₄ : v.2 < c.2 + (r : ℤ) + 1 := by exact_mod_cast t₄
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem entranceUnionCut_subset_square (c : Vertex) (r : ℕ) (g : ℝ) (hg : |g| ≤ 0.4) :
    entranceUnionCut (entranceLegCut c ((r : ℝ)+1/2) g) ⊆ square c r := by
  intro v hv
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
  exact entranceLegCut_subset_square c r g hg j hj

end Lorentz.Geometry
