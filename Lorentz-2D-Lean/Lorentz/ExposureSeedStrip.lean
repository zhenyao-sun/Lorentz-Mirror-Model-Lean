module

public import Lorentz.NominationInitialArms
public import Lorentz.ExactTubeParameters
public import Lorentz.ExposureGoodCellTail

@[expose] public section

namespace Lorentz.Exposure

open Geometry Surgery RectangleElongation LocalCounts
open Function MeasureTheory unitInterval

def seedStripDirection : Axis → SeedData
  | .horizontal => axialDirection
  | .vertical => rotateSeed axialDirection

private def seedStripSign : Axis → ℝ
  | .horizontal => 1
  | .vertical => -1

private theorem seedStrip_long (axis : Axis) (p : Point) :
    seedLong (seedStripDirection axis) p = axis.coord p := by
  cases axis <;> simp [seedStripDirection, axialDirection, rotateSeed, seedLong, Axis.coord]

private theorem seedStrip_short (axis : Axis) (p : Point) :
    seedShort (seedStripDirection axis) p = seedStripSign axis * axis.other.coord p := by
  cases axis <;> simp [seedStripDirection, axialDirection, rotateSeed, seedShort,
    seedStripSign, Axis.other, Axis.coord]

/-- Both central strips begin outside the common blank-arm square and
use the same width in their transverse coordinate. -/
def seedStripBox (length halfWidth : ℝ) : ProjectedBox :=
  ⟨-length, length, -halfWidth, halfWidth⟩

noncomputable def initialSeedStripCount (center : Vertex) (radius : ℕ)
    (length halfWidth : ℝ) (axis : Axis) (ω : Config) : ℕ :=
  let a := seedStripDirection axis
  let B := shiftedBox a center (seedStripBox length halfWidth)
  (crossingStarts (boxCut (square center radius) a B) (LeftGate a B) (RightGate a B) ω).card

private theorem trace_has_endpoint_in {inside : Finset Vertex} (a : CutStub inside) (ω : Config)
    {d : Dart} (hd : d ∈ a.trace ω) : d.head ∈ inside ∨ d.tail ∈ inside := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  rw [a.trace_getElem]
  by_cases he : i < a.exitIndex ω
  · exact Or.inl (a.head_before_exitIndex ω he)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := a.exitIndex_pos ω; omega : i ≠ 0)
    rw [iterate_succ_apply', successor_tail]
    exact Or.inr (a.head_before_exitIndex ω (by simp only [CutStub.trace_length] at hi; omega))

private theorem transverse_step (axis : Axis) (d : Dart) :
    |axis.other.coord d.head.toPoint - axis.other.coord d.tail.toPoint| ≤ 1 := by
  rcases d with ⟨⟨x, y⟩, d⟩
  cases axis <;> cases d <;>
    simp [Axis.other, Axis.coord, Dart.head, Vertex.toPoint, Direction.step, Int.cast_add]

private theorem seedStrip_transverse (axis : Axis) (center : Vertex) (radius : ℕ)
    (length halfWidth : ℝ) (ω : Config)
    (a : CutStub (boxCut (square center radius) (seedStripDirection axis)
      (shiftedBox (seedStripDirection axis) center (seedStripBox length halfWidth))))
    (d : Dart) (hd : d ∈ a.trace ω) (t : I) :
    |axis.other.coord (d.point t) - axis.other.coord center.toPoint| ≤ halfWidth + 1 := by
  have hinside (y : Vertex) (hy : y ∈ boxCut (square center radius) (seedStripDirection axis)
      (shiftedBox (seedStripDirection axis) center (seedStripBox length halfWidth))) :
      |axis.other.coord y.toPoint - axis.other.coord center.toPoint| ≤ halfWidth := by
    obtain ⟨_, _, _, hlow, hhigh⟩ := mem_boxCut.mp hy
    simp only [shiftedBox, seedStripBox, seedStrip_short] at hlow hhigh
    rw [abs_le]
    cases axis <;> simp only [seedStripSign, one_mul, neg_one_mul] at hlow hhigh <;>
      constructor <;> linarith only [hlow, hhigh]
  have hstep := abs_le.mp (transverse_step axis d)
  have hb := trace_has_endpoint_in a ω hd
  have hends :
      |axis.other.coord d.head.toPoint - axis.other.coord center.toPoint| ≤ halfWidth + 1 ∧
      |axis.other.coord d.tail.toPoint - axis.other.coord center.toPoint| ≤ halfWidth + 1 := by
    rcases hb with h | h <;> have hh := abs_le.mp (hinside _ h) <;>
      simp only [abs_le] <;> exact ⟨⟨by linarith only [hstep.1, hstep.2, hh.1, hh.2],
        by linarith only [hstep.1, hstep.2, hh.1, hh.2]⟩,
        ⟨by linarith only [hstep.1, hstep.2, hh.1, hh.2],
        by linarith only [hstep.1, hstep.2, hh.1, hh.2]⟩⟩
  rw [Axis.coord_dart_point, show (1 - (t : ℝ)) * axis.other.coord d.tail.toPoint +
      (t : ℝ) * axis.other.coord d.head.toPoint - axis.other.coord center.toPoint =
      (1 - (t : ℝ)) * (axis.other.coord d.tail.toPoint - axis.other.coord center.toPoint) +
      (t : ℝ) * (axis.other.coord d.head.toPoint - axis.other.coord center.toPoint) by ring]
  calc
    _ ≤ |(1 - (t : ℝ)) * (axis.other.coord d.tail.toPoint - axis.other.coord center.toPoint)| +
        |(t : ℝ) * (axis.other.coord d.head.toPoint - axis.other.coord center.toPoint)| := abs_add_le _ _
    _ ≤ (1 - (t : ℝ)) * (halfWidth + 1) + (t : ℝ) * (halfWidth + 1) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr t.property.2), abs_of_nonneg t.property.1]
      exact add_le_add (mul_le_mul_of_nonneg_left hends.2 (sub_nonneg.mpr t.property.2))
        (mul_le_mul_of_nonneg_left hends.1 t.property.1)
    _ = _ := by ring

/-- The physical horizontal and vertical strip counts produce distinct
legal nominees with all four blank arms reaching the common outer cut. -/
theorem initialSeedStripCount_choices (Q O : NominationSquare) (ω : Config)
    (center : Vertex) (radius cap : ℕ) (length halfWidth : ℝ) (hlen : 0 < length)
    (hcap : Q.longCount ω ≤ 2 * cap) (hWidth : 1 < Q.size) (hOuter : 1 < O.size)
    (hOut : Q.rectangle.vertices ⊆ O.rectangle.vertices)
    (hLeft : O.rectangle.left.level ≤ Q.rectangle.left.level)
    (hRight : Q.rectangle.right.level ≤ O.rectangle.right.level)
    (hBottom : O.rectangle.bottom.level ≤ Q.rectangle.bottom.level)
    (hTop : Q.rectangle.top.level ≤ O.rectangle.top.level)
    (hSpan : ∀ axis : Axis, -length + axis.coord center.toPoint ≤ (O.rectangle.sideLine (enteringSide axis)).level ∧
      (O.rectangle.sideLine (exitingSide axis)).level ≤ length + axis.coord center.toPoint)
    (hnarrowO : ∀ axis : Axis, halfWidth + 1 + |axis.coord center.toPoint - axis.coord O.center| ≤ O.size / 80)
    (hnarrowQ : ∀ axis : Axis, halfWidth + 1 + |axis.coord center.toPoint - axis.coord Q.center| ≤ Q.size / 80) :
    ∃ choices : Finset Vertex, choices ⊆ Q.choices cap ω ∧
      initialSeedStripCount center radius length halfWidth .horizontal ω *
      initialSeedStripCount center radius length halfWidth .vertical ω ≤ choices.card ∧
      ∀ x ∈ choices, ∃ hx : x ∈ O.rectangle.vertices, FourBlankArms O.rectangle.vertices ω x hx := by
  classical
  let A := seedStripDirection
  let B (axis : Axis) := shiftedBox (A axis) center (seedStripBox length halfWidth)
  let W (axis : Axis) := boxCut (square center radius) (A axis) (B axis)
  let paths (axis : Axis) := crossingStarts (W axis) (LeftGate (A axis) (B axis)) (RightGate (A axis) (B axis)) ω
  have gates (axis : Axis) (a : CutStub (W axis)) (ha : a ∈ paths axis) :
      axis.coord a.dart.tail.toPoint ≤ -length + axis.coord center.toPoint ∧
      length + axis.coord center.toPoint ≤ axis.coord (AxialSeed.terminalExit ω a).toPoint := by
    have hf := (Finset.mem_filter.mp ha).2
    simpa only [FullCrossing, LeftGate, RightGate, Set.mem_ofPred_eq, B, shiftedBox, seedStripBox,
      A, seedStrip_long] using hf
  have narrow (axis : Axis) (a : CutStub (W axis)) (d : Dart) (hd : d ∈ a.trace ω)
      (t : I) (P : NominationSquare)
      (hP : halfWidth + 1 + |axis.other.coord center.toPoint - axis.other.coord P.center| ≤ P.size / 80) :
      |axis.other.coord (d.point t) - axis.other.coord P.center| ≤ P.size / 80 := by
    have h := seedStrip_transverse axis center radius length halfWidth ω a d hd t
    calc
      _ ≤ |axis.other.coord (d.point t) - axis.other.coord center.toPoint| +
          |axis.other.coord center.toPoint - axis.other.coord P.center| := abs_sub_le _ _ _
      _ ≤ _ := (add_le_add_left h _).trans hP
  have outer (axis : Axis) (a : CutStub (W axis)) (ha : a ∈ paths axis) : O.outerCentered axis a ω := by
    have hg := gates axis a ha
    exact ⟨_, AxialSeed.terminal_last a ω, hg.1.trans (hSpan axis).1, (hSpan axis).2.trans hg.2,
      fun d hd t ↦ narrow axis a d hd t O (hnarrowO axis.other)⟩
  have disjoint (axis : Axis) (a : CutStub (W axis)) (ha : a ∈ paths axis)
      (b : CutStub (W axis)) (hb : b ∈ paths axis) (hab : a ≠ b) :
      Disjoint (TraceSegment.support (a.trace ω)) (TraceSegment.support (b.trace ω)) := by
    apply terminalSupports_disjoint ω a b hab
    intro he
    have hl := (gates axis a ha).1
    have hr := (gates axis b hb).2
    have hExit : a.dart.tail = AxialSeed.terminalExit ω b := by
      rw [show a = otherEnd b ω from he, otherEnd_tail]
    rw [hExit] at hl
    linarith only [hl, hr, hlen]
  exact Q.initialArm_choices_of_strip_crossings O ω cap hcap hWidth hOuter hOut hLeft hRight hBottom hTop
    (paths .horizontal) (paths .vertical) (outer .horizontal) (outer .vertical)
    (fun a _ d hd t ↦ narrow .horizontal a d hd t Q (hnarrowQ .vertical))
    (fun a _ d hd t ↦ narrow .vertical a d hd t Q (hnarrowQ .horizontal))
    (disjoint .horizontal) (disjoint .vertical)

/-- The checked axial means bound the actual two central strip counts
at every scale where the axial theorem's exponent-one condition holds. -/
theorem exists_initialSeedStrip_lower_tail (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ c K : ℝ, ∃ R : ℕ, 0 < c ∧ 0 < K ∧ 0 < R ∧
      ∀ (b : ℕ) (center : Vertex) (axis : Axis),
        RegularOne (κ q hq) (b + 7) → K ≤ κ q hq (b + 7) →
        (iidLaw q hq).real {ω |
          (initialSeedStripCount center (R * 2^(b + 7)) (4096 * 2^b) (2^b / 400) axis ω : ℝ)
            ≤ c * κ q hq (b + 7) / 2} ≤ Real.exp (-(c * κ q hq (b + 7)) / 1536) := by
  obtain ⟨c, K, R, hc, hK, hR, hMean⟩ := ExactTubeParameters.exists_translated_axial_box_means q hq
  refine ⟨c, K, R, hc, hK, hR, ?_⟩
  intro b center axis hReg hLarge
  let d := (2 : ℝ)^b
  let A := seedStripDirection axis
  let T := seedStripBox (4096 * d) (d / 400)
  let B := shiftedBox A center T
  let W := boxCut (square center (R * 2^(b + 7))) A B
  have hd : 0 < d := by positivity
  have hscale : ExactTubeParameters.scale (b + 7) = 128 * d := by
    rw [ExactTubeParameters.scale, pow_add]
    norm_num [d, mul_comm]
  have hBounds : ExactTubeParameters.BoxBounds T (100 * ExactTubeParameters.scale (b + 7)) := by
    rw [hscale]
    unfold ExactTubeParameters.BoxBounds
    dsimp [T, seedStripBox]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hd]
  have hWidth : ExactTubeParameters.boxWidth T = 8192 * d := by
    simp only [ExactTubeParameters.boxWidth, T, seedStripBox]
    ring
  have hHeight : ExactTubeParameters.boxHeight T = d / 200 := by
    simp only [ExactTubeParameters.boxHeight, T, seedStripBox]
    ring
  have hAx : A = axialDirection ∨ A = rotateSeed axialDirection := by
    cases axis
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h := hMean (b + 7) hReg hLarge T hBounds
    (by rw [hscale, hWidth]; linarith only [hd])
    (by rw [hscale, hWidth]; linarith only [hd])
    (by rw [hscale, hHeight]; linarith only [hd]) A hAx center
  exact gate_count_lower_tail W (LeftGate A B) (RightGate A B) q hq _ h

/-- The same iid long-count tail used for the entrance cell applies to
the actual nomination cap. Uniform backward regularity accounts for
the four-level difference between the tile and its packing boxes. -/
theorem exists_nomination_longCount_cap_tail (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ℕ) (Q : NominationSquare) (center : Vertex),
      16 * 2^u ≤ Q.size →
      (∀ a : CutStub Q.rectangle.vertices, a.dart.tail ∈ square center (512 * 2^u + 1)) →
      (iidLaw q hq).real {ω | 4 * C * κ q hq (u + 4) ≤ (Q.longCount ω : ℝ)} ≤
        Real.exp (-(C * κ q hq (u + 4)) / 192) := by
  obtain ⟨_, _, a, _, hreg⟩ := ExactTubeParameters.backwardPackingBound_and_regularAt q hq
  let C := (1029 : ℝ)^2 * (2 : ℝ)^((a : ℝ) * 4)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro u Q center hsize htail
  have hspan : 4 * (2 : ℝ)^u ≤ Q.size / 4 := by linarith only [hsize]
  have hmean := boundedWindow_longCount_mean_le q hq center u Q.rectangle.vertices Q.closedRegion
    (Q.size / 4) hspan htail
  have hpack := hreg (u + 4) u (by omega)
  rw [show u + 4 - u = 4 by omega] at hpack
  have hm : (∫ ω, (longCount Q.rectangle.vertices Q.closedRegion (Q.size / 4) ω : ℝ) ∂iidLaw q hq) ≤
      C * κ q hq (u + 4) := hmean.trans (by
        dsimp [C]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hpack (sq_nonneg _))
  have h := longCount_upper_tail_twice_scale Q.rectangle.vertices Q.closedRegion (Q.size / 4)
    q hq (C * κ q hq (u + 4)) (mul_nonneg hC.le
      (zero_le_one.trans (one_le_κ q hq (u + 4)))) hm
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h
  intro ω hω
  have he : Q.longCount ω = 2 * longCount Q.rectangle.vertices Q.closedRegion (Q.size / 4) ω :=
    orientedLongCount_eq _ _ _ _
  change 4 * C * κ q hq (u + 4) ≤ (Q.longCount ω : ℝ) at hω
  rw [he, Nat.cast_mul, Nat.cast_ofNat] at hω
  change 2 * (C * κ q hq (u + 4)) ≤ _
  linarith only [hω]

end Lorentz.Exposure
