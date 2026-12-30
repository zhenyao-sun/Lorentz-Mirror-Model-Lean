module

public import Lorentz.EntranceRouteCuts

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery LocalCounts

private theorem axialBoxGateTest_reverse (d : Direction) (a b c e : ℤ) (l : List Dart) :
    axialBoxGateTest d.opposite a b c e (l.reverse.map Dart.reverse) ↔ axialBoxGateTest d a b c e l := by
  have htail (z : Dart) : z.reverse.tail = z.head := rfl
  unfold axialBoxGateTest
  rw [List.head?_map, List.head?_reverse, List.getLast?_map, List.getLast?_reverse]
  constructor
  · rintro ⟨lastRev, firstRev, hLast, hFirst, hNear, hFar⟩
    obtain ⟨first, hf, he⟩ := Option.map_eq_some_iff.mp hFirst
    obtain ⟨last, hl, he'⟩ := Option.map_eq_some_iff.mp hLast
    subst firstRev lastRev
    refine ⟨first,last,hf,hl,?_⟩
    cases d <;> simp [Direction.opposite, axialCoordinates, axialBoxLimits, htail, Dart.head_reverse] at hNear hFar ⊢ <;> omega
  · rintro ⟨first,last,hf,hl,hNear,hFar⟩
    refine ⟨last.reverse, first.reverse, by simp [hl], by simp [hf], ?_⟩
    cases d <;> simp [Direction.opposite, axialCoordinates, axialBoxLimits, htail, Dart.head_reverse] at hNear hFar ⊢ <;> omega

/-- Reversing terminal paths sends the two prescribed axial directions to
each other without changing the number of qualifying paths. -/
theorem axialBoxCount_opposite (d : Direction) (a b c e : ℤ) (ω : Config) :
    orientedWindowCount (latticeBox a b c e) (axialBoxGateTest d.opposite a b c e) ω =
      orientedWindowCount (latticeBox a b c e) (axialBoxGateTest d a b c e) ω := by
  classical
  let I := latticeBox a b c e
  let L (d : Direction) : Finset (CutStub I) :=
    Finset.univ.filter fun stub ↦ axialBoxGateTest d a b c e (stub.trace ω)
  change (L d.opposite).card = (L d).card
  have hRev (x : CutStub I) : x ∈ L d.opposite ↔ otherEnd x ω ∈ L d := by
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
    have h := axialBoxGateTest_reverse d a b c e ((otherEnd x ω).trace ω)
    rw [← trace_otherEnd, otherEnd_otherEnd] at h
    exact h
  apply Finset.card_bij' (fun x _ ↦ otherEnd x ω) (fun x _ ↦ otherEnd x ω)
  · exact fun x h ↦ (hRev x).mp h
  · intro x h
    exact (hRev (otherEnd x ω)).mpr (by rwa [otherEnd_otherEnd])
  · exact fun x _ ↦ otherEnd_otherEnd x ω
  · exact fun x _ ↦ otherEnd_otherEnd x ω

private theorem entranceLimit_lengths (g : ℝ) (hg : |g| ≤ 0.4) (j : Fin 7) :
    let b := entranceCutLimits g j
    let p := entranceCutDirection j = .east ∨ entranceCutDirection j = .west
    let L := if p then b.1.2-b.1.1 else b.2.2-b.2.1
    let W := if p then b.2.2-b.2.1 else b.1.2-b.1.1
    0.21 ≤ L ∧ L ≤ 1.256 ∧ W = 0.0004 := by
  have h := abs_le.mp hg
  fin_cases j <;> norm_num [entranceCutLimits, entranceCutDirection] <;>
    (first | exact ⟨by linarith, by linarith⟩ | linarith)

private theorem rounded_length_bounds (c : ℤ) (R a b : ℝ) :
    R*(b-a)-2 ≤ ((⌊(c:ℝ)+R*b⌋ : ℤ) : ℝ) - ((⌈(c:ℝ)+R*a⌉ : ℤ) : ℝ) ∧
    ((⌊(c:ℝ)+R*b⌋ : ℤ) : ℝ) - ((⌈(c:ℝ)+R*a⌉ : ℤ) : ℝ) ≤ R*(b-a) := by
  constructor
  · linarith [Int.sub_one_lt_floor ((c:ℝ)+R*b), Int.ceil_lt_add_one ((c:ℝ)+R*a)]
  · linarith [Int.floor_le ((c:ℝ)+R*b), Int.le_ceil ((c:ℝ)+R*a)]

/-- The exact rounded boxes have uniform positive relative dimensions. The
width and height are in the oriented axial coordinates used by the crossing
law. The bound includes both ends of all seven legs. -/
theorem entranceLeg_dimensions (c : Vertex) (R g : ℝ) (hR : 20000 ≤ R) (hg : |g| ≤ 0.4) (j : Fin 7) :
    let B := entranceIntegerLimits c R g j
    let A := axialBoxLimits (entranceCutDirection j) B.1.1 B.1.2 B.2.1 B.2.2
    0.2*R ≤ (A.1.2:ℝ)-A.1.1 ∧ (A.1.2:ℝ)-A.1.1 ≤ 1.256*R ∧
      0.0003*R ≤ (A.2.2:ℝ)-A.2.1 ∧ (A.2.2:ℝ)-A.2.1 ≤ 0.0004*R := by
  let B := entranceCutLimits g j
  have hg' := abs_le.mp hg
  have hp : 0 ≤ R := by linarith
  have hx := rounded_length_bounds c.1 R B.1.1 B.1.2
  have hy := rounded_length_bounds c.2 R B.2.1 B.2.2
  have h := entranceLimit_lengths g hg j
  fin_cases j
  all_goals
    norm_num [B, entranceCutLimits, entranceCutDirection, entranceIntegerLimits, axialBoxLimits,
      sub_neg_eq_add, Int.cast_neg] at hx hy h ⊢
    rcases hx with ⟨h₁,h₂⟩
    rcases hy with ⟨h₃,h₄⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

end Lorentz.Geometry
