module

public import Lorentz.AxialSeed.LatticeTubes
public import Lorentz.Adaptive.Terminal
public import Lorentz.ExposureSwitchCap
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.AxialSeed

open Lorentz.Geometry Lorentz.LocalCounts Lorentz.Surgery
open Function

theorem terminal_last {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    (a.trace ω).getLast? = some ((successor ω)^[a.exitIndex ω] a.dart) := by
  rw [List.getLast?_eq_getElem?, CutStub.trace_length, Nat.add_sub_cancel,
    List.getElem?_eq_getElem (by simp), a.trace_getElem]

theorem terminal_tail_mem_or_first {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) {d : Dart} (hd : d ∈ a.trace ω) :
    d = a.dart ∨ d.tail ∈ inside := by
  obtain ⟨i, hi, h⟩ := List.getElem_of_mem hd
  rw [a.trace_getElem] at h
  cases i with
  | zero => exact Or.inl h.symm
  | succ i =>
    exact Or.inr (h ▸ CutStub.iterate_tail_inside a ω _ (by omega) (by simpa using hi))

theorem terminalExit_memColumn {s : ℤ} {ω : Config} {a : CutStub (steepCut s)}
    (h : (terminalExit ω a).2 = 11*s+1) :
    0 ≤ (terminalExit ω a).1 ∧ (terminalExit ω a).1 ≤ 20*s := by
  let d := (successor ω)^[a.exitIndex ω] a.dart
  have ht := CutStub.iterate_tail_inside a ω _ (a.exitIndex_pos ω) le_rfl
  have hi := (mem_rectangle_iff_depth .left (20*s) (-s) (11*s) d.tail).mp ht
  change d.head.2 = 11*s+1 at h
  change 0 ≤ d.head.1 ∧ d.head.1 ≤ 20*s
  change (0 ≤ d.tail.1 ∧ d.tail.1 ≤ 20*s) ∧ -s ≤ d.tail.2 ∧ d.tail.2 ≤ 11*s at hi
  cases hd : d.direction <;> simp_all [Dart.head, Direction.step]

/-- The output cylinder cap is measured in the rectangle with its cut
bonds clipped exactly at their midpoints. -/
def steepRegion (s : ℤ) : Set Point :=
  {p | -(1/2 : ℝ) ≤ p.1 ∧ p.1 ≤ 20*(s : ℝ)+1/2 ∧
    -(s : ℝ)-1/2 ≤ p.2 ∧ p.2 ≤ 11*(s : ℝ)+1/2}

def topReturn {s : ℤ} (ω : Config) (a : CutStub (steepCut s)) : Prop :=
  a.dart.tail.2 = 11*s+1 ∧ (terminalExit ω a).2 = 11*s+1 ∧
    s ≤ (terminalExit ω a).1 - a.dart.tail.1

private theorem topExit_midpoint {s : ℤ} (hs : 0 ≤ s) (d : Dart)
    (ht : d.tail ∈ steepCut s) (hh : d.head.2 = 11*s+1) :
    d.point (1/2) ∈ steepRegion s ∧ (d.point (1/2)).1 = (d.head.1 : ℝ) := by
  have hi := (mem_rectangle_iff_depth .left (20*s) (-s) (11*s) d.tail).mp ht
  change (0 ≤ d.tail.1 ∧ d.tail.1 ≤ 20*s) ∧ -s ≤ d.tail.2 ∧ d.tail.2 ≤ 11*s at hi
  have hd : d.direction = .north := by
    cases hd : d.direction <;> simp_all [Dart.head, Direction.step]; omega
  have hy : d.tail.2 = 11*s := by
    simp [Dart.head, hd, Direction.step] at hh
    omega
  have h₀ : (0 : ℝ) ≤ d.tail.1 := by exact_mod_cast hi.1.1
  have h₁ : (d.tail.1 : ℝ) ≤ 20*(s : ℝ) := by exact_mod_cast hi.1.2
  have h₂ : (0 : ℝ) ≤ s := by exact_mod_cast hs
  have h₃ : (d.tail.2 : ℝ) = 11*(s : ℝ) := by exact_mod_cast hy
  have hx : (d.point (1/2)).1 = (d.tail.1 : ℝ) := by
    simp [Dart.point, Dart.head, hd, Direction.step, Vertex.toPoint]
    ring
  have hy' : (d.point (1/2)).2 = 11*(s : ℝ) + 1/2 := by
    simp [Dart.point, Dart.head, hd, Direction.step, Vertex.toPoint, h₃]
    ring
  refine ⟨?_, by simpa [Dart.head, hd, Direction.step] using hx⟩
  change _ ∧ _ ∧ _ ∧ _
  rw [hx, hy']
  exact ⟨by linarith, by linarith, by linarith, le_rfl⟩

theorem topReturn_long {s : ℤ} (hs : 0 ≤ s) {ω : Config} {a : CutStub (steepCut s)}
    (h : topReturn ω a) : spanTest (steepRegion s) s (a.trace ω) := by
  let d := (successor ω)^[a.exitIndex ω] a.dart
  have hstart := topExit_midpoint hs a.dart.reverse (by exact a.head_inside)
    (by simpa using h.1)
  rw [show a.dart.reverse.point (1/2) = a.dart.point (1/2) by
    convert Dart.point_reverse a.dart (1/2) using 2; norm_num] at hstart
  have hlast := topExit_midpoint hs d (CutStub.iterate_tail_inside a ω _ (a.exitIndex_pos ω) le_rfl) h.2.1
  have ha := List.mem_of_head? (terminal_head?_eq a ω)
  have hd := List.mem_of_getLast? (terminal_last a ω)
  refine ⟨d.point (1/2), ⟨hlast.1,d,hd,1/2,by norm_num,rfl⟩,
    a.dart.point (1/2), ⟨hstart.1,a.dart,ha,1/2,by norm_num,rfl⟩, ?_⟩
  have hgap : (s : ℝ) ≤ (d.head.1 : ℝ) - (a.dart.tail.1 : ℝ) := by exact_mod_cast h.2.2
  have hdist : |(d.point (1/2)).1 - (a.dart.point (1/2)).1| ≤
      euclideanDistance (d.point (1/2)) (a.dart.point (1/2)) := by
    unfold euclideanDistance
    exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  apply (hgap.trans ?_).trans hdist
  rw [hlast.2, hstart.2, Dart.head_reverse]
  exact le_abs_self _

end Lorentz.AxialSeed
