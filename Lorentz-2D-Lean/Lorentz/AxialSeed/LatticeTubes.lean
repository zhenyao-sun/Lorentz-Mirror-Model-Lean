module

public import Lorentz.AxialSeed.GateCapture
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.AxialSeed

open Classical Function Lorentz.Geometry Lorentz.Surgery

def shallowCut (s : ℤ) := axialRectangle 0 (20*s) (-s) (15*s)
def steepCut (s : ℤ) := axialRectangle 0 (20*s) (-s) (11*s)

/-- The physical prolonged crossing furnished by a tilted seed. The
tube bounds include both lattice endpoints of every dart. -/
structure Prolonged (ω : Config) (tube : Vertex → Prop) where
  darts : List Dart
  first : Dart
  head_eq : darts.head? = some first
  follows : TraceSegment.follows ω darts
  inTube : ∀ n ≤ darts.length, tube (((successor ω)^[n] first).tail)

noncomputable def terminalExit {inside : Finset Vertex} (ω : Config) (a : CutStub inside) : Vertex :=
  ((successor ω)^[a.exitIndex ω] a.dart).head

def axialCrossing {inside : Finset Vertex} (s : ℤ) (ω : Config) (a : CutStub inside) : Prop :=
  a.dart.tail.1 = -1 ∧ (terminalExit ω a).1 = 20*s + 1

def sideTop (s : ℤ) (m : ℝ) (side : Approach) (ω : Config) (a : CutStub (steepCut s)) : Prop :=
  approachDepth side (20*s) a.dart.tail = -1 ∧ (terminalExit ω a).2 = 11*s + 1 ∧
    (match side with
      | .left => risingTube s m (terminalExit ω a)
      | .right => fallingTube s m (terminalExit ω a))

/-- A shallow prolonged crossing produces a full axial terminal crossing. -/
theorem shallow_capture {s : ℤ} {m : ℝ} {ω : Config} (hs : 0 ≤ s) (hm : 0 ≤ m)
    (hm₁ : m ≤ 3/5) (p : Prolonged ω (risingTube s m))
    (hleft : p.first.tail.1 < 0)
    (hright : 20*s < ((successor ω)^[p.darts.length] p.first).tail.1) :
    ∃ a : CutStub (shallowCut s), ∃ i j : ℕ,
      i < j ∧ j ≤ p.darts.length ∧ a.trace ω = dartInterval p.darts i j ∧
      axialCrossing s ω a := by
  obtain ⟨a, i, j, hij, hj, ha, hl, _, hr⟩ :=
    terminal_crossing_of_horizontal_span ω p.first p.darts p.head_eq p.follows 0 (20*s)
      (-s) (15*s) (by omega) hleft hright
      (fun n hn => rising_shallow_height hs hm hm₁ (p.inTube n hn))
  exact ⟨a, i, j, hij, hj, ha, hl, hr⟩

/-- The rising tube gives an actual left-to-top terminal of the steep cut. -/
theorem steep_left_capture {s : ℤ} {m : ℝ} {ω : Config} (hs : 2 ≤ s)
    (hm : 3/5 ≤ m) (hm₁ : m ≤ 1) (p : Prolonged ω (risingTube s m))
    (hleft : p.first.tail.1 < 0)
    (hright : 20*s < ((successor ω)^[p.darts.length] p.first).tail.1) :
    ∃ a : CutStub (steepCut s), ∃ i j : ℕ,
      i < j ∧ j ≤ p.darts.length ∧ a.trace ω = dartInterval p.darts i j ∧
      sideTop s m .left ω a := by
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hm₀ : 0 ≤ m := by linarith
  have hy : p.first.tail.2 ≤ 11*s := by
    have hh := (abs_le.mp (p.inTube 0 (Nat.zero_le _)).2.2).2
    simp only [iterate_zero_apply] at hh
    have hx : (p.first.tail.1 : ℝ) ≤ 0 := by exact_mod_cast hleft.le
    have hmul := mul_nonpos_of_nonneg_of_nonpos hm₀ hx
    exact_mod_cast (show (p.first.tail.2 : ℝ) ≤ 11 * (s : ℝ) by linarith)
  have hreach := rising_right_after_top (by omega : 0 < s) hm (p.inTube _ le_rfl) hright
  obtain ⟨a, i, j, hij, hj, he, ha, htop, hgate⟩ := terminal_side_to_top ω p.first p.darts
    p.head_eq p.follows .left (20*s) (-s) (11*s) hleft hy hreach
    (fun n hn => rising_bottom (by omega) hm₀ hm₁ (p.inTube n hn))
    (fun n hn hn' => rising_below_top_right hs hm (p.inTube n hn) hn')
    (fun n hn hn' => rising_top_pos (by omega) hm₀ (p.inTube n hn) hn')
  refine ⟨a, i, j, hij, hj, he, ha, htop, ?_⟩
  change risingTube s m (((successor ω)^[a.exitIndex ω] a.dart).head)
  rw [hgate]
  exact p.inTube j hj

/-- The perpendicular tube gives an actual right-to-top terminal of the same cut. -/
theorem steep_right_capture {s : ℤ} {m : ℝ} {ω : Config} (hs : 2 ≤ s)
    (hm : 3/5 ≤ m) (hm₁ : m ≤ 1) (p : Prolonged ω (fallingTube s m))
    (hright : 20*s < p.first.tail.1)
    (hleft : ((successor ω)^[p.darts.length] p.first).tail.1 < 0) :
    ∃ a : CutStub (steepCut s), ∃ i j : ℕ,
      i < j ∧ j ≤ p.darts.length ∧ a.trace ω = dartInterval p.darts i j ∧
      sideTop s m .right ω a := by
  have hstart : approachDepth .right (20*s) p.first.tail < 0 := by
    change 20*s - p.first.tail.1 < 0
    omega
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hm₀ : 0 < m := by linarith
  have hy : p.first.tail.2 ≤ 11*s := by
    have hh := (abs_le.mp (p.inTube 0 (Nat.zero_le _)).2.2).2
    simp only [iterate_zero_apply] at hh
    have hxR : 20 * (s : ℝ) < (p.first.tail.1 : ℝ) := by exact_mod_cast hright
    apply (Int.cast_le (R := ℝ)).mp
    push_cast
    apply (mul_le_mul_iff_right₀ hm₀).mp
    have hmS := mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ (s : ℝ) by linarith)
    nlinarith only [hh, hxR, hmS, hsR]
  have hreach := falling_left_after_top (by omega : 0 < s) hm hm₁ (p.inTube _ le_rfl) hleft
  obtain ⟨a, i, j, hij, hj, he, ha, htop, hgate⟩ := terminal_side_to_top ω p.first p.darts
    p.head_eq p.follows .right (20*s) (-s) (11*s) hstart hy hreach
    (fun n hn => falling_bottom (by omega) hm (p.inTube n hn))
    (fun n hn hn' => by
      have hx := falling_below_top_left hs hm hm₁ (p.inTube n hn) hn'
      change 20*s - _ ≤ 20*s
      omega)
    (fun n hn hn' => by
      have hx := falling_top_strict_left (by omega) hm (p.inTube n hn) hn'
      change 0 < 20*s - _
      omega)
  refine ⟨a, i, j, hij, hj, he, ha, htop, ?_⟩
  change fallingTube s m (((successor ω)^[a.exitIndex ω] a.dart).head)
  rw [hgate]
  exact p.inTube j hj

theorem steep_exits_separated {s : ℤ} {m : ℝ} {ω : Config} (hs : 2 ≤ s)
    (hm : 3/5 ≤ m) (hm₁ : m ≤ 1) {a b : CutStub (steepCut s)}
    (ha : sideTop s m .left ω a) (hb : sideTop s m .right ω b) :
    s ≤ (terminalExit ω a).1 - (terminalExit ω b).1 :=
  top_gate_order hs hm hm₁ ha.2.2 hb.2.2 ha.2.1 hb.2.1

end Lorentz.AxialSeed
