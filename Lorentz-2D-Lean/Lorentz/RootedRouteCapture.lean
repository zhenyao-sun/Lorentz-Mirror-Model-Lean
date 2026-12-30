module

public import Lorentz.RootedRouteRounding
public import Lorentz.RootedAnnularCapturedLoss
public import Lorentz.ArmCollisionSums.Terminal

@[expose] public section

namespace Lorentz.Geometry

open Surgery Function
open scoped Classical

/-- Coordinate frame of the physical cut between its inner and outer
lattice vertices. -/
noncomputable def rootedClipNormalize (r : ℕ) (p : Point) : Point :=
  (p.1/(r+1/2),p.2/(r+1/2))

def rootedClippedTopWindow (r : ℕ) (g : Fin 9) (left : Bool) (a : Dart) : Prop :=
  let z := rootedClipNormalize r (a.point (1/2))
  z.2 = 1 ∧
    |z.1-(Exposure.entranceGapCoordinate g + if left then -(1/50) else 1/50)| ≤ 1/5000

/-- The full clipped path, oriented from the left top window to the
right one in the physical half-edge normalization. -/
structure RootedClippedRoute (r : ℕ) (ω : Config) (g : Fin 9)
    (a : CutStub (square 0 r)) : Prop where
  left : rootedClippedTopWindow r g true a.dart
  right : rootedClippedTopWindow r g false (reverseStub a ω).dart
  tube : ∀ p ∈ LocalCounts.tracePoints (PackingExits.cutSquare 0 r) (a.trace ω),
    rootedUTube (Exposure.entranceGapCoordinate g)
      (rootedClipNormalize r p).1 (rootedClipNormalize r p).2

/-- Every original dart contributes its midpoint to the clipped trace,
including the two half-cut boundary darts. -/
theorem terminal_midpoint_mem_clippedTrace {r : ℕ} {ω : Config}
    (a : CutStub (square 0 r)) {d : Dart} (hd : d ∈ a.trace ω) :
    d.point (1/2) ∈ LocalCounts.tracePoints (PackingExits.cutSquare 0 r) (a.trace ω) := by
  refine ⟨?_,d,hd,1/2,by norm_num,rfl⟩
  obtain ⟨n,hn,hget⟩ := List.getElem_of_mem hd
  rw [a.trace_getElem] at hget
  cases n with
  | zero =>
    rw [iterate_zero_apply] at hget
    subst d
    have hm : a.dart.reverse.point (1/2) = a.dart.point (1/2) := by
      simpa only [show (1-(1/2):ℝ) = 1/2 by norm_num] using Dart.point_reverse a.dart (1/2)
    rw [← hm]
    exact PackingExits.midpoint_mem_cutSquare (by simpa only [Dart.reverse] using a.head_inside)
  | succ n =>
    rw [← hget]
    exact PackingExits.midpoint_mem_cutSquare (CutStub.iterate_tail_inside a ω (n+1)
      (by omega) (by simpa using hn))

/-- The midpoint of a genuine inward stub on the top clipped line
forces the top outside coordinate and the inward south orientation. -/
theorem rootedClippedTopWindow_dart {r : ℕ} {g : Fin 9} {left : Bool}
    (a : CutStub (square 0 r)) (h : rootedClippedTopWindow r g left a.dart) :
    a.dart.direction = .south ∧ a.dart.tail.2 = (r:ℤ)+1 ∧
      (a.dart.point (1/2)).1 = a.dart.tail.1 := by
  have hy := h.1
  simp only [rootedClipNormalize] at hy
  have hr : 0 < (r:ℝ)+1/2 := by positivity
  have hmid := (div_eq_iff hr.ne').mp hy
  rw [one_mul] at hmid
  have hpre := Axis.coord_dart_point .vertical a.dart (1/2)
  simp only [Axis.coord,Vertex.toPoint] at hpre
  have hX := Axis.coord_dart_point .horizontal a.dart (1/2)
  simp only [Axis.coord,Vertex.toPoint] at hX
  have hInside := (mem_square 0 a.dart.head r).mp a.head_inside |>.2.2.2
  have hInside' : (a.dart.head.2 : ℝ) ≤ r := by
    simp only [Prod.snd_zero,zero_add] at hInside
    exact_mod_cast hInside
  have hdir : a.dart.direction = .south := by
    have hd : (a.dart.head.2 : ℝ) =
        a.dart.tail.2 + a.dart.direction.step.2 := by
      change ((a.dart.tail + a.dart.direction.step).2 : ℝ) = _
      simp only [Prod.snd_add,Int.cast_add]
    cases hD : a.dart.direction <;>
      simp only [hD,Direction.step,Int.cast_zero,Int.cast_one,Int.cast_neg,add_zero] at hd
    all_goals first | rfl | exfalso; linarith only [hpre,hmid,hInside',hd]
  have hstep : (a.dart.head.2 : ℝ) = a.dart.tail.2 - 1 := by
    simp [Dart.head,hdir,Direction.step]
    ring
  refine ⟨hdir,?_,?_⟩
  · have hy' : (a.dart.tail.2 : ℝ) = r+1 := by linarith
    exact_mod_cast hy'
  · have hx' : a.dart.head.1 = a.dart.tail.1 := by simp [Dart.head,hdir,Direction.step]
    rw [hx'] at hX
    linarith

theorem rootedClipWindow_rounded {v : ℕ} (hv : 9 ≤ v) {g : Fin 9} {left : Bool}
    (a : CutStub (square 0 (2^v-1))) (h : rootedClippedTopWindow (2^v-1) g left a.dart) :
    a.dart.tail.2 = (2:ℤ)^v ∧
      |(a.dart.tail.1 : ℝ)/(2 : ℝ)^v -
        (Exposure.entranceGapCoordinate g + if left then -(1/50) else 1/50)| ≤
      1/5000+((2 : ℝ)^v)⁻¹ := by
  let N : ℝ := (2 : ℝ)^v
  let S := N-1/2
  let G := Exposure.entranceGapCoordinate g + if left then -(1/50) else 1/50
  have hNat : (1 : ℕ) ≤ 2^v := Nat.succ_le_of_lt (by positivity)
  have hN : (512:ℝ) ≤ N := by
    have hh : (512:ℕ) ≤ 2^v := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hv
    dsimp [N]
    exact_mod_cast hh
  have heq : (((2^v-1 : ℕ)) : ℝ)+1/2 = S := by
    rw [Nat.cast_sub hNat]
    push_cast
    dsimp [S,N]
    ring
  obtain ⟨_,hTop,hX⟩ := rootedClippedTopWindow_dart a h
  have hNear := h.2
  simp only [rootedClipNormalize,heq,hX] at hNear
  change |(a.dart.tail.1 : ℝ)/S-G| ≤ 1/5000 at hNear
  have hG : |G| ≤ (2:ℝ)/5+1/50 := by
    unfold G
    cases left <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;>
      exact (abs_add_le _ _).trans (by linarith [gap_abs_le g])
  have hBound : |(a.dart.tail.1 : ℝ)/S| ≤ 1 := by
    have ht := abs_sub_le ((a.dart.tail.1:ℝ)/S) G 0
    simp only [sub_zero] at ht
    linarith
  refine ⟨?_,rooted_window_rounding (by linarith) (by dsimp [S]; linarith)
    (by dsimp [S]; rw [show N-1/2-N = -(1/2) by ring]; norm_num) hBound hNear⟩
  rw [hTop,Nat.cast_sub hNat]
  push_cast
  ring

/-- Same physical cut, with its half-edge normalization kept for the
tube and the integer-radius margins proved for the rooted inverse. -/
noncomputable def RootedClippedRoute.evidence {i : ℕ} (hi : 9 ≤ i+1) {ω : Config}
    {A : RootedAnnularArms (i+1) ω} {a : CutStub (square 0 (2^(i+1)-1))}
    (H : RootedClippedRoute (2^(i+1)-1) ω A.gap a) : RootedAnnularRouteEvidence A a := by
  obtain ⟨hu,hL⟩ := rootedClipWindow_rounded hi a H.left
  obtain ⟨hw,hR⟩ := rootedClipWindow_rounded hi (reverseStub a ω) H.right
  have Npos : 0 < (2:ℕ)^(i+1) := by positivity
  have he : (((2^(i+1)-1 : ℕ)) : ℝ) + 1/2 = (2:ℝ)^(i+1)-1/2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ (2:ℕ)^(i+1))]
    push_cast
    ring
  have hN : (512:ℝ) ≤ (2:ℝ)^(i+1) := by
    have hh : (512:ℕ) ≤ 2^(i+1) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hi
    exact_mod_cast hh
  refine rootedAnnularRouteEvidence_of_corridor hi hu hw ?_ ?_ ?_
  · simpa [sub_eq_add_neg] using hL
  · exact hR
  · intro d hd
    have ht := H.tube _ (terminal_midpoint_mem_clippedTrace a hd)
    simp only [rootedClipNormalize,he] at ht
    exact rootedUTube_near_radius (gap_abs_le A.gap) hN
      (by rw [show (2:ℝ)^(i+1)-1/2-(2:ℝ)^(i+1) = -(1/2) by ring]; norm_num) ht

end Lorentz.Geometry
