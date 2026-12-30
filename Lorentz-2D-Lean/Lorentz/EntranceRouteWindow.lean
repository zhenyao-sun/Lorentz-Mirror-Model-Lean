module

public import Lorentz.EntranceRouteCount

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery LocalCounts unitInterval

/-- An exterior vertex at normalized height at least one is outside the
actual square. Its incident boundary bond points vertically at the top. -/
theorem entrance_top_midpoint (c : Vertex) (r : ℕ) (d : Dart)
    (hInside : d.head ∈ square c r)
    (hNear : 1 ≤ (entranceNormalizer c ((r : ℝ)+1/2) d.tail.toPoint).2) :
    d.tail ∉ square c r ∧
      (entranceNormalizer c ((r : ℝ)+1/2) (d.point (1/2))).1 =
        (entranceNormalizer c ((r : ℝ)+1/2) d.tail.toPoint).1 ∧
      (entranceNormalizer c ((r : ℝ)+1/2) (d.point (1/2))).2 = 1 := by
  have hR : 0 < (r : ℝ)+1/2 := by positivity
  change 1 ≤ ((d.tail.2 : ℝ) - c.2) / ((r : ℝ)+1/2) at hNear
  have hy := (le_div_iff₀ hR).mp hNear
  have hh := ((mem_square _ _ _).mp hInside).2.2.2
  have ht : c.2 + (r : ℤ) < d.tail.2 := by
    exact_mod_cast (show (c.2 : ℝ) + (r : ℝ) < (d.tail.2 : ℝ) by linarith)
  refine ⟨fun h ↦ (not_le_of_gt ht) ((mem_square _ _ _).mp h).2.2.2, ?_⟩
  have hd : d.direction = .south := by
    cases h : d.direction <;> simp [Dart.head, Direction.step, h] at hh ⊢ <;> omega
  have ht' : d.tail.2 = c.2 + (r : ℤ) + 1 := by
    simp [Dart.head, hd, Direction.step] at hh
    omega
  have hx : (d.point (1/2)).1 = d.tail.1 := by
    simp [Dart.point, Dart.head, Direction.step, hd, Vertex.toPoint]
    ring
  have hdy : (d.point (1/2)).2 = (c.2 : ℝ) + (r : ℝ) + 1/2 := by
    simp [Dart.point, Dart.head, Direction.step, hd, Vertex.toPoint, ht']
    ring
  constructor
  · change ((d.point (1/2)).1 - c.1) / ((r : ℝ)+1/2) = ((d.tail.1 : ℝ)-c.1) / ((r : ℝ)+1/2)
    rw [hx]
  · change ((d.point (1/2)).2 - c.2) / ((r : ℝ)+1/2) = 1
    rw [hdy]
    exact (div_eq_iff hR.ne').mpr (by ring)

/-- A counted physical tube path lifts from the union cut to the entire test
square. Its clipped top midpoints have the exact two prescribed windows. -/
theorem entranceTube_lift_to_square (c : Vertex) (r : ℕ) (g : ℝ) (hg : |g| ≤ 0.4) (ω : Config)
    (a : CutStub (entranceUnionCut (entranceLegCut c ((r : ℝ)+1/2) g)))
    (h : entranceTubeTraceTest c ((r : ℝ)+1/2) g (a.trace ω)) :
    ∃ b : CutStub (square c r), b.dart = a.dart ∧ b.trace ω = a.trace ω ∧
      let N := entranceNormalizer c ((r : ℝ)+1/2)
      let u := N (b.dart.point (1/2))
      let v := N ((otherEnd b ω).dart.point (1/2))
      u.2 = 1 ∧ v.2 = 1 ∧ |u.1-(g-0.02)| ≤ 0.0002 ∧ |v.1-(g+0.02)| ≤ 0.0002 ∧
      (∀ d ∈ b.trace ω, ∀ t : I, ∃ j : Fin 7, entranceBand g j.val (N (d.point t))) := by
  obtain ⟨first, e, hfirst, hlast, hFirstBand, hNear, hLastBand, hFar, hTube⟩ := h
  have he : first = a.dart := Option.some.inj (hfirst.symm.trans (terminal_head?_eq _ _))
  subst first
  let N := entranceNormalizer c ((r : ℝ)+1/2)
  have hsub := entranceUnionCut_subset_square c r g hg
  have hOld : e.tail ∈ square c r := by
    have h' := (reverseStub a ω).head_inside
    rw [reverseStub_dart_of_last _ _ _ hlast, Dart.head_reverse] at h'
    exact hsub h'
  obtain ⟨hstart, hx₁, hy₁⟩ := entrance_top_midpoint c r a.dart (hsub a.head_inside) hNear
  obtain ⟨hfinish, hx₂, hy₂⟩ := entrance_top_midpoint c r e.reverse
    (by simpa only [Dart.head_reverse] using hOld) hFar
  let b := liftCutStub hsub a hstart
  have ht : b.trace ω = a.trace ω := liftCutStub_trace_eq _ _ _ _ _ hlast hfinish
  have hh : (otherEnd b ω).dart = e.reverse := reverseStub_dart_of_last b ω e (ht.symm ▸ hlast)
  refine ⟨b, rfl, ht, ?_⟩
  dsimp only
  rw [hh]
  refine ⟨hy₁,hy₂,?_,?_,?_⟩
  · rw [show (entranceNormalizer c ((r : ℝ)+1/2) (b.dart.point (1/2))).1 =
        (entranceNormalizer c ((r : ℝ)+1/2) (a.dart.point (1/2))).1 from rfl, hx₁]
    exact hFirstBand.1
  · rw [hx₂]
    exact hLastBand.1
  · simpa only [ht] using hTube

end Lorentz.Geometry
