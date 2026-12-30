module

public import Lorentz.SupportingGrid

@[expose] public section

namespace Lorentz.Geometry

/-- Outside lattice row of the horizontal support at a minimum ordinate. -/
def lowerSupportRow (z : ℤ) (s : ℕ) : ℤ := -(externalLineIndex (-z) s * (s : ℤ))

/-- A tangential grid column, interpreted as the divider just to its right. -/
noncomputable def tangentCenter (x : ℤ) (s : ℕ) : ℝ :=
  ((supportingTangentIndex x s * (s : ℤ) : ℤ) : ℝ) + 1/2

theorem lowerSupportRow_margin (z : ℤ) (s : ℕ) (hs : 0 < s) :
    (s : ℤ) < z - lowerSupportRow z s ∧ z - lowerSupportRow z s ≤ 2 * (s : ℤ) := by
  have h := externalLineLevel_margin (-z) s hs
  unfold externalLineLevel at h
  unfold lowerSupportRow
  have hA : (s : ℝ) + 1/2 < ((z + externalLineIndex (-z) s * (s : ℤ) : ℤ) : ℝ) := by push_cast at h ⊢; linarith [h.1]
  have hB : ((z + externalLineIndex (-z) s * (s : ℤ) : ℤ) : ℝ) < 2 * (s : ℝ) + 1/2 := by push_cast at h ⊢; linarith [h.2]
  have ha : (s : ℤ) < z + externalLineIndex (-z) s * (s : ℤ) := by
    exact_mod_cast (show (s : ℝ) < ((z + externalLineIndex (-z) s * (s : ℤ) : ℤ) : ℝ) by linarith)
  have hb : z + externalLineIndex (-z) s * (s : ℤ) < 2 * (s : ℤ) + 1 := by
    exact_mod_cast (show ((z + externalLineIndex (-z) s * (s : ℤ) : ℤ) : ℝ) < 2 * (s : ℝ) + 1 by linarith)
  omega

theorem tangentCenter_offset (x : ℤ) (s : ℕ) (hs : 0 < s) :
    0 ≤ (x : ℝ) + 1/2 - tangentCenter x s ∧ (x : ℝ) + 1/2 - tangentCenter x s < s := by
  obtain ⟨ha,hb⟩ := supportingTangentIndex_margin x s hs
  have ha' : (0 : ℝ) ≤ ((x - supportingTangentIndex x s * (s : ℤ) : ℤ) : ℝ) := by exact_mod_cast ha
  have hb' : ((x - supportingTangentIndex x s * (s : ℤ) : ℤ) : ℝ) < s := by exact_mod_cast hb
  push_cast at ha' hb'
  unfold tangentCenter
  push_cast
  exact ⟨by linarith, by linarith⟩

/-- Local coordinates of the rounded U-template at a minimum ordinate. -/
noncomputable def lowerSupportOrigin (near : Vertex) (s : ℕ) : Point :=
  (tangentCenter near.1 s, lowerSupportRow near.2 s)

theorem lowerSupport_near_geometry (near : Vertex) (s : ℕ) (hs : 0 < s) :
    |(near.1 : ℝ) + 1/2 - (lowerSupportOrigin near s).1| ≤ 2 * (s : ℝ) ∧
    (near.2 : ℝ) - (lowerSupportOrigin near s).2 < 21 * (s : ℝ) / 4 ∧
    pointRadius near.toPoint (lowerSupportOrigin near s) ≤ 2 * (s : ℝ) := by
  have hsp : (0 : ℝ) < s := by exact_mod_cast hs
  obtain ⟨hx₀,hx₁⟩ := tangentCenter_offset near.1 s hs
  obtain ⟨hy₀,hy₁⟩ := lowerSupportRow_margin near.2 s hs
  have hy₀' : (s : ℝ) < (near.2 : ℝ) - (lowerSupportRow near.2 s : ℝ) := by exact_mod_cast hy₀
  have hy₁' : (near.2 : ℝ) - (lowerSupportRow near.2 s : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hy₁
  change |(near.1 : ℝ) + 1/2 - tangentCenter near.1 s| ≤ 2 * (s : ℝ) ∧
    (near.2 : ℝ) - (lowerSupportRow near.2 s : ℝ) < 21 * (s : ℝ) / 4 ∧
    max |tangentCenter near.1 s - (near.1 : ℝ)| |(lowerSupportRow near.2 s : ℝ) - (near.2 : ℝ)| ≤ _
  refine ⟨by rw [abs_of_nonneg hx₀]; linarith, by linarith, max_le ?_ ?_⟩
  · exact abs_le.mpr ⟨by linarith, by linarith [show (1 : ℝ) ≤ s by exact_mod_cast hs]⟩
  · exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem dart_midpoint_distance (d : Dart) (v : Vertex) (hv : v = d.tail ∨ v = d.head) :
    pointRadius (d.point (1/2)) v.toPoint ≤ 1/2 := by
  rcases d with ⟨⟨x,y⟩,a⟩
  rcases hv with rfl | rfl <;> cases a <;>
    simp [pointRadius, Dart.point, Dart.head, Direction.step, Vertex.toPoint] <;>
    constructor <;> apply abs_le.mpr <;> constructor <;> ring_nf <;> norm_num

theorem supportTube_midpoint_far_row (near far : Vertex) (s : ℕ) (hs : 0 < s)
    (hspan : near.2 + 8 * (s : ℤ) ≤ far.2) (d : Dart)
    (hm : supportTube (s : ℝ) (d.point (1/2) - lowerSupportOrigin near s)) :
    d.tail.2 ≤ far.2 ∧ d.head.2 ≤ far.2 := by
  have hb : (d.point (1/2)).2 - (lowerSupportOrigin near s).2 ≤ 23 * (s : ℝ) / 4 := by
    rcases hm with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,h⟩
    · exact h
    · exact h
    · have he := (abs_le.mp h).2
      change (d.point (1/2)).2 - (lowerSupportOrigin near s).2 - 11 * (s : ℝ) / 2 ≤ (s : ℝ) / 4 at he
      linarith
  have hrow := (lowerSupportRow_margin near.2 s hs).1
  have hrow' : (s : ℝ) < (near.2 : ℝ) - (lowerSupportOrigin near s).2 := by
    change (s : ℝ) < (near.2 : ℝ) - (lowerSupportRow near.2 s : ℝ)
    exact_mod_cast hrow
  have hspan' : (near.2 : ℝ) + 8 * (s : ℝ) ≤ far.2 := by exact_mod_cast hspan
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have he (v : Vertex) (hv : v = d.tail ∨ v = d.head) : v.2 ≤ far.2 := by
    have hm := (le_max_right _ _).trans (dart_midpoint_distance d v hv)
    have hi := (abs_le.mp hm).2
    change (v.2 : ℝ) - (d.point (1/2)).2 ≤ 1/2 at hi
    exact_mod_cast (show (v.2 : ℝ) ≤ far.2 by linarith)
  exact ⟨he _ (Or.inl rfl), he _ (Or.inr rfl)⟩

/-- Every endpoint of a return bond misses the protected square when the
extremum is far enough from it. This includes the initial and exit darts. -/
theorem supportTube_midpoint_avoids_square_center (center near : Vertex) (s r : ℕ) (hs : 0 < s)
    (hne : (2 * (r : ℝ) ≤ pointRadius center.toPoint near.toPoint)) (hmesh : 12 * (s : ℝ) + 1/2 < r)
    (d : Dart) (hm : supportTube (s : ℝ) (d.point (1/2) - lowerSupportOrigin near s)) :
    d.tail ∉ square center r ∧ d.head ∉ square center r := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hsym (p q : Point) : pointRadius p q = pointRadius q p := by
    unfold pointRadius
    rw [abs_sub_comm q.1, abs_sub_comm q.2]
  have h₁ := pointRadius_triangle center.toPoint near.toPoint (d.point (1/2))
  rw [hsym (d.point (1/2)) near.toPoint] at h₁
  have h₂ := pointRadius_triangle near.toPoint (d.point (1/2)) (lowerSupportOrigin near s)
  have ho := (lowerSupport_near_geometry near s hs).2.2
  have ht : pointRadius (lowerSupportOrigin near s) (d.point (1/2)) ≤ 10 * (s : ℝ) := by
    simpa [pointRadius] using (supportTube_radial (s : ℝ) hs' hm).2
  have he (v : Vertex) (hv : v = d.tail ∨ v = d.head) : v ∉ square center r := by
    intro h
    have hdist := dart_midpoint_distance d v hv
    have htri := pointRadius_triangle center.toPoint (d.point (1/2)) v.toPoint
    rw [hsym v.toPoint (d.point (1/2))] at htri
    have hr : pointRadius center.toPoint v.toPoint ≤ (r : ℝ) := by
      obtain ⟨hx,hx',hy,hy'⟩ := (mem_square center v r).mp h
      change max |(v.1 : ℝ) - center.1| |(v.2 : ℝ) - center.2| ≤ _
      have h₁ : (center.1 : ℝ) - r ≤ v.1 := by exact_mod_cast hx
      have h₂ : (v.1 : ℝ) ≤ center.1 + r := by exact_mod_cast hx'
      have h₃ : (center.2 : ℝ) - r ≤ v.2 := by exact_mod_cast hy
      have h₄ : (v.2 : ℝ) ≤ center.2 + r := by exact_mod_cast hy'
      exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_le.mpr ⟨by linarith, by linarith⟩)
    linarith
  exact ⟨he _ (Or.inl rfl), he _ (Or.inr rfl)⟩

theorem supportTube_midpoint_avoids_square (near : Vertex) (s r : ℕ) (hs : 0 < s)
    (hne : (2 * (r : ℝ) ≤ pointRadius 0 near.toPoint)) (hmesh : 12 * (s : ℝ) + 1/2 < r)
    (d : Dart) (hm : supportTube (s : ℝ) (d.point (1/2) - lowerSupportOrigin near s)) :
    d.tail ∉ square 0 r ∧ d.head ∉ square 0 r :=
  supportTube_midpoint_avoids_square_center 0 near s r hs (by simpa [Vertex.toPoint, pointRadius] using hne) hmesh d hm

end Lorentz.Geometry
