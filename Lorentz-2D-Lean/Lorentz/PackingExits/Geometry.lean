module

public import Lorentz.LocalCounts
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.PackingExits

/-- The closed geometric square through the half-integer cuts surrounding a lattice square. -/
def cutSquare (c : Vertex) (r : ℕ) : Set Point :=
  Set.Icc ((c.1 : ℝ) - r - 1 / 2) ((c.1 : ℝ) + r + 1 / 2) ×ˢ
    Set.Icc ((c.2 : ℝ) - r - 1 / 2) ((c.2 : ℝ) + r + 1 / 2)

theorem point_mem_cutSquare {c : Vertex} {r : ℕ} {v : Vertex}
    (hv : v ∈ square c r) : Vertex.toPoint v ∈ cutSquare c r := by
  rw [mem_square] at hv
  obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := hv
  have hx₀' : (c.1 : ℝ) - r ≤ v.1 := by exact_mod_cast hx₀
  have hx₁' : (v.1 : ℝ) ≤ c.1 + r := by exact_mod_cast hx₁
  have hy₀' : (c.2 : ℝ) - r ≤ v.2 := by exact_mod_cast hy₀
  have hy₁' : (v.2 : ℝ) ≤ c.2 + r := by exact_mod_cast hy₁
  dsimp [cutSquare, Vertex.toPoint]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The half-integer cuts enclose exactly the intended lattice vertices. -/
theorem vertex_mem_cutSquare_iff (c v : Vertex) (r : ℕ) :
    Vertex.toPoint v ∈ cutSquare c r ↔ v ∈ square c r := by
  refine ⟨?_, point_mem_cutSquare⟩
  intro h
  have hx₀ : 2 * (c.1 - (r : ℤ)) - 1 ≤ 2 * v.1 := by
    have h' : (c.1 : ℝ) - r - 1 / 2 ≤ v.1 := h.1.1
    exact_mod_cast (show 2 * ((c.1 : ℝ) - r) - 1 ≤ 2 * v.1 by linarith)
  have hx₁ : 2 * v.1 ≤ 2 * (c.1 + (r : ℤ)) + 1 := by
    have h' : (v.1 : ℝ) ≤ c.1 + r + 1 / 2 := h.1.2
    exact_mod_cast (show 2 * (v.1 : ℝ) ≤ 2 * ((c.1 : ℝ) + r) + 1 by linarith)
  have hy₀ : 2 * (c.2 - (r : ℤ)) - 1 ≤ 2 * v.2 := by
    have h' : (c.2 : ℝ) - r - 1 / 2 ≤ v.2 := h.2.1
    exact_mod_cast (show 2 * ((c.2 : ℝ) - r) - 1 ≤ 2 * v.2 by linarith)
  have hy₁ : 2 * v.2 ≤ 2 * (c.2 + (r : ℤ)) + 1 := by
    have h' : (v.2 : ℝ) ≤ c.2 + r + 1 / 2 := h.2.2
    exact_mod_cast (show 2 * (v.2 : ℝ) ≤ 2 * ((c.2 : ℝ) + r) + 1 by linarith)
  rw [mem_square]
  omega

private theorem between_bounds {a b lo hi t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc lo hi) (hb : b ∈ Set.Icc lo hi) :
    (1 - t) * a + t * b ∈ Set.Icc lo hi := by
  refine ⟨?_, ?_⟩
  · have h₁ := mul_le_mul_of_nonneg_left ha.1 (sub_nonneg.mpr ht.2)
    have h₂ := mul_le_mul_of_nonneg_left hb.1 ht.1
    nlinarith only [h₁, h₂]
  · have h₁ := mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr ht.2)
    have h₂ := mul_le_mul_of_nonneg_left hb.2 ht.1
    nlinarith only [h₁, h₂]

theorem dartPoint_mem_cutSquare {c : Vertex} {r : ℕ} {e : Dart}
    (htail : e.tail ∈ square c r) (hhead : e.head ∈ square c r)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : e.point t ∈ cutSquare c r := by
  have ha := point_mem_cutSquare htail
  have hb := point_mem_cutSquare hhead
  exact ⟨between_bounds ht ha.1 hb.1, between_bounds ht ha.2 hb.2⟩

private theorem step_coord_bounds (e : Dart) :
    e.tail.1 - 1 ≤ e.head.1 ∧ e.head.1 ≤ e.tail.1 + 1 ∧
    e.tail.2 - 1 ≤ e.head.2 ∧ e.head.2 ≤ e.tail.2 + 1 := by
  rcases e with ⟨⟨x, y⟩, d⟩
  cases d <;> simp [Dart.head, Direction.step] <;> omega

theorem head_mem_double_square_of_tail_mem_core {c : Vertex} {r : ℕ} (hr : 1 ≤ r)
    {e : Dart} (htail : e.tail ∈ square c r) : e.head ∈ square c (2 * r) := by
  have h := step_coord_bounds e
  rw [mem_square] at htail ⊢
  push_cast
  omega

private theorem midpoint_coord_bounds (e : Dart) :
    (e.head.1 : ℝ) - 1 / 2 ≤ (e.point (1 / 2)).1 ∧
    (e.point (1 / 2)).1 ≤ (e.head.1 : ℝ) + 1 / 2 ∧
    (e.head.2 : ℝ) - 1 / 2 ≤ (e.point (1 / 2)).2 ∧
    (e.point (1 / 2)).2 ≤ (e.head.2 : ℝ) + 1 / 2 := by
  obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := step_coord_bounds e
  have hx₀' : (e.tail.1 : ℝ) - 1 ≤ e.head.1 := by exact_mod_cast hx₀
  have hx₁' : (e.head.1 : ℝ) ≤ e.tail.1 + 1 := by exact_mod_cast hx₁
  have hy₀' : (e.tail.2 : ℝ) - 1 ≤ e.head.2 := by exact_mod_cast hy₀
  have hy₁' : (e.head.2 : ℝ) ≤ e.tail.2 + 1 := by exact_mod_cast hy₁
  dsimp [Dart.point, Vertex.toPoint]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The midpoint of any dart starting in the lattice square lies in the clipped square. -/
theorem midpoint_mem_cutSquare {c : Vertex} {r : ℕ} {e : Dart}
    (htail : e.tail ∈ square c r) : e.point (1 / 2) ∈ cutSquare c r := by
  obtain ⟨ha, hb, hc, hd⟩ := (mem_square c e.tail r).mp htail
  obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := step_coord_bounds e
  have hax : (c.1 : ℝ) - r ≤ e.tail.1 := by exact_mod_cast ha
  have hbx : (e.tail.1 : ℝ) ≤ c.1 + r := by exact_mod_cast hb
  have hay : (c.2 : ℝ) - r ≤ e.tail.2 := by exact_mod_cast hc
  have hby : (e.tail.2 : ℝ) ≤ c.2 + r := by exact_mod_cast hd
  have hx₀' : (e.tail.1 : ℝ) - 1 ≤ e.head.1 := by exact_mod_cast hx₀
  have hx₁' : (e.head.1 : ℝ) ≤ e.tail.1 + 1 := by exact_mod_cast hx₁
  have hy₀' : (e.tail.2 : ℝ) - 1 ≤ e.head.2 := by exact_mod_cast hy₀
  have hy₁' : (e.head.2 : ℝ) ≤ e.tail.2 + 1 := by exact_mod_cast hy₁
  change _ ∧ _
  dsimp [cutSquare, Dart.point, Vertex.toPoint]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- An outward crossing meets one of the geometric cuts at its midpoint. -/
theorem midpoint_on_cutSquare_side {c : Vertex} {r : ℕ} {e : Dart}
    (htail : e.tail ∈ square c r) (hhead : e.head ∉ square c r) :
    let p := e.point (1 / 2)
    p ∈ cutSquare c r ∧
      (p.1 = (c.1 : ℝ) - r - 1 / 2 ∨ p.1 = (c.1 : ℝ) + r + 1 / 2 ∨
        p.2 = (c.2 : ℝ) - r - 1 / 2 ∨ p.2 = (c.2 : ℝ) + r + 1 / 2) := by
  refine ⟨midpoint_mem_cutSquare htail, ?_⟩
  have hs := step_coord_bounds e
  rw [mem_square] at htail hhead
  dsimp [Dart.point, Vertex.toPoint]
  by_cases h1 : (e.head.1 : ℤ) ≤ c.1 - (r : ℤ) - 1
  · left
    have ha : (e.head.1 : ℝ) = c.1 - (r : ℝ) - 1 := by
      exact_mod_cast (show (e.head.1 : ℤ) = c.1 - r - 1 by omega)
    have hb : (e.tail.1 : ℝ) = c.1 - (r : ℝ) := by
      exact_mod_cast (show (e.tail.1 : ℤ) = c.1 - r by omega)
    linarith
  by_cases h2 : c.1 + (r : ℤ) + 1 ≤ e.head.1
  · right; left
    have ha : (e.head.1 : ℝ) = c.1 + (r : ℝ) + 1 := by
      exact_mod_cast (show (e.head.1 : ℤ) = c.1 + r + 1 by omega)
    have hb : (e.tail.1 : ℝ) = c.1 + (r : ℝ) := by
      exact_mod_cast (show (e.tail.1 : ℤ) = c.1 + r by omega)
    linarith
  by_cases h3 : (e.head.2 : ℤ) ≤ c.2 - (r : ℤ) - 1
  · right; right; left
    have ha : (e.head.2 : ℝ) = c.2 - (r : ℝ) - 1 := by
      exact_mod_cast (show (e.head.2 : ℤ) = c.2 - r - 1 by omega)
    have hb : (e.tail.2 : ℝ) = c.2 - (r : ℝ) := by
      exact_mod_cast (show (e.tail.2 : ℤ) = c.2 - r by omega)
    linarith
  · right; right; right
    have h4 : c.2 + (r : ℤ) + 1 ≤ e.head.2 := by omega
    have ha : (e.head.2 : ℝ) = c.2 + (r : ℝ) + 1 := by
      exact_mod_cast (show (e.head.2 : ℤ) = c.2 + r + 1 by omega)
    have hb : (e.tail.2 : ℝ) = c.2 + (r : ℝ) := by
      exact_mod_cast (show (e.tail.2 : ℤ) = c.2 + r by omega)
    linarith

/-- Before the midpoint, a dart starting in the lattice square remains between the cuts. -/
theorem dartPoint_before_midpoint_mem {c : Vertex} {r : ℕ} {e : Dart}
    (htail : e.tail ∈ square c r) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    e.point t ∈ cutSquare c r := by
  have h₀ := point_mem_cutSquare htail
  have h₁ := midpoint_mem_cutSquare htail
  have hu : 2 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hx := between_bounds hu h₀.1 h₁.1
  have hy := between_bounds hu h₀.2 h₁.2
  have he (u v : ℝ) : (1 - 2 * t) * u + (2 * t) * ((1 - 1 / 2) * u + (1 / 2) * v) =
      (1 - t) * u + t * v := by ring
  dsimp [cutSquare, Dart.point, Vertex.toPoint] at hx hy ⊢
  rw [he] at hx hy
  exact ⟨hx, hy⟩

private theorem abs_fst_le_distance (p q : Point) : |p.1 - q.1| ≤ euclideanDistance p q := by
  unfold euclideanDistance
  exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

private theorem abs_snd_le_distance (p q : Point) : |p.2 - q.2| ≤ euclideanDistance p q := by
  unfold euclideanDistance
  exact Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- An exit from the radius `2r` lattice square is at least `r` away from every core vertex.
Distances here are from the actual half-integer crossing. -/
theorem distance_to_exit_midpoint {c v : Vertex} {r : ℕ} {e : Dart}
    (hv : v ∈ square c r) (hhead : e.head ∉ square c (2 * r)) :
    (r : ℝ) ≤ euclideanDistance (Vertex.toPoint v) (e.point (1 / 2)) := by
  obtain ⟨hvx₀, hvx₁, hvy₀, hvy₁⟩ := (mem_square c v r).mp hv
  have hvx₀' : (c.1 : ℝ) - r ≤ v.1 := by exact_mod_cast hvx₀
  have hvx₁' : (v.1 : ℝ) ≤ c.1 + r := by exact_mod_cast hvx₁
  have hvy₀' : (c.2 : ℝ) - r ≤ v.2 := by exact_mod_cast hvy₀
  have hvy₁' : (v.2 : ℝ) ≤ c.2 + r := by exact_mod_cast hvy₁
  obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := midpoint_coord_bounds e
  have hx := abs_fst_le_distance (Vertex.toPoint v) (e.point (1 / 2))
  have hy := abs_snd_le_distance (Vertex.toPoint v) (e.point (1 / 2))
  rw [mem_square] at hhead
  by_cases h1 : (e.head.1 : ℤ) ≤ c.1 - 2 * (r : ℤ) - 1
  · have hh : (e.head.1 : ℝ) ≤ c.1 - 2 * (r : ℝ) - 1 := by exact_mod_cast h1
    exact le_trans (by dsimp [Vertex.toPoint]; linarith) ((le_abs_self _).trans hx)
  by_cases h2 : c.1 + 2 * (r : ℤ) + 1 ≤ e.head.1
  · have hh : (c.1 : ℝ) + 2 * (r : ℝ) + 1 ≤ e.head.1 := by exact_mod_cast h2
    exact le_trans (by dsimp [Vertex.toPoint]; linarith) ((neg_le_abs _).trans hx)
  by_cases h3 : (e.head.2 : ℤ) ≤ c.2 - 2 * (r : ℤ) - 1
  · have hh : (e.head.2 : ℝ) ≤ c.2 - 2 * (r : ℝ) - 1 := by exact_mod_cast h3
    exact le_trans (by dsimp [Vertex.toPoint]; linarith) ((le_abs_self _).trans hy)
  have h4 : c.2 + 2 * (r : ℤ) + 1 ≤ e.head.2 := by push_cast at hhead; omega
  have hh : (c.2 : ℝ) + 2 * (r : ℝ) + 1 ≤ e.head.2 := by exact_mod_cast h4
  exact le_trans (by dsimp [Vertex.toPoint]; linarith) ((neg_le_abs _).trans hy)

/-- A crude upper bound sufficient to force an exit from the smaller square. -/
theorem distance_le_of_mem_cutSquare {c : Vertex} {r : ℕ} {p q : Point}
    (hp : p ∈ cutSquare c r) (hq : q ∈ cutSquare c r) :
    euclideanDistance p q ≤ 4 * (r : ℝ) + 2 := by
  have hx : |p.1 - q.1| ≤ 2 * (r : ℝ) + 1 :=
    abs_le.mpr ⟨by linarith [hp.1.1, hq.1.2], by linarith [hp.1.2, hq.1.1]⟩
  have hy : |p.2 - q.2| ≤ 2 * (r : ℝ) + 1 :=
    abs_le.mpr ⟨by linarith [hp.2.1, hq.2.2], by linarith [hp.2.2, hq.2.1]⟩
  have hsqx := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hsqy := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hsqx hsqy
  unfold euclideanDistance
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by positivity, by nlinarith [sq_nonneg (2 * (r : ℝ) + 1)]⟩

end Lorentz.PackingExits
