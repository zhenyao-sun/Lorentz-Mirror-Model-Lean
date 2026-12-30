module

public import Lorentz.ProductLaw
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.AxialSeed

open Function MeasureTheory

/-- The lattice reflection used with quarter-turns to normalize the two
orthogonal tilted directions. -/
def reflectVertex : Vertex ≃ Vertex where
  toFun v := (-v.1, v.2)
  invFun v := (-v.1, v.2)
  left_inv v := by simp
  right_inv v := by simp

def reflectDirection : Direction → Direction
  | .east => .west
  | .west => .east
  | .north => .north
  | .south => .south

def reflectDart (d : Dart) : Dart := ⟨reflectVertex d.tail, reflectDirection d.direction⟩

theorem reflect_head (d : Dart) : (reflectDart d).head = reflectVertex d.head := by
  rcases d with ⟨⟨x, y⟩, d⟩
  cases d <;> simp [reflectDart, reflectDirection, reflectVertex, Dart.head, Direction.step] <;> omega

def reflectConfig (ω : Config) : Config := fun x =>
  Pairing.swapTurns (ω (reflectVertex.symm x))

theorem reflect_successor (ω : Config) :
    Semiconj reflectDart (successor ω) (successor (reflectConfig ω)) := by
  intro d
  have hh := reflect_head d
  cases d with
  | mk x dir =>
    have hm (p : Pairing) :
        reflectDirection (p.mate dir.opposite) =
          (Pairing.swapTurns p).mate (reflectDirection dir).opposite := by
      cases p <;> cases dir <;> rfl
    apply Dart.ext
    · exact hh.symm
    · change reflectDirection ((ω (Dart.mk x dir).head).mate dir.opposite) =
        (reflectConfig ω (reflectDart (Dart.mk x dir)).head).mate (reflectDirection dir).opposite
      rw [hh, reflectConfig, Equiv.symm_apply_apply, hm]

theorem iidLaw_reflect (q : ℝ) (hq : 0 < q ∧ q < 1) :
    (iidLaw q hq).map reflectConfig = iidLaw q hq := by
  let e := rotateVertex.trans reflectVertex.symm
  let reindex (ω : Config) : Config := fun x => ω (e x)
  have hindex : Measurable reindex := .of_eval fun x => measurable_pi_apply (e x)
  have hrot : Measurable rotateConfig := .of_eval fun x =>
    (measurable_of_finite Pairing.swapTurns).comp (measurable_pi_apply (rotateVertex.symm x))
  have he : reflectConfig = rotateConfig ∘ reindex := by
    funext ω x
    simp [reflectConfig, rotateConfig, reindex, e]
  rw [he, ← Measure.map_map hrot hindex, iidLaw_reindex q hq e, iidLaw_rotate]

/-- Positive coordinates in the normalized first octant, obtained by
choosing coordinate signs and exchanging the axes when necessary. -/
theorem exists_first_octant (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ x y : ℝ, 0 < x ∧ 0 ≤ y ∧ y ≤ x ∧
      ((x = |a| ∧ y = |b|) ∨ (x = |b| ∧ y = |a|)) := by
  by_cases hab : |b| ≤ |a|
  · refine ⟨|a|, |b|, ?_, abs_nonneg _, hab, Or.inl ⟨rfl, rfl⟩⟩
    rcases h with ha | hb
    · exact abs_pos.mpr ha
    · exact (abs_pos.mpr hb).trans_le hab
  · exact ⟨|b|, |a|, (abs_nonneg _).trans_lt (lt_of_not_ge hab), abs_nonneg _,
      (lt_of_not_ge hab).le, Or.inr ⟨rfl, rfl⟩⟩

/-- In the normalized octant the two linear equations used by the tubes
have directions ((1,m)) and ((-m,1)), including slope zero. -/
theorem first_octant_slope {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hyx : y ≤ x) :
    ∃ m : ℝ, 0 ≤ m ∧ m ≤ 1 ∧ y = m*x ∧ (-y)*1 + x*m = 0 := by
  refine ⟨y / x, div_nonneg hy hx.le, (div_le_one hx).mpr hyx, ?_, ?_⟩
  · field_simp
  · field_simp
    ring

end Lorentz.AxialSeed
