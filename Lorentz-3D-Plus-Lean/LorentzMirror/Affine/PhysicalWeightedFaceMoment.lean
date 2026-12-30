import LorentzMirror.Affine.PhysicalScoreError
import LorentzMirror.Moments.ActualProjectionWeightLaw

open MeasureTheory
open scoped Classical

namespace LorentzMirror.Affine

open Moments Retention

/-- A fourth moment of the exact route congestion weight. On an
interior grid link the scale is the maximum of the two actual
retained projection depths; on an exterior link it is the depth
at the single real endpoint. -/
theorem actual_face_route_weight_fourth (d b : ℕ) (hb : 0 < b) (hs : 3 ≤ b^d)
    (κ A : ℝ) (hκ : 0 < κ) (hA : 0 ≤ A) :
    ∃ M : ℝ, ∀ {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] {h : ℕ} {roots : Finset (Site d)}
      (base : Ω → Site d → Prop) (x : FullBottom b h roots) (y : Option (FullBottom b h roots)),
      (∀ z : FullBottom b h roots, z = x ∨ some z = y → ∀ j < h,
        μ.real {o | (tileParent b)^[j] z.val ∉ physicalTileFrontier b h (base o) roots (h-j)} ≤
          A * Real.exp (-κ * (2 ^ j : ℕ))) →
      let left o := sampledProjectionDepth hb hs (base o) x
      let right o := (y.map (sampledProjectionDepth hb hs (base o))).getD 0
      let W o := (b : ℝ)^((2*d+1)*max (left o) (right o))
      (∫ o, (W o)^4 ∂μ) ≤ M := by
  let r := (b : ℝ)^((2*d+1)*4)
  have hb1 : 1 ≤ (b : ℝ) := by exact_mod_cast hb
  have hr : 1 ≤ r := one_le_pow₀ hb1
  obtain ⟨C,hC⟩ := sampledProjectionDepth_weight_integral_le r κ A hr hκ hA
  refine ⟨C + max C 1,?_⟩
  intro Ω _ _ _ μ _ h roots base x y htail left right W
  have hleft := hC μ hb hs base x (htail x (Or.inl rfl))
  have hright : (∫ o, r^(right o) ∂μ) ≤ max C 1 := by
    cases y with
    | none =>
      change (∫ _ : Ω, r^0 ∂μ) ≤ _
      simp
    | some y =>
      exact (hC μ hb hs base y (htail y (Or.inr rfl))).trans (le_max_left _ _)
  have hh (o : Ω) : (W o)^4 = r^(max (left o) (right o)) := by
    dsimp only [W,r]
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  calc
    _ ≤ ∫ o, r^(left o) + r^(right o) ∂μ := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro o
      change W o^4 ≤ r^(left o) + r^(right o)
      rw [hh o]
      exact projectedLink_weight_le r (zero_le_one.trans hr) (left o) (right o)
    _ = _ + _ := integral_add Integrable.of_finite Integrable.of_finite
    _ ≤ _ := add_le_add hleft hright

end LorentzMirror.Affine
