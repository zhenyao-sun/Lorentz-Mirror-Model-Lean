import LorentzMirror.Affine.PhysicalGridFlux

open scoped Classical BigOperators

namespace LorentzMirror.Affine.CutVolume

open Moments DirectedNetwork

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (O : V.Orientation ω core)

local notation "G" => V.directed ω core O

/-- Normalize the physical face contribution using the same (p|V|)
as the physical affine energy. The face-area factors cancel against
the retained test estimate once the volume factors are inserted. -/
theorem normalized_face_action_le {R : Type*} [Fintype R]
    (origin : Site d) (B : ℤ) (hB : 0 < B)
    (w : V.Arrow ω core O → ℝ) (test : Site d → ℝ)
    (n : R → ℕ) (rowSite : R → ℕ → Site d) (axis : R → Fin d)
    (step : ∀ r j, j < n r → rowSite r (j+1) = rowSite r j + Port.displacement (axis r,true))
    (outer₁ : ∀ r, test (rowSite r 0) = 0) (outer₂ : ∀ r, test (rowSite r (n r)) = 0)
    (index : (Σ r : R, Fin (n r)) ↪ GridFace d)
    (hindex : ∀ i, index i = (rowSite i.1 i.2,axis i.1))
    (cover : CoversGridFlux V ω core O origin B (Finset.univ.map index))
    (mean : R → ℝ) (weight : (Σ r : R, Fin (n r)) → ℝ) (hw : ∀ i, 0 < weight i)
    (p m area cells κ E : ℝ) (ha : 0 < area) (hm : 0 < m) (hc : 0 < cells)
    (hvol : p * V.sites.card = m * area * cells)
    (henergy : (∑ i, (faceDrop test (index i))^2 / weight i) ≤ κ * (m / area) * E) :
    (∑ e ∈ (G).regularEdges, w e *
        (siteTest V origin B test (V.tail ω core e.val) -
          siteTest V origin B test (V.head ω core e.val)))^2 / (p * V.sites.card) ≤
      (κ * ((∑ i, weight i *
        (actualGridFlux V ω core O origin B w (index i) / area - mean i.1)^2) / cells)) * E := by
  rw [hvol]
  have h := centered_actualGridFlux_sq_le V ω core O origin B hB w test n rowSite axis step
    outer₁ outer₂ index hindex cover (fun r => area * mean r) weight hw
  let S := ∑ i, weight i * (actualGridFlux V ω core O origin B w (index i) - area * mean i.1)^2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
  have he := h.trans (mul_le_mul_of_nonneg_left henergy hS)
  apply (div_le_iff₀ (by positivity : 0 < m * area * cells)).2
  refine he.trans_eq ?_
  have hscale : S = area^2 * ∑ i, weight i *
      (actualGridFlux V ω core O origin B w (index i) / area - mean i.1)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp
  change S * (κ * (m / area) * E) = _
  rw [hscale]
  field_simp

end LorentzMirror.Affine.CutVolume
