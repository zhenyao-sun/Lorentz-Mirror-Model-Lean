module

public import Lorentz.ExposureScale

@[expose] public section

namespace Lorentz.Exposure

open MeasureTheory
open scoped ENNReal

/-- The lattice cover for endpoints of wires cut by the square of radius
`R`, with auxiliary entrance squares of radius `r`. -/
def wireCoverCenters (origin : Vertex) (R r : ℕ) : Finset Vertex :=
  (square (0, 0) ((R + 1) / (r / 8 + 1) + 1)).image
    (entranceCellCenter origin (r / 8 + 1))

theorem card_wireCoverCenters_le (origin : Vertex) (R r : ℕ) :
    (wireCoverCenters origin R r).card ≤ (2 * ((R + 1) / (r / 8 + 1) + 1) + 1) ^ 2 := by
  refine Finset.card_image_le.trans_eq ?_
  let l := (R + 1) / (r / 8 + 1) + 1
  change (square (0, 0) l).card = (2 * l + 1) ^ 2
  rw [square, Finset.card_product, Int.card_Icc, pow_two]
  congr 1 <;> omega

private theorem cover_cell_coordinate (s t : ℕ) (ht : 0 < t)
    {v : ℤ} (hv : -(s : ℤ) ≤ v ∧ v ≤ s) :
    -((s / t + 1 : ℕ) : ℤ) ≤ v / (t : ℤ) ∧ v / (t : ℤ) ≤ ((s / t + 1 : ℕ) : ℤ) := by
  have hpos : (0 : ℤ) < t := by exact_mod_cast ht
  have hlow := Int.ediv_le_ediv hpos hv.1
  have hhigh := Int.ediv_le_ediv hpos hv.2
  rw [Int.neg_ediv, Int.sign_eq_one_of_pos hpos] at hlow
  rw [Nat.cast_add, Int.natCast_ediv, Nat.cast_one]
  split at hlow <;> omega

theorem mem_wireCoverCenters_cover {origin v : Vertex} {R r : ℕ}
    (hv : v ∈ square origin (R + 1)) :
    ∃ c ∈ wireCoverCenters origin R r, v ∈ square c (r / 8 + 1) := by
  let t := r / 8 + 1
  let k : Vertex := ((v.1 - origin.1) / (t : ℤ), (v.2 - origin.2) / (t : ℤ))
  have ht : 0 < t := by dsimp [t]; omega
  have hpos : (0 : ℤ) < t := by exact_mod_cast ht
  refine ⟨entranceCellCenter origin t k, Finset.mem_image.mpr ⟨k, ?_, rfl⟩, ?_⟩
  · have h := (mem_square _ _ _).mp hv
    have hx := cover_cell_coordinate (R + 1) t ht (v := v.1 - origin.1) (by omega)
    have hy := cover_cell_coordinate (R + 1) t ht (v := v.2 - origin.2) (by omega)
    simp only [k, mem_square, Int.zero_sub, Int.zero_add]
    exact ⟨hx.1, hx.2, hy.1, hy.2⟩
  · have hx := Int.mul_ediv_add_emod (v.1 - origin.1) (t : ℤ)
    have hy := Int.mul_ediv_add_emod (v.2 - origin.2) (t : ℤ)
    have hx0 := Int.emod_nonneg (v.1 - origin.1) hpos.ne'
    have hy0 := Int.emod_nonneg (v.2 - origin.2) hpos.ne'
    have hxt := Int.emod_lt_of_pos (v.1 - origin.1) hpos
    have hyt := Int.emod_lt_of_pos (v.2 - origin.2) hpos
    change v ∈ square (entranceCellCenter origin t k) t
    simp only [mem_square, entranceCellCenter, k]
    omega

/-- For a specified cut square the wire bound only needs entrance means
on this explicit finite cover of its endpoints. -/
theorem measure_square_has_longWire_le_mean_entrances {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (origin : Vertex) (R : ℕ)
    (active : Ω → Finset Vertex) (field : Ω → Config) (planeActive : Ω → Set Vertex)
    {r : ℕ} (hr : 4 ≤ r) {threshold : ℝ} (hd : 20 * (r : ℝ) ≤ threshold)
    (hcut : ∀ σ, ∀ x ∈ spliceInterior (square origin R) (active σ), x ∉ planeActive σ)
    (B : ℝ≥0∞)
    (hmean : ∀ c ∈ wireCoverCenters origin R r, (∫⁻ σ, ((coreEntranceStarts (square c r)
      (field σ) (square c (r / 2)) (planeActive σ)).card : ℝ≥0∞) ∂μ) ≤ B)
    (hmeas : ∀ c ∈ wireCoverCenters origin R r, MeasurableSet {σ |
      (coreEntranceStarts (square c r) (field σ) (square c (r / 2)) (planeActive σ)).Nonempty}) :
    μ {σ | ∃ (a : WireEnd (square origin R) (active σ)) (u v : ℝ),
      0 ≤ u ∧ v ≤ 1 ∧ a.hasSpan (field σ) u v threshold} ≤
      (((2 * ((R + 1) / (r / 8 + 1) + 1) + 1) ^ 2 : ℕ) : ℝ≥0∞) * B := by
  have cover (σ : Ω) (a : WireEnd (square origin R) (active σ)) :
      ∃ c ∈ wireCoverCenters origin R r,
        (a.lastDart (field σ)).head ∈ square c (r / 8 + 1) :=
    mem_wireCoverCenters_cover (a.lastDart_head_mem_enlarged_square (field σ))
  have hbound := measure_has_longWire_le_mean_entrances μ (square origin R) active field planeActive
    (wireCoverCenters origin R r) hr hcut cover B hmean hmeas
  refine (measure_mono ?_).trans (hbound.trans ?_)
  · intro σ hσ
    obtain ⟨a, u, v, hu, hv, x, hx, y, hy, hspan⟩ := hσ
    exact ⟨a, u, v, hu, hv, x, hx, y, hy, hd.trans hspan⟩
  · have hc := card_wireCoverCenters_le origin R r
    gcongr

end Lorentz.Exposure
