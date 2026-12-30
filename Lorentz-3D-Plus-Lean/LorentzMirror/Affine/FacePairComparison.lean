import LorentzMirror.Affine.PhysicalBondScore
import LorentzMirror.Affine.NormalizedTrial
import LorentzMirror.Affine.DepthComparison

open scoped Classical BigOperators

namespace LorentzMirror.Affine.CutVolume

open Moments DirectedNetwork

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (O : V.Orientation ω core)

/-- The centered physical face flux is exactly the product average over
two geometric bonds sampled with replacement, including the diagonal. -/
theorem centered_gridFlux_sq_eq_pair (origin : Site d) (B : ℤ)
    (w : V.Arrow ω core O → ℝ) (f : GridFace d) (m : ℝ) (A : Type*) [Fintype A]
    (index : A ≃ ↥(faceBonds V origin B f)) (hA : Fintype.card A ≠ 0) :
    (actualGridFlux V ω core O origin B w f / (Fintype.card A : ℝ) - m)^2 =
      (∑ i : A, ∑ j : A, (bondScore V ω core O w (index i).val - m) *
        (bondScore V ω core O w (index j).val - m)) / (Fintype.card A : ℝ)^2 := by
  let Z (i : A) := bondScore V ω core O w (index i).val
  have he : (∑ i, Z i) = actualGridFlux V ω core O origin B w f := by
    rw [actualGridFlux_eq_sum_bondScore,← Finset.sum_attach (faceBonds V origin B f)]
    exact Equiv.sum_comp index (fun x : ↥(faceBonds V origin B f) => bondScore V ω core O w x.val)
  have hc : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA
  rw [← he,← sq_face_average_eq_pair Z m]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [sub_div, mul_comm _ m,mul_div_assoc,div_self hc,mul_one]

end LorentzMirror.Affine.CutVolume

namespace LorentzMirror.Affine

open Moments DirectedNetwork

variable {Ω A : Type*} [Fintype Ω] [Fintype A] {d : ℕ}
  (V : Ω → Moments.CutVolume d) (ω : Ω → Environment d) (core : Ω → Finset (Site d))
  (O : ∀ o, (V o).Orientation (ω o) (core o))
  (w : ∀ o, (V o).Arrow (ω o) (core o) (O o) → ℝ)
  (origin : Site d) (B : ℤ) (f : CutVolume.GridFace d)
  (index : ∀ o, A ≃ ↥(CutVolume.faceBonds (V o) origin B f)) (center : ℝ)

/-- An actual conditional coupling comparison for the physical flux.
The ideal product is tested on the joint law of the two roots. Zero mean
for the two individual samples alone does not supply the cancellation. -/
theorem physical_face_variance_le_of_pair_coupling
    (hA : Fintype.card A ≠ 0) (μ : Ω → ℝ) (hμ : ∀ o, 0 ≤ μ o)
    (failure : Finset (Ω × (A × A)))
    (ideal : Ω × (A × A) → ℝ)
    (hcenter : (∑ z : Ω × (A × A), (μ z.1 / (Fintype.card A : ℝ)^2) * ideal z) = 0)
    (hagrees : ∀ z ∉ failure,
      (CutVolume.bondScore (V z.1) (ω z.1) (core z.1) (O z.1) (w z.1)
          (index z.1 z.2.1).val - center) *
        (CutVolume.bondScore (V z.1) (ω z.1) (core z.1) (O z.1) (w z.1)
          (index z.1 z.2.2).val - center) = ideal z) :
    let pairWeight (z : Ω × (A × A)) := μ z.1 / (Fintype.card A : ℝ)^2
    let v (o : Ω) (j : A) := CutVolume.bondScore (V o) (ω o) (core o) (O o) (w o)
      (index o j).val - center
    let U (o : Ω) := CutVolume.actualGridFlux (V o) (ω o) (core o) (O o) origin B (w o) f /
      (Fintype.card A : ℝ) - center
    (∑ o, μ o * (U o)^2) ≤
      √((∑ z ∈ failure, pairWeight z) *
        ∑ z, pairWeight z * (v z.1 z.2.1 * v z.1 z.2.2 - ideal z)^2) := by
  let pairWeight (z : Ω × (A × A)) := μ z.1 / (Fintype.card A : ℝ)^2
  let v (o : Ω) (j : A) := CutVolume.bondScore (V o) (ω o) (core o) (O o) (w o)
    (index o j).val - center
  let X (z : Ω × (A × A)) := v z.1 z.2.1 * v z.1 z.2.2
  let U (o : Ω) := CutVolume.actualGridFlux (V o) (ω o) (core o) (O o) origin B (w o) f /
    (Fintype.card A : ℝ) - center
  have hmass : (∑ z, pairWeight z * X z) = ∑ o, μ o * (U o)^2 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro o _
    change (∑ j : A × A, (μ o / (Fintype.card A : ℝ)^2) * (v o j.1 * v o j.2)) =
      μ o * (U o)^2
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    rw [CutVolume.centered_gridFlux_sq_eq_pair (V o) (ω o) (core o) (O o) origin B (w o) f
      center A (index o) hA]
    change _ * (∑ i, ∑ j, v o i * v o j) = _
    ring
  have hnonneg (z : Ω × (A × A)) : 0 ≤ pairWeight z := div_nonneg (hμ _) (sq_nonneg _)
  have h := sq_coupling_mean_bound failure pairWeight X ideal hnonneg hagrees
  rw [Finset.sum_sub_distrib,hmass,show (∑ z, pairWeight z * ideal z) = 0 from hcenter, sub_zero] at h
  have hs := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (Finset.sum_nonneg fun o _ => mul_nonneg (hμ o) (sq_nonneg _))] at hs
  exact hs

/-- Convert the two-root estimate into the weighted face variance used
in the normalized dual budget. The physical flux and the routing
weight may depend on the same sample. -/
theorem physical_weighted_face_variance_le {Ω : Type*} [Fintype Ω] {d : ℕ}
    (V : Ω → Moments.CutVolume d) (ω : Ω → Environment d) (core : Ω → Finset (Site d))
    (O : ∀ o, (V o).Orientation (ω o) (core o))
    (w : ∀ o, (V o).Arrow (ω o) (core o) (O o) → ℝ)
    (origin : Site d) (B : ℤ) (f : CutVolume.GridFace d) (area center : ℝ)
    (μ W : Ω → ℝ) (hμ : ∀ o, 0 ≤ μ o)
    (M J δ H : ℝ)
    (hW : (∑ o, μ o * (W o)^4) ≤ M)
    (hfourth : (∑ o, μ o *
      (CutVolume.actualGridFlux (V o) (ω o) (core o) (O o) origin B (w o) f / area - center)^4) ≤ J)
    (hpair : (∑ o, μ o *
      (CutVolume.actualGridFlux (V o) (ω o) (core o) (O o) origin B (w o) f / area - center)^2) ≤ √(δ * H)) :
    (∑ o, μ o * W o *
      (CutVolume.actualGridFlux (V o) (ω o) (core o) (O o) origin B (w o) f / area - center)^2) ≤
      √(√M * √J) * √(√(δ * H)) := by
  let U (o : Ω) :=
    CutVolume.actualGridFlux (V o) (ω o) (core o) (O o) origin B (w o) f / area - center
  have h := weighted_face_variance_le μ W U hμ
  refine h.trans (mul_le_mul ?_ (Real.sqrt_le_sqrt hpair) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  apply Real.sqrt_le_sqrt
  exact mul_le_mul (Real.sqrt_le_sqrt hW) (Real.sqrt_le_sqrt hfourth)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end LorentzMirror.Affine
