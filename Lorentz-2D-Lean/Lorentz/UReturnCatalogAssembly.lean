module

public import Lorentz.AllScaleAxialSupply.Means
public import Lorentz.UReturnCatalogLaw

@[expose] public section

namespace Lorentz.Geometry

open MeasureTheory LocalCounts ArmCollisionSums ExactTubeParameters RectangleElongation

/-- The physical mesh `4*2^w` is the exact crossbar destination for
packing index `w+17`. The two packing comparisons give a uniform cost
in either direction across the bounded catalog gap. -/
theorem catalog_mesh_kappa_le (q : ℝ) (hq : 0 < q ∧ q < 1) (B : ℝ)
    (hBack : BackwardPackingBound q hq B) {k w gap : ℕ}
    (hMesh : w ≤ k ∧ k-w ≤ gap) :
    κ q hq k ≤ (max (723 : ℝ) B * (2 : ℝ)^(max gap 17)) * κ q hq (w+17) := by
  have hκ : 0 ≤ κ q hq (w+17) := zero_le_one.trans (one_le_κ q hq _)
  by_cases h : w+17 ≤ k
  · have hGap : k-(w+17) ≤ max gap 17 := by
      have hh := hMesh.2.trans (le_max_left gap 17)
      omega
    have hPow : (2:ℝ)^(k-(w+17)) ≤ (2:ℝ)^(max gap 17) := pow_le_pow_right₀ (by norm_num) hGap
    exact (ForwardPacking.kappa_le_forward q hq h).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) hPow (by positivity) (by positivity)) hκ)
  · have hGap : w+17-k ≤ max gap 17 := by
      have hh := le_max_right gap 17
      have hle := hMesh.1
      omega
    have hPow : (2:ℝ)^(w+17-k) ≤ (2:ℝ)^(max gap 17) := pow_le_pow_right₀ (by norm_num) hGap
    exact (hBack k (w+17) (Nat.le_of_not_ge h)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _) hPow (by positivity) (by positivity)) hκ)

/-- The all-index uniform crossing mean supplies every physical crossbar
in one finite rounded catalog. The permitted geometry of each cut remains
explicit, so the bound applies to both rounded tile catalogs. -/
theorem exists_mesh_catalog_return_tails (q : ℝ) (hq : 0 < q ∧ q < 1) (gap : ℕ) :
    ∃ ζ K : ℝ, 0 < ζ ∧ 0 < K ∧
      ∀ {I : Type} (catalog : Finset I) (k : ℕ) (w : I → ℕ) (near : I → Vertex) (cut : I → Finset Vertex),
        K ≤ κ q hq k →
        (∀ i ∈ catalog, w i ≤ k ∧ k-w i ≤ gap) →
        (∀ i ∈ catalog,
          let m : ℕ := 4*2^(w i)
          lowerUCut (supportingTangentIndex (near i).1 (16*m) * (16*m : ℕ))
            (lowerSupportRow (near i).2 (16*m)) m ⊆ cut i) →
        (∀ i ∈ catalog, ∀ z ∈ cut i, lowerSupportRow (near i).2 (16*(4*2^(w i))) < z.2) →
        ∃ m₀ : ℕ, (ζ/4) * κ q hq k ≤ m₀ ∧
          (iidLaw q hq).real {ω | ∃ i ∈ catalog,
            (lowerReturnStarts (cut i) (near i) (16*(4*2^(w i))) ω).card < m₀} ≤
            (catalog.card : ℝ) * Real.exp (-(ζ * κ q hq k)/1536) := by
  obtain ⟨B, hB, _⟩ := ExactTubeParameters.backwardPackingBound_and_regularAt q hq
  obtain ⟨c, K, R, hc, hK, hR, hMeans⟩ := AllScaleAxialSupply.exists_all_index_axial_means q hq
    (1/100000000) 100 (by norm_num) (by norm_num)
  have hB₀ : 0 ≤ B := by
    have hh := hB 0 0 le_rfl
    simpa using (mul_nonneg_iff_of_pos_right (zero_lt_one.trans_le (one_le_κ q hq 0))).mp
      ((zero_le_one.trans (one_le_κ q hq 0)).trans (by simpa using hh))
  let D := max (723 : ℝ) B * (2 : ℝ)^(max gap 17)
  have hD : 0 < D := mul_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) (by positivity)
  let a := c/D
  have ha : 0 < a := div_pos hc hD
  let ζ := meshReturnFraction q a B gap
  have hζ : 0 < ζ := meshReturnFraction_pos q a B hq ha hB₀ gap
  let threshold := max (K*D) (max 3072 (max (65536/a) (4/ζ)))
  have hThreshold : 0 < threshold := (mul_pos hK hD).trans_le (le_max_left _ _)
  refine ⟨ζ, threshold, hζ, hThreshold, ?_⟩
  intro I catalog k w near cut hKk hMesh hCut hLine
  have hS₁ : 3072 ≤ κ q hq k := (le_max_left _ _).trans ((le_max_right _ _).trans hKk)
  have hS₂ : 65536 ≤ a*κ q hq k := by
    have h := (le_max_left (65536/a) (4/ζ)).trans ((le_max_right (3072 : ℝ) _).trans
      ((le_max_right (K*D) _).trans hKk))
    exact (div_le_iff₀ ha).mp h |>.trans_eq (mul_comm _ _)
  have hS₃ : 4 ≤ ζ*κ q hq k := by
    have h := (le_max_right (65536/a) (4/ζ)).trans ((le_max_right (3072 : ℝ) _).trans
      ((le_max_right (K*D) _).trans hKk))
    exact (div_le_iff₀ hζ).mp h |>.trans_eq (mul_comm _ _)
  apply lowerU_catalog_return_tails catalog q hq B hB₀ hB k gap w near cut a ha hS₁ hS₂ hS₃ hMesh hCut hLine
  intro i hi
  have hCmp : κ q hq k ≤ D*κ q hq (w i+17) := catalog_mesh_kappa_le q hq B hB (hMesh i hi)
  have hKI : K ≤ κ q hq (w i+17) := by
    have h := ((le_max_left (K*D) (max 3072 (max (65536/a) (4/ζ)))).trans hKk).trans hCmp
    by_contra! hh
    rw [mul_comm K D] at h
    exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left hh hD)
  have hm : ExactTubeParameters.crossbarMesh (w i+17) = ((4*2^(w i) : ℕ) : ℤ) := by
    unfold ExactTubeParameters.crossbarMesh
    rw [show w i+17-15 = 2+w i by omega, pow_add]
    norm_num
  obtain ⟨hBounds, hWidth, _, hHeight⟩ := crossbar_box_size (show 15 ≤ w i+17 by omega)
  have hHeight' : (1/100000000 : ℝ)*scale (w i+17) ≤ boxHeight (crossbarBox (w i+17)) := by
    linarith [scale_pos (w i+17)]
  have hcMean := hMeans (w i+17) (crossbarBox (w i+17)) hKI hBounds hWidth hHeight'
    axialDirection (Or.inl rfl) 0
  rw [shiftedBox_zero] at hcMean
  refine (show a*κ q hq k ≤ c*κ q hq (w i+17) by
    have hx := (div_le_iff₀ hD).mpr (hCmp.trans_eq (mul_comm _ _))
    simpa [a, div_mul_eq_mul_div, mul_div_assoc] using mul_le_mul_of_nonneg_left hx hc.le).trans ?_
  refine hcMean.trans_eq (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
  have h := crossbar_template_card (u := w i+17) (R := R) (by omega) hR (mesh := 1) (ε := 0) (by norm_num) ω
  rw [hm] at h
  exact congrArg (fun n : ℕ ↦ (n : ℝ)) (h.trans (lowerUCenterTemplate_card 0 0 _ (by norm_num) ω))

end Lorentz.Geometry
