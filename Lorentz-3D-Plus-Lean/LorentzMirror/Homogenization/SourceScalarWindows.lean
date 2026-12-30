import LorentzMirror.Homogenization.SourcePhysicalRootEquation
import LorentzMirror.Homogenization.SourceGlobalCompactEquation
import LorentzMirror.Homogenization.SourceIsotropicMatrixTest
import LorentzMirror.Homogenization.PhysicalRareRootSourceScale

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Retention.ClippedProbeScale
open scoped Classical NNReal ENNReal ContDiff Topology unitInterval Laplacian

namespace LorentzMirror.Homogenization

/-- The isotropic physical diffusivity is the same for all multipliers
and small positive square cut rates. No scalar is chosen from a
particular conditional terminal law. -/
theorem exists_odd_sourceScalarWindows (n : ℕ) :
    ∃ (b : ℕ) (s : ℝ), Odd b ∧ 16*(3^(n+3)+2) ≤ b ∧ 0 < s ∧
      ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] [NeZero b],
    let B := box p
    let L := lineMarkQuota p
    let K := expansionSliceQuota p
    let M := sourceTrailMarkQuota (n+3) p
    let h := s*p*(B:ℝ)
    let v := (root (by omega : 0 < n+3)).2
    let mass := (((n+3:ℕ):ℝ)*terminalEscapeDensity p v : ℝ)
    (∀ (q : Site (n+3)) top, FullBoxWitnessBound q B b top p L K M h (ENNReal.ofReal (p^2))) ∧
    ∀ (rank : State (n+3) → ℕ) (hr : Function.Injective rank),
    ∃ (Q : PhysicalSlope (n+3) →ₗ[ℝ] PhysicalSlope (n+3)) (D : ℝ), 0 ≤ D ∧ 0 < mass ∧
      (∀ k, physicalFluxSymbol Q k = D*∑ i, (k i)^2) ∧
      SourceMassiveWindows (B := B) (b := b) L M K h p mass rank Q := by
  obtain ⟨b,s,ho,hb,hs,hW⟩ := exists_odd_sourceMassiveWindowExtraction n
  refine ⟨b,s,ho,hb,hs,?_⟩
  filter_upwards [hW,physicalRareRoot_budget_eventually (n+3) b (by omega),
    sourceEscape_positive_eventually n,Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)]
    with p hW hBudget hesc hp
  intro Binst binst B L K M h v mass
  obtain ⟨hw,hWindows⟩ := @hW Binst binst
  refine ⟨hw,?_⟩
  intro rank hr
  obtain ⟨Q,hWin⟩ := hWindows rank hr
  obtain ⟨hB,_,hcap,hsize,_⟩ := hBudget
  have hb₀ : 3 ≤ b := by
    have := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))
    omega
  have hh : 0 < h := mul_pos (mul_pos hs hp.1) (by exact_mod_cast (by omega : 0 < B))
  have hsmall : ENNReal.ofReal (p^2) ≤ 1/2 := by
    rw [← show ENNReal.ofReal (1/2 : ℝ) = 1/2 by
      rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [pow_le_pow_left₀ hp.1.le hp.2.le (2:ℕ)]
  have hθ : 0 < terminalEscapeDensity p v := by
    let _ : IsProbabilityMeasure (environmentLaw (n+3) p) := by unfold environmentLaw; infer_instance
    exact ENNReal.toReal_pos hesc.ne' (measure_ne_top _ _)
  have hm : 0 < mass := mul_pos (by positivity) hθ
  let ε (j : ℕ) := ((j:ℝ)+1)⁻¹
  have hε (j : ℕ) : 0 < ε j := by unfold ε; positivity
  have hle (j : ℕ) : ε j ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg j))
  have hlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let rate j := quadraticTerminalCutRate (ε j) (hε j) (hle j)
  obtain ⟨D,hD,hQ,_⟩ := physicalCommonRootSymbol_of_clusterEquation (B := B) hb₀ L K M h p hcap hsize hh
    rate ε hε (fun _ => rfl) hlim rank hr v (ENNReal.ofReal (p^2)) hsmall hw Q mass hm
    (fun k _ r c hr' hc => sourcePhysicalRootEquation_of_windows L M K h p mass rank (by omega : 1 < b)
      hr Q hWin ε hε hle hlim v k r hr' c hc)
  exact ⟨Q,D,hD,hm,hQ,hWin⟩

end LorentzMirror.Homogenization
