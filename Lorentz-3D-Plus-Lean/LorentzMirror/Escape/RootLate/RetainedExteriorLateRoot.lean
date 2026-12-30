import LorentzMirror.Escape.RootLate.RootLateErrorRates

open Filter
open scoped Topology ENNReal

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

/-- At kinetic cell width, the exact physical short-return radius
fits inside a cell with centred integer coordinate bounds. -/
theorem rootCutoff_fits_centeredCell (Q : LongRootBox d B) {p : ℝ}
    (hp : p ∈ Set.Ioc (0:ℝ) 1) (hH : 4 ≤ -Real.log p)
    (hB : (-Real.log p)^4 ≤ p*B) (hcenter : Q.lo = -Q.hi) :
    ∀ x : Site d, (∀ i, |x i| ≤ (cutoff p : ℤ)) → x ∈ gridRegion Q.low Q.sign B := by
  let H := -Real.log p
  have hlog : Real.log (1/p) = H := by rw [one_div,Real.log_inv]
  have hR := (cutoff_mul_bounds hp.1).2
  rw [hlog] at hR
  have hR' : 2*p*(cutoff p : ℝ)+p ≤ p*B := by
    have hH0 : 4 ≤ H := hH
    have hprod := mul_nonneg (sub_nonneg.mpr hH0) (show 0 ≤ H+4 by linarith)
    have h16 : 16 ≤ H^2 := by nlinarith only [hprod]
    have hh := mul_nonneg (show 0 ≤ H^2-16 by linarith)
      (show 0 ≤ H^2+14 by positivity)
    change H^4 ≤ p*B at hB
    nlinarith only [hR,hB,hp.2,h16,hh]
  have hc : (2*(cutoff p : ℝ)+1) ≤ B := by
    apply le_of_mul_le_mul_left _ hp.1
    nlinarith only [hR']
  have hc' : 2*(cutoff p : ℤ)+1 ≤ (B:ℤ) := by exact_mod_cast hc
  have hh : (cutoff p : ℤ) ≤ Q.hi := by rw [Q.width,hcenter] at hc'; omega
  intro x hx
  apply (Q.coordinateBox x).mpr
  intro i
  obtain ⟨hl,hu⟩ := abs_le.mp (hx i)
  refine ⟨?_,hu.trans hh⟩
  rw [hcenter]
  omega

/-- The fixed-exterior estimate is uniform in the retained exterior,
in the enclosing domain, and in all realized arm arrangements.
Only the finite lower arm-density constant enters the small-p threshold. -/
theorem fixedRetainedExteriorLateRoot_eventually (d : ℕ) (hd : 3 ≤ d)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ B : ℕ,
      (-Real.log p)^4 ≤ p*B → p*B ≤ 2*(-Real.log p)^4 →
      ∀ Q : LongRootBox d B, Q.root = root (by omega : 0 < d) →
      (∀ x : Site d, (∀ i, |x i| ≤ (cutoff p : ℤ)) → x ∈ gridRegion Q.low Q.sign B) →
      ∀ (j : Fin d) (arms : Finset (Row Q.positive j)),
      (∀ r ∈ arms, (gridExteriorLinks Q.low Q.sign Q.exterior Q.keep).move
        (rowPoint Q.positive j
          ((routedPhysicalGrid Q.positive Q.low Q.sign Q.exterior Q.keep Q.keepsInterior).order j)
          r ⟨B-1,by have := Q.positive; omega⟩,
          ((routedPhysicalGrid Q.positive Q.low Q.sign Q.exterior Q.keep Q.keepsInterior).port j).opposite)
            = none) →
      (κ/(p*B))*Fintype.card (Grid d B) ≤ (RoutedRows.groundSites Q.positive j arms).card →
      Coefficient.markedEnvironmentLaw d p (fixedExteriorLateRoot Q p) ≤
        ENNReal.ofReal (C*(-Real.log p)^64*p^2) := by
  obtain ⟨C,hC,herr⟩ := rootLateFourErrors_le d (by omega)
  refine ⟨C,hC,?_⟩
  have hlog : Tendsto (fun p : ℝ => -Real.log p) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ) < 1/3 by norm_num),
    hlog.eventually (eventually_ge_atTop (max (1024*rootResolventConstant d κ+2)
      (max 4 (8*((2*d+4:ℕ):ℝ))))),rootLate_cap_bounds_eventually d,herr]
    with p hp hp1 hlarge hcaps hrate
  intro B hB hB' Q hroot hrad j arms hkill hground
  change 0 < p at hp
  have hp' : p ∈ Set.Ioc (0:ℝ) (1/3) := ⟨hp,hp1.2.le⟩
  have hH1 : 4 ≤ -Real.log p :=
    (le_max_left (4:ℝ) _).trans ((le_max_right _ _).trans hlarge)
  have hHd : 8*((2*d+4:ℕ):ℝ) ≤ -Real.log p :=
    (le_max_right (4:ℝ) _).trans ((le_max_right _ _).trans hlarge)
  have hHs := (mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ -Real.log p by linarith)
    (show 0 ≤ -Real.log p by linarith))
  have hH : 8*((2*d+4:ℕ):ℝ) ≤ Real.log (1/p)^2 := by
    rw [one_div,Real.log_inv]
    nlinarith only [hHd,hHs]
  have hB1 : 1 ≤ p*B := (one_le_pow₀ (by linarith : (1:ℝ) ≤ -Real.log p)).trans hB
  obtain ⟨hrows,hE,hfit,hcap,hroom,hwidth,hhalf⟩ := hcaps B hB hB'
  let P := rootLate_scale Q hp' (by omega : 2 ≤ d) hκ
    ((le_max_left _ _).trans hlarge) hB hB' hB1 j arms hkill hground hcap hroom hwidth hhalf
  exact (fixedExteriorLateRoot_exact_le Q hd hroot P hrad hH hH1 hfit hrows hE le_rfl).trans (hrate B hB)

end LorentzMirror.Escape.RootLate
