import LorentzMirror.Homogenization.PhysicalCommonWaveTests

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology InnerProductSpace

namespace LorentzMirror.Homogenization

/-- A bounded compactly supported physical test can be read either in
Lebesgue measure or in the common weighted weak extraction space. -/
theorem exists_weightedCompactPairing {d : ℕ}
    (g : Space d → ℂ) (hg : Measurable g) (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hb : ∀ x, ‖g x‖ ≤ C) (hs : ∀ x, R < ‖x‖ → g x = 0) :
    ∃ G : Lp ℂ 2 (physicalCommonWaveMeasure d), ∀ u : Space d → ℂ,
      (∫ x, u x * g x) = ∫ x, u x * G x ∂physicalCommonWaveMeasure d := by
  let ν := physicalCommonWaveMeasure d
  let : IsFiniteMeasure ν := physicalCommonWaveMeasure_finite d
  let W (x : Space d) : ℝ := (physicalCommonWaveWeight d x : ℝ)
  let T (x : Space d) := g x * ((W x)⁻¹ : ℝ)
  have hm : Measurable W := (measurable_physicalCommonWaveWeight d).coe_nnreal_real
  have hmT : Measurable T := hg.mul (Complex.continuous_ofReal.measurable.comp hm.inv)
  have hW x : 0 < W x := by exact_mod_cast physicalCommonWaveWeight_pos d x
  have hBound (x : Space d) : ‖T x‖ ≤ C*(1+R)^((d:ℝ)+1) := by
    by_cases hx : ‖x‖ ≤ R
    · have hi : (W x)⁻¹ ≤ (1+R)^((d:ℝ)+1) := by
        unfold W physicalCommonWaveWeight
        rw [Real.coe_toNNReal _ (Real.rpow_nonneg (by positivity) _),Real.rpow_neg (by positivity),inv_inv]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      rw [show T x = g x * ((W x)⁻¹:ℝ) from rfl,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (hb x) hi (by positivity) hC
    · simp [T,hs x (lt_of_not_ge hx)]
      positivity
  have hLp : MemLp T 2 ν := MemLp.of_bound hmT.aestronglyMeasurable _ (ae_of_all _ hBound)
  refine ⟨hLp.toLp T,fun u => ?_⟩
  calc
    _ = ∫ x, u x * T x ∂ν := by
      change _ = ∫ x, u x * T x ∂physicalCommonWaveMeasure d
      rw [physicalCommonWaveMeasure,integral_withDensity_eq_integral_smul (measurable_physicalCommonWaveWeight d)]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change u x*g x = (W x:ℂ)*(u x*(g x*((W x)⁻¹:ℝ)))
        push_cast
        field_simp [show (W x:ℂ) ≠ 0 by exact_mod_cast (hW x).ne']
        <;> ring
    _ = _ := integral_congr_ae ((MemLp.coeFn_toLp hLp).mono fun x hx => by simp only [hx])

/-- A local extraction of the same physical sequence has the same
compact scalar readouts as its common weighted weak limit. -/
theorem physicalWeakCompactPairing_eq {d : ℕ}
    (V : Set (Space d)) (hV : MeasurableSet V) (hVf : (volume : Measure (Space d)) V ≠ ⊤)
    (E : ℕ → Space d → ℂ) (u : Lp ℂ 2 (physicalCommonWaveMeasure d))
    (hE : ∀ g : Lp ℂ 2 (physicalCommonWaveMeasure d),
      Tendsto (fun j => ∫ x, star (E j x)*g x ∂physicalCommonWaveMeasure d) atTop (𝓝 (inner ℂ u g)))
    (v : Lp ℂ 2 (volume.restrict V)) (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (hEr : ∀ g : Lp ℂ 2 (volume.restrict V),
      Tendsto (fun j => ∫ x, star (E (r j) x)*g x ∂volume.restrict V) atTop (𝓝 (inner ℂ v g)))
    (g : Space d → ℂ) (hg : Measurable g) (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hb : ∀ x, ‖g x‖ ≤ C) (hs : ∀ x, R < ‖x‖ → g x = 0) (hVg : ∀ x ∉ V, g x = 0) :
    (∫ x, g x * u x) = ∫ x, g x * v x := by
  let ν := physicalCommonWaveMeasure d
  let τ := (volume : Measure (Space d)).restrict V
  let : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr hVf
  obtain ⟨G,hG⟩ := exists_weightedCompactPairing (fun x => star (g x))
    (Complex.continuous_conj.measurable.comp hg) C R hC hR
    (fun x => by simpa only [Complex.star_def,Complex.norm_conj] using hb x) (fun x hx => by simp [hs x hx])
  have hg₂ : MemLp (fun x => star (g x)) 2 τ :=
    MemLp.of_bound (Complex.continuous_conj.measurable.comp hg).aestronglyMeasurable C
      (ae_of_all _ fun x => by simpa only [Complex.star_def,Complex.norm_conj] using hb x)
  let g₀ := hg₂.toLp (fun x => star (g x))
  have hg₀ (f : Space d → ℂ) : (∫ x, star (f x) * g₀ x ∂τ) =
      ∫ x, star (f x)*star (g x) := by
    calc
      _ = ∫ x, star (f x)*star (g x) ∂τ :=
        integral_congr_ae ((MemLp.coeFn_toLp hg₂).mono fun x hx => congrArg (fun z => star (f x)*z) hx)
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hVg x hx])
  have hu := (hE G).comp hr
  have hv := hEr g₀
  rw [L2.inner_def] at hu hv
  simp only [RCLike.inner_apply'] at hu hv
  change Tendsto (fun j => ∫ x, star (E (r j) x)*G x ∂ν) atTop (𝓝 (∫ x, star (u x)*G x ∂ν)) at hu
  change Tendsto (fun j => ∫ x, star (E (r j) x)*g₀ x ∂τ) atTop (𝓝 (∫ x, star (v x)*g₀ x ∂τ)) at hv
  have hu₀ : Tendsto (fun j => ∫ x, star (E (r j) x)*star (g x)) atTop
      (𝓝 (∫ x, star (u x)*star (g x))) := by
    rw [hG (fun x => star (u x))]
    exact hu.congr (fun j => (hG (fun x => star (E (r j) x))).symm)
  simp_rw [hg₀] at hv
  have he := tendsto_nhds_unique hu₀ hv
  simp_rw [← star_mul,Complex.star_def,integral_conj] at he
  have hh := (starRingEnd ℂ).injective he
  simpa only [mul_comm] using hh

/-- Convert a bounded real or complex test from the dual `L²` convention
back to the corresponding ordinary scalar integral. -/
theorem weakPhysicalScalarPairing_tendsto {d : ℕ} (τ : Measure (Space d)) [IsFiniteMeasure τ]
    (E : ℕ → Space d → ℂ) (u : Lp ℂ 2 τ)
    (hE : ∀ G : Lp ℂ 2 τ, Tendsto (fun j => ∫ x, star (E j x)*G x ∂τ) atTop (𝓝 (inner ℂ u G)))
    (g : Space d → ℂ) (hg : Measurable g) (C : ℝ) (hb : ∀ x, ‖g x‖ ≤ C) :
    Tendsto (fun j => ∫ x, g x * E j x ∂τ) atTop (𝓝 (∫ x, g x * u x ∂τ)) := by
  have hLp : MemLp (fun x => star (g x)) 2 τ := MemLp.of_bound
    (Complex.continuous_conj.measurable.comp hg).aestronglyMeasurable C
    (ae_of_all _ fun x => by simpa only [Complex.star_def,Complex.norm_conj] using hb x)
  let G := hLp.toLp (fun x => star (g x))
  have h (f : Space d → ℂ) : (∫ x, star (f x)*G x ∂τ) = star (∫ x, g x*f x ∂τ) := by
    rw [Complex.star_def,← integral_conj]
    exact integral_congr_ae ((MemLp.coeFn_toLp hLp).mono fun x hx => by
      change star (f x)* G x = (starRingEnd ℂ) (g x*f x)
      rw [hx]
      exact (star_mul _ _).symm)
  have he := hE G
  rw [L2.inner_def] at he
  simp only [RCLike.inner_apply'] at he
  change Tendsto (fun j => ∫ x, star (E j x)*G x ∂τ) atTop (𝓝 (∫ x, star (u x)*G x ∂τ)) at he
  simp_rw [h] at he
  have hc := (Complex.continuous_conj.tendsto (star (∫ x, g x*u x ∂τ))).comp he
  simpa only [Function.comp_def,Complex.star_def,Complex.conj_conj] using hc

end LorentzMirror.Homogenization
