import LorentzMirror.Homogenization.SourceSchwartzCutoffLimit

open Filter MeasureTheory Set
open scoped Classical ContDiff Topology Laplacian BigOperators ENNReal SchwartzMap

namespace LorentzMirror.Homogenization

private theorem sourceLaplacian_eq_hessian_sum {d : ℕ} (f : Space d → ℝ) (hf : ContDiff ℝ ∞ f)
    (x : Space d) : (Δ f) x = ∑ i, sourceFluxTestHessian f i i x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin d) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.basisFun_apply,iteratedFDeriv_two_apply]
  simpa using (sourceFluxTestHessian_eq_second f hf i i x).symm

/-- Compact tests determine the bounded massive equation on all real
Schwartz functions. Cutoff removal uses the actual Euclidean first
and second derivatives and the uniform essential bound on the field. -/
theorem realSchwartzMassiveEquation_of_compact {d : ℕ} (m D : ℝ) (k : Space d) (z : ℂ)
    (u : Space d → ℂ) (hu : AEStronglyMeasurable u volume) (hub : ∀ᵐ x ∂volume, ‖u x‖ ≤ 1)
    (h : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, |φ x| ≤ 1) →
      (m:ℂ)*(∫ x, (φ x:ℂ)*u x) - (D:ℂ)*(∫ x, ((Δ φ) x:ℂ)*u x) =
        (m:ℂ)*z*(∫ x, (φ x:ℂ)*terminalMassPlaneWave k x))
    (g : 𝓢(Space d, ℝ)) :
    (m:ℂ)*(∫ x, (g x:ℂ)*u x) - (D:ℂ)*(∫ x, ((Δ g) x:ℂ)*u x) =
      (m:ℂ)*z*(∫ x, (g x:ℂ)*terminalMassPlaneWave k x) := by
  let f : Space d → ℝ := g
  let M := max ((SchwartzMap.seminorm ℝ 0 0) g) 1
  let a : ℝ := M⁻¹
  have hM : 1 ≤ M := le_max_right _ _
  have ha : 0 < a := inv_pos.mpr (zero_lt_one.trans_le hM)
  let cut (N : ℕ) (x : Space d) := sourceSmoothCutoff N x * f x
  let φ (N : ℕ) (x : Space d) := a * cut N x
  have hf : ContDiff ℝ ∞ f := g.smooth ⊤
  have hcut N : ContDiff ℝ ∞ (cut N) := (sourceSmoothCutoff_contDiff N).mul hf
  have hφ N : ContDiff ℝ ∞ (φ N) := contDiff_const.mul (hcut N)
  have hφc N : HasCompactSupport (φ N) := (sourceSmoothCutoff_compact N).mul_right.mul_left
  have hφb N x : |φ N x| ≤ 1 := by
    have hg := (g.norm_le_seminorm ℝ x).trans (le_max_left _ (1:ℝ))
    rw [Real.norm_eq_abs] at hg
    unfold φ cut
    rw [abs_mul,abs_of_nonneg ha.le,abs_mul,abs_of_nonneg (sourceSmoothCutoff_nonneg N x)]
    have hB := (mul_le_of_le_one_left (abs_nonneg (f x)) (sourceSmoothCutoff_le_one N x)).trans hg
    exact (mul_le_mul_of_nonneg_left hB ha.le).trans_eq (inv_mul_cancel₀ (zero_lt_one.trans_le hM).ne')
  have hEq N : (m:ℂ)*(∫ x, (cut N x:ℂ)*u x) - (D:ℂ)*(∫ x, ((Δ (cut N)) x:ℂ)*u x) =
        (m:ℂ)*z*(∫ x, (cut N x:ℂ)*terminalMassPlaneWave k x) := by
    have h0 := h (φ N) (hφ N) (hφc N) (hφb N)
    have hs x : (Δ (φ N)) x = a*(Δ (cut N)) x := InnerProductSpace.laplacian_smul a
      ((hcut N).contDiffAt.of_le (by simp))
    simp only [hs,φ,Complex.ofReal_mul,mul_assoc,integral_const_mul] at h0
    apply mul_left_cancel₀ (show (a:ℂ) ≠ 0 by exact_mod_cast ha.ne')
    linear_combination h0
  let e (i : Fin d) : Space d := PiLp.single 2 i 1
  let G (i : Fin d) : 𝓢(Space d, ℝ) := LineDeriv.lineDerivOp (e i) g
  have hG (i : Fin d) : (G i : Space d → ℝ) = sourceFluxTestGradient f i := by
    funext x
    exact SchwartzMap.lineDerivOp_apply_eq_fderiv (e i) g x
  have hD₁ (i : Fin d) : Integrable (sourceFluxTestGradient f i) := by
    rw [← hG i]
    exact (G i).integrable (μ := volume)
  have hD₂ (i : Fin d) : Integrable (sourceFluxTestHessian f i i) := by
    have hEq : ((LineDeriv.lineDerivOp (e i) (G i) : 𝓢(Space d, ℝ)) : Space d → ℝ) =
        sourceFluxTestHessian f i i := by
      funext x
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,hG]
      rfl
    rw [← hEq]
    exact (LineDeriv.lineDerivOp (e i) (G i) : 𝓢(Space d, ℝ)).integrable (μ := volume)
  have hfI : Integrable f := g.integrable (μ := volume)
  have hP : AEStronglyMeasurable (terminalMassPlaneWave k) volume := (lipschitz_terminalMassPlaneWave k).continuous.aestronglyMeasurable
  have hL₁ := sourceSchwartzCutoffIntegral_tendsto f hfI u hu hub
  have hL₂ := sourceSchwartzCutoffIntegral_tendsto f hfI (terminalMassPlaneWave k) hP
    (ae_of_all _ fun x => (norm_terminalMassPlaneWave k x).le)
  have hL₃ : Tendsto (fun N => ∫ x, ((Δ (cut N)) x:ℂ)*u x) atTop
      (𝓝 (∫ x, ((Δ f) x:ℂ)*u x)) := by
    have hCoord i := sourceSchwartzCutoffHessian_tendsto f hf hfI i (hD₁ i) (hD₂ i) u hu hub
    have hcI N i : Integrable (fun x => (sourceFluxTestHessian (cut N) i i x:ℂ)*u x) := by
      have hc : HasCompactSupport (cut N) := (sourceSmoothCutoff_compact N).mul_right
      have hHc : HasCompactSupport (sourceFluxTestHessian (cut N) i i) :=
        hc.of_isClosed_subset (isClosed_tsupport _) (sourceFluxTestHessian_tsupport_subset (cut N) i i)
      have hCont := Complex.continuous_ofReal.comp (contDiff_sourceFluxTestHessian _ (hcut N) i i).continuous
      have hI : Integrable (fun x => (sourceFluxTestHessian (cut N) i i x:ℂ)) :=
        hCont.integrable_of_hasCompactSupport (hHc.comp_left Complex.ofReal_zero)
      exact hI.mul_bdd hu hub
    have hfII i : Integrable (fun x => (sourceFluxTestHessian f i i x:ℂ)*u x) :=
      (Complex.ofRealCLM.integrable_comp (hD₂ i)).mul_bdd hu hub
    have hEqc N : (∫ x, ((Δ (cut N)) x:ℂ)*u x) =
        ∑ i, ∫ x, (sourceFluxTestHessian (cut N) i i x:ℂ)*u x := by
      simp_rw [sourceLaplacian_eq_hessian_sum _ (hcut N),Complex.ofReal_sum,Finset.sum_mul]
      exact integral_finsetSum _ fun i _ => hcI N i
    have hEqf : (∫ x, ((Δ f) x:ℂ)*u x) = ∑ i, ∫ x, (sourceFluxTestHessian f i i x:ℂ)*u x := by
      simp_rw [sourceLaplacian_eq_hessian_sum _ hf,Complex.ofReal_sum,Finset.sum_mul]
      exact integral_finsetSum _ fun i _ => hfII i
    simpa only [hEqc,hEqf] using tendsto_finsetSum Finset.univ (fun i _ => hCoord i)
  have hl := (hL₁.const_mul (m:ℂ)).sub (hL₃.const_mul (D:ℂ))
  have hr := hL₂.const_mul ((m:ℂ)*z)
  simpa only [SchwartzMap.laplacian_apply, f] using tendsto_nhds_unique (hl.congr hEq) hr

private theorem schwartzLaplacian_postcomp_real {d : ℕ} (f : 𝓢(Space d, ℂ)) (L : ℂ →L[ℝ] ℝ)
    (x : Space d) : (Δ (f.postcompCLM L)) x = L ((Δ f) x) := by
  let O := EuclideanSpace.basisFun (Fin d) ℝ
  simp only [SchwartzMap.laplacian_apply,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ O,
    map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change iteratedFDeriv ℝ 2 (L ∘ f) x ![O i,O i] = L (iteratedFDeriv ℝ 2 f x ![O i,O i])
  rw [L.iteratedFDeriv_comp_left ((f.smooth 2).contDiffAt) le_rfl]
  rfl

private theorem sourceIntegral_schwartz_real_imag {d : ℕ} (f : 𝓢(Space d, ℂ))
    (U : Space d → ℂ) (hU : AEStronglyMeasurable U volume) (hUb : ∀ᵐ x ∂volume, ‖U x‖ ≤ 1) :
    (∫ x, f x*U x) = (∫ x, ((f x).re:ℂ)*U x) + Complex.I*(∫ x, ((f x).im:ℂ)*U x) := by
  have hr : Integrable (fun x => ((f x).re:ℂ)*U x) :=
    (Complex.ofRealCLM.integrable_comp ((f.postcompCLM Complex.reCLM).integrable (μ := volume))).mul_bdd hU hUb
  have hi : Integrable (fun x => ((f x).im:ℂ)*U x) :=
    (Complex.ofRealCLM.integrable_comp ((f.postcompCLM Complex.imCLM).integrable (μ := volume))).mul_bdd hU hUb
  rw [← integral_const_mul,← integral_add hr (hi.const_mul _)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change f x * U x = ((f x).re : ℂ)*U x + Complex.I*(((f x).im:ℂ)*U x)
    calc
      _ = (((f x).re : ℂ) + ((f x).im : ℂ)*Complex.I)*U x := congrArg (· * U x) (Complex.re_add_im (f x)).symm
      _ = _ := by ring

/-- The global bounded physical solution of the compact massive equation
also solves the tempered equation with the original angular frequency.
The real and imaginary parts of a Schwartz test use the same cutoff. -/
theorem sourceTemperedMassiveEquation_of_compact {d : ℕ} (m D : ℝ) (k : Space d) (z : ℂ)
    (u : Space d → ℂ) (hu : MemLp u ∞ volume) (hub : ∀ᵐ x ∂volume, ‖u x‖ ≤ 1)
    (h : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, |φ x| ≤ 1) →
      (m:ℂ)*(∫ x, (φ x:ℂ)*u x) - (D:ℂ)*(∫ x, ((Δ φ) x:ℂ)*u x) =
        (m:ℂ)*z*(∫ x, (φ x:ℂ)*terminalMassPlaneWave k x)) :
    let U : 𝓢'(Space d, ℂ) := MeasureTheory.Lp.toTemperedDistribution (p := ∞) (hu.toLp u)
    (m:ℂ) • U - (D:ℂ) • Δ U = ((m:ℂ)*z) • physicalPlaneWave ((2*Real.pi)⁻¹ • k) := by
  intro U
  ext f
  change (m:ℂ) * U f - (D:ℂ) * (Δ U) f = ((m:ℂ)*z) * physicalPlaneWave ((2*Real.pi)⁻¹ • k) f
  rw [TemperedDistribution.laplacian_apply_apply,physicalPlaneWave_angular_apply]
  have hu' (f : 𝓢(Space d, ℂ)) : U f = ∫ x, f x * u x := by
    dsimp only [U]
    rw [Lp.toTemperedDistribution_apply]
    exact integral_congr_ae ((MemLp.coeFn_toLp hu).mono fun x hx => by simpa only [smul_eq_mul,hx])
  rw [hu',hu']
  have hp : amplitudePlaneWave k = terminalMassPlaneWave k := by
    funext x
    simp [amplitudePlaneWave,terminalMassPlaneWave,mul_comm]
  rw [hp]
  have hflip : (∫ x, terminalMassPlaneWave k x * f x) = ∫ x, f x * terminalMassPlaneWave k x := by
    simp only [mul_comm]
  rw [hflip]
  have hP : AEStronglyMeasurable (terminalMassPlaneWave k) volume :=
    (lipschitz_terminalMassPlaneWave k).continuous.aestronglyMeasurable
  rw [sourceIntegral_schwartz_real_imag f u hu.aestronglyMeasurable hub,
    sourceIntegral_schwartz_real_imag (Δ f) u hu.aestronglyMeasurable hub,
    sourceIntegral_schwartz_real_imag f (terminalMassPlaneWave k) hP
      (ae_of_all _ fun x => (norm_terminalMassPlaneWave k x).le)]
  have hR := realSchwartzMassiveEquation_of_compact m D k z u hu.aestronglyMeasurable hub h
    (f.postcompCLM Complex.reCLM)
  have hI := realSchwartzMassiveEquation_of_compact m D k z u hu.aestronglyMeasurable hub h
    (f.postcompCLM Complex.imCLM)
  simp only [SchwartzMap.postcompCLM_apply,schwartzLaplacian_postcomp_real,Complex.reCLM_apply] at hR
  simp only [SchwartzMap.postcompCLM_apply,schwartzLaplacian_postcomp_real,Complex.imCLM_apply] at hI
  linear_combination hR + Complex.I * hI

end LorentzMirror.Homogenization
