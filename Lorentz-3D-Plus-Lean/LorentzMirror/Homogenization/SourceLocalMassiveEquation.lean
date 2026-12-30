import LorentzMirror.Homogenization.SourceConstitutiveIdentity
import LorentzMirror.Homogenization.SourceWeakTerminalMass
import LorentzMirror.Homogenization.SourceCompactFluxTests

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical ENNReal NNReal ContDiff BigOperators Topology

namespace LorentzMirror.Homogenization

variable {n B b : ℕ} [NeZero B] [NeZero b]

/-- The exact real matrix test on the physical Euclidean scale. -/
noncomputable def sourceMatrixSecondDerivative {d : ℕ} (Q : PhysicalSlope d →ₗ[ℝ] PhysicalSlope d)
    (φ : Space d → ℝ) (x : Space d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, Q (physicalSlopeUnit j) i * sourceFluxTestHessian φ i j x

/-- A local massive equation from the actual terminal mass, slope, and
physical flux. The half-volume factors belong to the already matched
physical constitutive coefficients. -/
theorem sourceLocalMassiveEquation_test
    (p : ℝ) (hp : 0 < density p) (hB : 6 ≤ B) (hb : 16*(3^(n+3)+2) ≤ b)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
    (L K M N : ℕ) (hbudget : 2*(n+3)*N + (2*(M+1))*K ≤ B/3+1)
    (h c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hcap : 2*(K:ℝ) < B) (hsize : (K:ℝ)+1 < B) (hpos : 0 < h)
    (hsmallκ : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c+Real.log ((((3*b)^(n+3)+1)^(3^(n+3)) : ℕ) : ℝ) ≤
      (flagLowerMass (n+3) p).toReal*N)
    (witness : ∀ (q : Site (n+3)) top, FullBoxWitnessBound q B b top p L K M h (ENNReal.ofReal (Real.exp (-κ))))
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (boxes : ℕ → Finset (Site (n+3))) (hex : ∀ x, ∀ᶠ j in atTop, x ∈ boxes j)
    (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hle : ∀ j, ε j ≤ 1) (hlim : Tendsto ε atTop (𝓝 0))
    (v ref : Port (n+3)) (hθv : 0 < terminalEscapeDensity p v) (k : Space (n+3))
    (φ : Space (n+3) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφ₁ : ∀ x, |φ x| ≤ 1) (T : SourceCompactFluxBounds φ)
    (V : Set (Space (n+3))) (hV : MeasurableSet V) (hVf : (volume : Measure (Space (n+3))) V ≠ ⊤)
    (hball : Metric.closedBall (0 : Space (n+3)) T.R ⊆ V)
    (W : ℕ → Finset (Site (n+3)))
    (hW : ∀ j (v : NamedCurrentVertex (n+3)), ‖ε j • RootedFluxPairing.vertexPosition v‖ ≤ T.R →
      v ∈ fluxVertexWindow (W j))
    (Z : ℕ → RootedSignedSample b (n+3) → ℂ) (hZ : ∀ j, Measurable (Z j))
    (hZ₁ : ∀ j z, ‖Z j z‖ ≤ 1) (z₀ : ℂ)
    (Q : PhysicalSlope (n+3) →ₗ[ℝ] PhysicalSlope (n+3))
    (A : WalkCellPort (n+3) B → Fin (n+3) → RootedZeroSignedSample b (n+3) → ℝ)
    (hA : ∀ a i, MemLp (A a i) 2 (zeroObservedLaw b (n+3) p rank)) :
    let τ := (volume : Measure (Space (n+3))).restrict V
    let μ := zeroObservedLaw b (n+3) p rank
    let μr j := rootedSignedLaw b (n+3) p (quadraticTerminalCutRate (ε j) (hε j) (hle j))
    let f j := midpointFourierPayoff k (ε j)
    let E j := spatialAnchorExpectation (B := B) L M K h rank (μr j) (f j) ref (ε j*(B:ℝ)) (Z j)
    ∀ (u : Lp ℂ 2 τ) (G : WalkCellPort (n+3) B → Lp ℂ 2 (τ.prod μ))
      (Δ : Fin (n+3) → Space (n+3) × RootedZeroSignedSample b (n+3) → ℂ),
    (∀ j, Integrable (Δ j) (τ.prod μ)) →
    (∀ᵐ x ∂τ, ∀ i, ((2*(B:ℝ)^(n+3))⁻¹ : ℝ) • (∑ a : WalkCellPort (n+3) B,
      ∫ z, G a (x,z) * (A a i z : ℂ) ∂μ) =
        sourceComplexConstitutive Q (fun j => (∫ z, Δ j (x,z) ∂μ)/(B:ℂ)) i) →
    (∀ i j, (∫ s, (sourceFluxTestGradient φ i s.1 : ℂ) * star (Δ j s / (B:ℂ)) ∂τ.prod μ) =
      ∫ x, (-(sourceFluxTestHessian φ i j x : ℂ)) * star (u x) ∂τ) →
    Tendsto (fun j => ∫ z, Z j z ∂μr j) atTop (𝓝 z₀) →
    (∀ g : Lp ℂ 2 τ, Tendsto (fun j => ∫ x, star (E j x) * g x ∂τ) atTop (𝓝 (inner ℂ u g))) →
    Tendsto (fun j => star (∫ z, Z j z * rootedTestedTerminalMass (B := B) L M K h rank
      (W j) (ε j) (f j) φ z ∂μr j)) atTop
      (𝓝 ((2:ℂ)⁻¹ * ((((B:ℝ)^(n+3))⁻¹ : ℝ) • ∑ i, ∑ a : WalkCellPort (n+3) B,
        ∫ z, star (G a z) * ((sourceFluxTestGradient φ i z.1 : ℂ) * star (A a i z.2 : ℂ)) ∂τ.prod μ))) →
    let mass := (((n+3:ℕ):ℝ)*terminalEscapeDensity p v : ℝ)
    (mass : ℂ) * (∫ x, (φ x:ℂ)*u x) - (∫ x, (sourceMatrixSecondDerivative Q φ x : ℂ)*u x) =
      (mass : ℂ) * z₀ * (∫ x, (φ x:ℂ)*terminalMassPlaneWave k x) := by
  intro τ μ μr f E u G Δ hΔ hQ hS hZ₀ hE hFlux mass
  let _ : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr hVf
  let _ : IsFiniteMeasure μ := by unfold μ zeroObservedLaw rootedZeroSignedLaw gridDigitLaw markedEnvironmentLaw commonSignLaw; infer_instance
  let l : Space (n+3) := WithLp.toLp 2 (fun _ => -(T.R+2))
  let U : Space (n+3) := WithLp.toLp 2 (fun _ => T.R+2)
  have hφV x (hx : x ∉ V) : φ x = 0 := by
    by_contra hn
    exact hx (hball (T.hSupport (subset_tsupport _ hn)))
  have hφR x (hx : T.R < ‖x‖) : φ x = 0 := by
    by_contra hn
    have hm := T.hSupport (subset_tsupport _ (show x ∈ Function.support φ from hn))
    simpa [Metric.mem_closedBall,dist_zero_right,not_le.mpr hx] using hm
  have hφBox x (hx : x ∉ terminalMassBox l U) : φ x = 0 := by
    apply hφR
    by_contra! hn
    apply hx
    intro j
    have hj := abs_le.mp ((PiLp.norm_apply_le x j).trans hn)
    change -(T.R+2) ≤ x j ∧ x j < T.R+2
    exact ⟨by linarith [hj.1],by linarith [hj.2]⟩
  let ψ (i : Fin (n+3)) (x : Space (n+3)) := sourceFluxTestGradient φ i x
  have hψm i : Measurable (ψ i) := (contDiff_sourceFluxTestGradient φ hφ i).continuous.measurable
  have hψb i x : |ψ i x| ≤ T.B₁ := by simpa [ψ] using T.hψBound i x
  have hφm : Measurable (fun x => (φ x:ℂ)) := Complex.continuous_ofReal.measurable.comp hφ.continuous.measurable
  have hLp : MemLp (fun x => (φ x:ℂ)) 2 τ := MemLp.of_bound hφm.aestronglyMeasurable 1
    (ae_of_all _ fun x => by simpa using hφ₁ x)
  let g := hLp.toLp (fun x => (φ x:ℂ))
  have hPair : Tendsto (fun j => ∫ x in terminalMassBox l U, star (E j x)*(φ x:ℂ)) atTop
      (𝓝 (∫ x in terminalMassBox l U, star (u x)*(φ x:ℂ))) := by
    have hw (f : Space (n+3) → ℂ) : (∫ x, star (f x) * g x ∂τ) =
        ∫ x in terminalMassBox l U, star (f x)*(φ x:ℂ) := by
      have h₁ : (∫ x, star (f x) * g x ∂τ) = ∫ x, star (f x)*(φ x:ℂ) ∂τ :=
        integral_congr_ae ((MemLp.coeFn_toLp hLp).mono fun x hx => by exact congrArg (fun z : ℂ => star (f x) * z) hx)
      rw [h₁]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hφV x hx]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hφBox x hx])]
    have ht := hE g
    rw [L2.inner_def] at ht
    simp only [RCLike.inner_apply'] at ht
    change Tendsto (fun j => ∫ x, star (E j x)*g x ∂τ) atTop (𝓝 (∫ x, star (u x)*g x ∂τ)) at ht
    simpa only [hw] using ht
  obtain ⟨Cφ,hCφ⟩ := hφ.lipschitzWith_of_hasCompactSupport hφc (by simp)
  have hφI : Integrable (fun x => (φ x:ℂ)) := (Complex.continuous_ofReal.comp hφ.continuous).integrable_of_hasCompactSupport
    (hφc.comp_left (by simp))
  have hMass := sourceWeakTerminalMass_tendsto (B := B) p hp hB hb transverse hne L K M N hbudget h c κ
    hc hκ hcap hsize hpos hsmallκ hcost witness rank hr boxes hex ε hε hle hlim v ref hθv k φ hCφ hφ₁
    T.R T.hR hφR hφI W hW Z hZ hZ₁ z₀ u hZ₀ hPair
  have hId := tendsto_nhds_unique hFlux hMass
  have hCon := sourceWeakFlux_secondDerivative_test τ μ G A hA Q Δ hΔ hQ ψ hψm T.B₁ hψb
    (fun i j x => -(sourceFluxTestHessian φ i j x : ℂ)) u hS
  rw [hCon] at hId
  have he := congrArg (star : ℂ → ℂ) hId
  -- Substitute the real Hessian and remove the test restrictions.
  have hH (i j) (x : Space (n+3)) (hx : x ∉ V) : sourceFluxTestHessian φ i j x = 0 := by
    by_contra hn
    exact hx (hball (T.hSupport (sourceFluxTestHessian_tsupport_subset φ i j (subset_tsupport _ hn))))
  simp only [star_star,star_sum,star_mul,Complex.star_def,Complex.conj_ofReal,
    ← integral_conj,map_neg,Complex.conj_conj,Complex.real_smul,map_sub,map_mul] at he
  have hH₁ i j : (∫ x, -(sourceFluxTestHessian φ i j x:ℂ)*u x ∂τ) =
      -(∫ x, (sourceFluxTestHessian φ i j x:ℂ)*u x) := by
    simp_rw [neg_mul,integral_neg]
    congr 1
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hH i j x hx])
  have hP (F : Space (n+3) → ℂ) : (∫ x in terminalMassBox l U, (φ x:ℂ)*F x) = ∫ x, (φ x:ℂ)*F x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hφBox x hx])
  simp only [hH₁] at he
  change _ = (mass:ℂ) * ((z₀ * ∫ x in terminalMassBox l U, (φ x:ℂ)*terminalMassPlaneWave k x) -
    ∫ x in terminalMassBox l U, (φ x:ℂ)*u x) at he
  rw [hP,hP] at he
  have hHS : (∫ x, (sourceMatrixSecondDerivative Q φ x : ℂ) * u x) =
      ∑ i, ∑ j, (Q (physicalSlopeUnit j) i : ℂ) * (∫ x, (sourceFluxTestHessian φ i j x : ℂ) * u x) := by
    have hI (i j) : Integrable (fun x => (sourceFluxTestHessian φ i j x : ℂ) * u x) := by
      have hLoc := (Lp.memLp u).integrable (by norm_num)
      have hma : AEStronglyMeasurable (fun x => (sourceFluxTestHessian φ i j x : ℂ)) τ :=
        (Complex.continuous_ofReal.measurable.comp
        (contDiff_sourceFluxTestHessian φ hφ i j).continuous.measurable).aestronglyMeasurable
      have hloc' := hLoc.bdd_mul hma (c := T.B₂) (ae_of_all _ fun x => T.hessianBound i j x)
      refine ((integrable_indicator_iff hV).mpr hloc').congr (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ V <;> simp [hx,hH i j x]
    unfold sourceMatrixSecondDerivative
    push_cast
    simp_rw [Finset.sum_mul,mul_assoc]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hI i j).const_mul _))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => (hI i j).const_mul _)]
    simp only [integral_const_mul]
  rw [hHS]
  have hNeg : (∑ i, ∑ j, (-(∫ x, (sourceFluxTestHessian φ i j x:ℂ)*u x)) *
      (Q (physicalSlopeUnit j) i:ℂ)) =
      -(∑ i, ∑ j, (Q (physicalSlopeUnit j) i:ℂ) * ∫ x, (sourceFluxTestHessian φ i j x:ℂ)*u x) := by
    simp only [neg_mul,Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  rw [hNeg] at he
  linear_combination he

end LorentzMirror.Homogenization
