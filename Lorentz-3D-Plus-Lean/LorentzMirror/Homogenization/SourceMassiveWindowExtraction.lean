import LorentzMirror.Homogenization.SourcePhysicalFluxLimit
import LorentzMirror.Homogenization.SourceLocalMassiveEquation
import LorentzMirror.Homogenization.SourceHarmonicObservedRange
import LorentzMirror.Homogenization.PhysicalRareRootSourceScale

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume LorentzMirror.Retention.ClippedProbeScale
open scoped Classical ENNReal NNReal ContDiff BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization

/-- The compact physical weak equation and its simultaneous subsequence
for one source law and one matrix. -/
def SourceMassiveWindows {d B b : ℕ} [NeZero B] [NeZero b]
    (L M K h p mass : ℝ) (rank : State d → ℕ) (Q : PhysicalSlope d →ₗ[ℝ] PhysicalSlope d) : Prop :=
      ∀ (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hle : ∀ j, ε j ≤ 1) (hlim : Tendsto ε atTop (𝓝 0))
        (k : Space d) (ref : Port d) (V : Set (Space d))
        (hV : MeasurableSet V) (hVf : (volume : Measure (Space d)) V ≠ ⊤)
        (Z : ℕ → RootedSignedSample b d → ℂ) (hZ : ∀ j, Measurable (Z j))
        (hZ₁ : ∀ j z, ‖Z j z‖ ≤ 1),
        let τ := (volume : Measure (Space d)).restrict V
        let μ j := rootedSignedLaw b d p (quadraticTerminalCutRate (ε j) (hε j) (hle j))
        let E j := spatialAnchorExpectation (B := B) L M K h rank (μ j) (midpointFourierPayoff k (ε j))
          ref (ε j*(B:ℝ)) (Z j)
        ∃ (r : ℕ → ℕ) (z₀ : ℂ) (u : Lp ℂ 2 τ),
          StrictMono r ∧ (∀ᵐ x ∂τ, ‖u x‖ ≤ 1) ∧ ‖z₀‖ ≤ 1 ∧
          Tendsto (fun j => ∫ z, Z (r j) z ∂μ (r j)) atTop (𝓝 z₀) ∧
          (∀ g : Lp ℂ 2 τ, Tendsto (fun j => ∫ x, star (E (r j) x) * g x ∂τ) atTop (𝓝 (inner ℂ u g))) ∧
          ∀ (φ : Space d → ℝ) (T : SourceCompactFluxBounds φ),
            ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, |φ x| ≤ 1) →
            Metric.closedBall (0 : Space d) (T.R+B) ⊆ V →
            (mass : ℂ) * (∫ x, (φ x:ℂ)*u x) - (∫ x, (sourceMatrixSecondDerivative Q φ x : ℂ)*u x) =
              (mass : ℂ) * z₀ * (∫ x, (φ x:ℂ)*terminalMassPlaneWave k x)

/-- The actual physical extraction solves the weak massive equation on a
fixed bounded chart, against any smooth real test whose translated
support lies in that chart. The same constitutive matrix works at all
frequencies, square rates, and joint-law multipliers. -/
theorem exists_odd_sourceMassiveWindowExtraction (n : ℕ) :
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
    ∃ Q : PhysicalSlope (n+3) →ₗ[ℝ] PhysicalSlope (n+3),
      SourceMassiveWindows (B := B) (b := b) L M K h p mass rank Q := by
  obtain ⟨b,ho,hb,_,s,hs,hsource⟩ := exists_odd_sourcePhysicalFluxCommonExtraction n
  refine ⟨b,s,ho,hb,hs,?_⟩
  filter_upwards [hsource,physicalRareRoot_budget_eventually (n+3) b (by omega),
    sourceEscape_positive_eventually n,Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)]
    with p hsource hbudget hesc hp
  intro Binst binst B L K M h v mass
  obtain ⟨hw,hZeroMom,hmiss,hDisp,hR⟩ := @hsource Binst binst
  refine ⟨hw,?_⟩
  intro rank hr
  let N := B/(12*(n+3))
  let κ := -(2*Real.log p)
  obtain ⟨hB,hN,hcap,hsize,hcost⟩ := hbudget
  have hb₀ : 3 ≤ b := by
    have := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))
    omega
  have hp1 : p ≤ 1 := by linarith [hp.2]
  have hpD : 0 < density p := by rw [density_of_mem ⟨hp.1.le,hp1⟩]; exact hp.1
  have hh : 0 < h := mul_pos (mul_pos hs hp.1) (by exact_mod_cast (by omega : 0 < B))
  have hκ : 0 < κ := by dsimp only [κ]; linarith [Real.log_neg hp.1 (by linarith [hp.2])]
  have hExp : Real.exp (-κ) = p^2 := by
    rw [show -κ = (2:ℕ)*Real.log p by simp [κ],Real.exp_nat_mul,Real.exp_log hp.1]
  have hsmall : ENNReal.ofReal (p^2) ≤ 1/2 := by
    rw [← show ENNReal.ofReal (1/2 : ℝ) = 1/2 by
      rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [pow_le_pow_left₀ hp.1.le hp.2.le (2:ℕ)]
  have hθ : 0 < terminalEscapeDensity p v := by
    let _ : IsProbabilityMeasure (environmentLaw (n+3) p) := by unfold environmentLaw; infer_instance
    exact ENNReal.toReal_pos hesc.ne' (measure_ne_top _ _)
  obtain ⟨hblock,order,coeff,clip,J₀,h₀,H₀,hPull,hExtract⟩ := hR rank hr
  obtain ⟨C,hC,hDisp⟩ := hDisp rank hr
  let A (a : WalkCellPort (n+3) B) i := zeroObservedAffineCoreCoefficient (B := B) L M K h
    (walkCellState 0 a) i (H₀ (walkCellState 0 a) i)
  have hA (a : WalkCellPort (n+3) B) (i : Fin (n+3)) : MemLp (A a i) 2 (zeroObservedLaw b (n+3) p rank) :=
    sourceZeroAffineCoefficient_memLp (B := B) L M K h p rank hr (walkCellState 0 a) i
    (H₀ (walkCellState 0 a) i) (hZeroMom (walkCellState 0 a) i)
  have hMass := zeroWalkRootMass_pos_of_escape (B := B) (b := b) L M K h p rank hr (by omega : 1 < b)
    (by omega : 0 < n+3) hesc hmiss
  obtain ⟨Q,hQ⟩ := exists_sourceHarmonicConstitutiveMap L M K h p rank A hA
    (sourceHarmonicFlux_zero_of_slope_zero hb₀ L M K h p hcap hsize hh rank hr hmiss hMass hblock
      C hC hDisp A hA)
  refine ⟨Q,?_⟩
  unfold SourceMassiveWindows
  intro ε hε hle hlim k ref V hV hVf Z hZ hZ₁ τ μr E
  let rate j := quadraticTerminalCutRate (ε j) (hε j) (hle j)
  let μ := zeroObservedLaw b (n+3) p rank
  haveI : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr hVf
  haveI : IsFiniteMeasure μ := by unfold μ zeroObservedLaw rootedZeroSignedLaw gridDigitLaw markedEnvironmentLaw commonSignLaw; infer_instance
  obtain ⟨r,u,w,z₀,hr',hu,hz₀,hZ₀,hField,hWeak,hSlope,hFlux⟩ :=
    hExtract rate ε hε (fun _ => rfl) hlim k ref V hV hVf Z hZ hZ₁
  let F (v : Space (n+3) × RootedZeroSignedSample b (n+3)) :=
    commonPhysicalPotential (B := B) L M K h ref v.2 (fun a => w (.inl a) v)
  let Δ (j : Fin (n+3)) (v : Space (n+3) × RootedZeroSignedSample b (n+3)) :=
    F v (zeroObservedAnchorSite (B := B) L M K h (anchorCellUnit j) v.2) -
      F v (zeroObservedAnchorSite (B := B) L M K h 0 v.2)
  have hUnit (j : Fin (n+3)) : anchorCellUnit j = Port.displacement (j,true) := by
    ext i
    by_cases hi : i = j <;> simp [anchorCellUnit,Port.displacement,Pi.single_apply,hi]
  have hΔ (j : Fin (n+3)) : Integrable (Δ j) (τ.prod μ) := by
    have hz : HasDerivAt (fun _ : ℝ => (0:ℂ)) 0 0 := hasDerivAt_const _ _
    simpa only [Δ,F,hUnit j] using (hSlope j (fun _ => 0) (fun _ => 0) 0 (LipschitzWith.const _) 0 0 (by simp)
      measurable_const (by simp) (fun _ => hz) (by simp) (by simp)).1
  have hCore : ∀ᵐ z ∂τ.prod μ,
      (∀ y : AmbientCell (n+3) B, (∑ a : Port (n+3), w (.inl (walkCellState 0 (y,a))) z) = 0) ∧
      (∀ q a, w (.inl (shiftState (cellOffset B q) a)) z = w (.inl a) (z.1,shiftZeroObserved (B := B) q z.2)) ∧
      (∀ a, ¬ zeroOutgoing (B := B) L M K h a z.2 → w (.inl a) z = 0) ∧
      (∀ a t, zeroOrientedJoin (B := B) L M K h a t z.2 → w (.inl a) z = F z t.1-F z a.1) :=
    hField.mono fun z hz => ⟨hz.1,fun q a => hz.2.1 q (.inl a),
    fun a ha => hz.2.2.1 a (by simpa [zeroObservedOutgoing,ha]),
    fun a t ht => hz.2.2.2 a t ht.1 ht.2⟩
  have hSlice := ae_sourceHarmonicSlices (B := B) hb₀ L K M h p hcap hsize hh (ENNReal.ofReal (p^2)) hsmall
    hw rank hr hmiss τ (fun a => w (.inl a)) F hCore hΔ
  have hw₂ (a : State (n+3)) : ∀ᵐ x ∂τ, MemLp (fun z => w (.inl a) (x,z)) 2 μ := by
    have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp (w (.inl a))).aestronglyMeasurable).mp (Lp.memLp (w (.inl a)))
    exact hi.prod_right_ae.mono fun x hx =>
      (memLp_two_iff_integrable_sq_norm ((Lp.stronglyMeasurable (w (.inl a))).measurable.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hx
  have hD : ∀ᵐ x ∂τ, ∀ j, Integrable (fun z => Δ j (x,z)) μ := ae_all_iff.mpr fun j => (hΔ j).prod_right_ae
  have hId : ∀ᵐ x ∂τ, ∀ i, ((2*(B:ℝ)^(n+3))⁻¹ : ℝ) • (∑ a : WalkCellPort (n+3) B,
      ∫ z, w (.inl (walkCellState 0 a)) (x,z) * (A a i z : ℂ) ∂μ) =
        sourceComplexConstitutive Q (fun j => (∫ z, Δ j (x,z) ∂μ)/(B:ℂ)) i := by
    filter_upwards [hSlice,ae_all_iff.mpr hw₂,hD] with x hx hwx hDx
    exact sourceConstitutiveIdentity L M K h p rank A hA Q hQ (fun z => F (x,z))
      (fun z a => w (.inl a) (x,z)) hwx hDx hx
  refine ⟨r,z₀,u,hr',hu,hz₀,hZ₀,hWeak,?_⟩
  intro φ T hφ hφc hφ₁ hBall
  have hV' : Metric.closedBall (0 : Space (n+3)) T.R ⊆ V :=
    (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right (Nat.cast_nonneg B) : T.R ≤ T.R+(B:ℝ))).trans hBall
  have hψ (i : Fin (n+3)) (x : Space (n+3)) (hx : x ∉ Metric.closedBall 0 T.R) :
      sourceFluxTestGradient φ i x = 0 := by
    by_contra hn
    exact hx (T.hSupport (sourceFluxTestGradient_tsupport_subset φ i (subset_tsupport _ hn)))
  have hess i j x (hx : x ∉ Metric.closedBall (0 : Space (n+3)) T.R) : sourceFluxTestHessian φ i j x = 0 := by
    by_contra hn
    exact hx (T.hSupport (sourceFluxTestHessian_tsupport_subset φ i j (subset_tsupport _ hn)))
  have hψV i x (hx : x ∉ V) := hψ i x (fun hm => hx (hV' hm))
  have hφs x (hx : x ∉ Metric.closedBall (0 : Space (n+3)) T.R) : φ x = 0 := by
    by_contra hn
    exact hx (T.hSupport (subset_tsupport _ hn))
  have hShift (i j : Fin (n+3)) (l : ℕ) (x : Space (n+3)) (hx : x ∉ V) :
      (sourceFluxTestGradient φ i (x - (ε (r l)*(B:ℝ)) • realSite (Port.displacement (j,true))) : ℂ) = 0 := by
    let e := (ε (r l)*(B:ℝ)) • realSite (Port.displacement (j,true))
    rw [hψ i _]
    · norm_num
    · intro hmem
      apply hx
      apply hBall
      have h₁ : ‖x-e‖ ≤ T.R := by simpa [Metric.mem_closedBall,dist_zero_right,e] using hmem
      have h₂ : ‖e‖ ≤ B := by
        rw [show e = (ε (r l)*(B:ℝ)) • realSite (Port.displacement (j,true)) from rfl,
          norm_smul,norm_realSite_displacement,mul_one]
        rw [Real.norm_of_nonneg (mul_nonneg (hε (r l)).le (Nat.cast_nonneg B))]
        exact mul_le_of_le_one_left (by positivity) (hle _)
      rw [Metric.mem_closedBall,dist_zero_right]
      have h₃ := norm_add_le (x-e) e
      rw [sub_add_cancel] at h₃
      linarith
  have hPairs (i j : Fin (n+3)) :
      (∫ z, (sourceFluxTestGradient φ i z.1 : ℂ) * star (Δ j z / (B:ℂ)) ∂τ.prod μ) =
        ∫ x, (-(sourceFluxTestHessian φ i j x : ℂ)) * star (u x) ∂τ := by
    simpa only [Δ,F,hUnit j] using (hSlope j (fun x => (sourceFluxTestGradient φ i x : ℂ)) (fun x => -(sourceFluxTestHessian φ i j x : ℂ))
      T.C₁ (T.hψLip i) T.B₁ T.B₂ (T.hψBound i)
      ((Complex.continuous_ofReal.measurable.comp (contDiff_sourceFluxTestHessian φ hφ i j).continuous.measurable).neg)
      (fun x => by simpa using T.hessianBound i j x) (hasDerivAt_sourceFluxTest_translate φ hφ i j)
      (fun x hx => by rw [hψV i x hx]; norm_num) (hShift i j)).2
  obtain ⟨W,hW,hFlux⟩ := hFlux φ (hφ.of_le (by simp)) T.M₁ T.M₃ T.Q T.hM₁ T.hM₃
    (sourceFluxTestGradient φ) (fun _ _ => rfl) (fun i => (contDiff_sourceFluxTestGradient φ hφ i).of_le (by simp))
    T.hQ T.C₁ T.C₂ T.B₁ T.B₂ T.R T.hB₁ T.hB₂ T.hR T.hψLip T.hessianLip T.hψBound T.hessianBound
      (fun x hx => ⟨hφs x hx,fun i => hψ i x hx,fun i j => hess i j x hx⟩) hψV
  have hWit (q : Site (n+3)) j : FullBoxWitnessBound q B b j p L K M h (ENNReal.ofReal (Real.exp (-κ))) := by
    rw [hExp]
    exact hw q j
  let boxes (j : ℕ) := (Finset.range j).image (fun k => (Encodable.decode (α := Site (n+3)) k).getD 0)
  have hboxes (x : Site (n+3)) : ∀ᶠ j in atTop, x ∈ boxes j := by
    filter_upwards [eventually_gt_atTop (Encodable.encode x)] with j hj
    apply Finset.mem_image.mpr
    exact ⟨Encodable.encode x,Finset.mem_range.mpr hj,by simp [Encodable.encodek]⟩
  let iTr := transverseAxis (show 2 ≤ n+3 by omega)
  exact sourceLocalMassiveEquation_test (B := B) p hpD hB hb iTr (transverseAxis_ne (by omega))
    L K M N hN h 1 κ one_pos hκ hcap hsize hh (hExp.symm ▸ hsmall) hcost hWit rank hr boxes hboxes
    (ε ∘ r) (fun j => hε (r j)) (fun j => hle (r j)) (hlim.comp hr'.tendsto_atTop) v ref hθ k
    φ hφ hφc hφ₁ T V hV hVf hV' W (by simpa using hW)
    (fun j => Z (r j)) (fun j => hZ (r j)) (fun j => hZ₁ (r j)) z₀ Q A hA u
    (fun a => w (.inl (walkCellState 0 a))) Δ hΔ hId hPairs hZ₀ hWeak hFlux

end LorentzMirror.Homogenization
