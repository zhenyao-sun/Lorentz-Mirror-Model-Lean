import LorentzMirror.Homogenization.PhysicalFluxSourceFromResolvent
import LorentzMirror.Homogenization.PhysicalFluxSourceInputs
import LorentzMirror.Homogenization.ZeroWalkDisplacementBound
import LorentzMirror.Homogenization.SignedErgodicity.SourceBlockAverage

open MeasureTheory Filter Set
open scoped Classical BigOperators ENNReal NNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention LorentzMirror.Moments.CutVolume
open LorentzMirror.Retention.ClippedProbeScale

private theorem exists_fluxRankWindows {d : ℕ} (rank : State d → ℕ) (hr : Function.Injective rank) :
    ∃ S : ℕ → Finset (State d), ∀ a, ∀ᶠ n in atTop, a ∈ S n := by
  let f (m : ℕ) : Option (State d) :=
    if he : ∃ a, rank a = m then some he.choose else none
  have hkey (m : ℕ) (a : State d) (ha : a ∈ f m) : rank a = m := by
    change f m = some a at ha
    unfold f at ha
    by_cases he : ∃ t, rank t = m
    · rw [dif_pos he] at ha
      rw [← Option.some.inj ha]
      exact he.choose_spec
    · rw [dif_neg he] at ha
      cases ha
  have hf (m m' : ℕ) (a : State d) (ha : a ∈ f m) (ha' : a ∈ f m') : m = m' :=
    (hkey m a ha).symm.trans (hkey m' a ha')
  let S n := (Finset.range n).filterMap f hf
  refine ⟨S,fun a => ?_⟩
  filter_upwards [eventually_gt_atTop (rank a)] with n hn
  apply (Finset.mem_filterMap f).mpr
  refine ⟨rank a,Finset.mem_range.mpr hn,?_⟩
  have he : ∃ t, rank t = rank a := ⟨a,rfl⟩
  unfold f
  rw [dif_pos he,hr he.choose_spec]

/-- At the original source scales, (31) and (32) hold on one common
extraction for every admissible compact test. The zero-cut affine
current and physical terminal readout are on the unchanged law. -/
theorem exists_odd_sourcePhysicalFluxCommonExtraction (n : ℕ) :
    ∃ b : ℕ, Odd b ∧ 16*(3^(n+3)+2) ≤ b ∧ 4*(n+3)*(12+30*(n+6)) < b ∧ ∃ s : ℝ, 0 < s ∧
      ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] [NeZero b],
    let B : ℕ := box p
    let L := lineMarkQuota p
    let K := expansionSliceQuota p
    let M := sourceTrailMarkQuota (n+3) p
    let h := s*p*(B:ℝ)
    (∀ (a : Site (n+3)) top, FullBoxWitnessBound a B b top p L K M h (ENNReal.ofReal (p^2))) ∧
    (∀ (a : State (n+3)) (i : Fin (n+3)),
      (∫⁻ z, ENNReal.ofReal (|zeroGeometryDisplacement (B := B) L M K h a i z|^2)
        ∂(gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p)) < ∞) ∧
    (∀ a : State (n+3), ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0) ∧
    (∀ (rank : State (n+3) → ℕ) (hr : Function.Injective rank),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
        let D (w : ZeroWalkHistory b (n+3) B j) :=
          realSite (zeroWalkHistoryPosition L M K h j w) -
            realSite (walkCellSite B 0 (zeroWalkHistoryStart j w).2)
        let μ := zeroWalkFinitePathLaw (b := b) (B := B) L M K h p rank hr true j
        Integrable (fun w => ‖D w‖^2) μ ∧ ∫ w, ‖D w‖^2 ∂μ ≤ C * j) ∧
    ∀ (rank : State (n+3) → ℕ) (hr : Function.Injective rank),
    LatticeBlockMeanConclusions (zeroObservedLaw b (n+3) p rank) (shiftZeroObserved (B := B)) ∧
    ∃ (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ)
      (J₀ : State (n+3) → Fin (n+3) → Lp ℝ 2 (rootedZeroSignedLaw b (n+3) p)),
      (∀ a i, Tendsto (fun l => eLpNorm ((clipIncidenceCurrent (clip l) ∘
        rootedZeroPolynomialAt (B := B) L M K h rank a i (order l) (coeff l)) - (J₀ a i : _ → ℝ))
          2 (rootedZeroSignedLaw b (n+3) p)) atTop (𝓝 0)) ∧
    ∃ H₀ : State (n+3) → Fin (n+3) → Lp ℝ 2 (zeroObservedLaw b (n+3) p rank),
      (∀ a i, H₀ a i ∘ observeZeroSigns rank =ᵐ[rootedZeroSignedLaw b (n+3) p] J₀ a i) ∧
    ∀ (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hrate : ∀ l, (rates l : ℝ) = (ε l)^2)
      (hlim : Tendsto ε atTop (𝓝 0)) (k : Space (n+3)) (ref : Port (n+3))
      (V : Set (Space (n+3))) (hV : MeasurableSet V) (hVf : (volume : Measure (Space (n+3))) V ≠ ⊤)
      (Z : ℕ → RootedSignedSample b (n+3) → ℂ) (hZ : ∀ l, Measurable (Z l)) (hZb : ∀ l z, ‖Z l z‖ ≤ 1),
    let τ := (volume : Measure (Space (n+3))).restrict V
    let ν := τ.prod (zeroObservedLaw b (n+3) p rank)
      ∃ (r : ℕ → ℕ) (u : Lp ℂ 2 τ) (w : PhysicalDart (n+3) → Lp ℂ 2 ν)
      (z₀ : ℂ),
      StrictMono r ∧ (∀ᵐ x ∂τ, ‖u x‖ ≤ 1) ∧ ‖z₀‖ ≤ 1 ∧
      Tendsto (fun l => ∫ z, Z (r l) z ∂rootedSignedLaw b (n+3) p (rates (r l))) atTop (𝓝 z₀) ∧
      (∀ᵐ v ∂ν, (∀ y : AmbientCell (n+3) B, (∑ a : Port (n+3), w (.inl (walkCellState 0 (y,a))) v) = 0) ∧
        (∀ q a, w (shiftDart (cellOffset B q) a) v = w a (v.1,shiftZeroObserved (B := B) q v.2)) ∧
        (∀ a, zeroObservedOutgoing (B := B) L M K h a v.2 = false → w (.inl a) v = 0) ∧
        (∀ s t, zeroOutgoing (B := B) L M K h s v.2 →
          observedZeroEndpoint (B := B) L M K h s v.2 = some (.inl t) →
            w (.inl s) v =
              commonPhysicalPotential (B := B) L M K h ref v.2 (fun a => w (.inl a) v) t.1 -
              commonPhysicalPotential (B := B) L M K h ref v.2 (fun a => w (.inl a) v) s.1)) ∧
      (∀ g : Lp ℂ 2 τ, Tendsto (fun l => ∫ x,
        star (spatialAnchorExpectation (B := B) L M K h rank (rootedSignedLaw b (n+3) p (rates (r l)))
          (midpointFourierPayoff k (ε (r l))) ref (ε (r l)*B) (Z (r l)) x) * g x ∂τ)
        atTop (𝓝 (inner ℂ u g))) ∧
      (∀ (i : Fin (n+3)) (χ Dχ : Space (n+3) → ℂ) (C : ℝ≥0) (hχ : LipschitzWith C χ)
        (Mχ MD : ℝ) (hχb : ∀ x, ‖χ x‖ ≤ Mχ) (hDχ : Measurable Dχ) (hDχb : ∀ x, ‖Dχ x‖ ≤ MD)
        (hderiv : ∀ x, HasDerivAt (fun t : ℝ => χ (x - t • realSite (Port.displacement (i,true)))) (Dχ x) 0)
        (hs : ∀ x ∉ V, χ x = 0)
        (hss : ∀ l x, x ∉ V → χ (x - (ε (r l) * (B : ℝ)) • realSite (Port.displacement (i,true))) = 0),
        let F (v : Space (n+3) × RootedZeroSignedSample b (n+3)) :=
          commonPhysicalPotential (B := B) L M K h ref v.2 (fun a => w (.inl a) v)
        let Δ v := F v (zeroObservedAnchorSite (B := B) L M K h (Port.displacement (i,true)) v.2) -
          F v (zeroObservedAnchorSite (B := B) L M K h 0 v.2)
        Integrable Δ ν ∧ (∫ v, χ v.1 * star (Δ v / (B : ℂ)) ∂ν) = ∫ x, Dχ x * star (u x) ∂τ) ∧
      ∀ (φ : Space (n+3) → ℝ) (hφ : ContDiff ℝ 3 φ) (M₁ M₃ Q : ℝ)
    (hM₁ : ∀ x, ‖fderiv ℝ φ x‖ ≤ M₁) (hM₃ : ∀ x, ‖iteratedFDeriv ℝ 3 φ x‖ ≤ M₃)
    (ψ : Fin (n+3) → Space (n+3) → ℝ)
    (hψ : ∀ i x, ψ i x = fderiv ℝ φ x (PiLp.single 2 i 1))
    (hψdiff : ∀ i, ContDiff ℝ 2 (ψ i)) (hQ : ∀ i x, ‖iteratedFDeriv ℝ 2 (ψ i) x‖ ≤ Q)
    (C₁ C₂ : ℝ≥0) (B₁ B₂ R : ℝ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hR : 0 ≤ R)
    (hψLip : ∀ i, LipschitzWith C₁ (fun x => (ψ i x : ℂ)))
    (hessianLip : ∀ i j, LipschitzWith C₂ (fun x => (fderiv ℝ (ψ i) x (PiLp.single 2 j 1) : ℂ)))
    (hψBound : ∀ i x, ‖(ψ i x : ℂ)‖ ≤ B₁)
    (hessianBound : ∀ i j x, ‖(fderiv ℝ (ψ i) x (PiLp.single 2 j 1) : ℂ)‖ ≤ B₂)
    (hSupport : ∀ x ∉ Metric.closedBall (0 : Space (n+3)) R, φ x = 0 ∧
      (∀ i, ψ i x = 0) ∧ ∀ i j, fderiv ℝ (ψ i) x (PiLp.single 2 j 1) = 0)
    (hψV : ∀ i x, x ∉ V → ψ i x = 0),
      (∃ W : ℕ → Finset (Site (n+3)),
      (∀ l (v : NamedCurrentVertex (n+3)), ‖ε (r l) • RootedFluxPairing.vertexPosition v‖ ≤ R →
        v ∈ fluxVertexWindow (W l)) ∧
      Tendsto (fun l => star (∫ z, Z (r l) z * rootedTestedTerminalMass (B := B) L M K h rank
        (W l) (ε (r l)) (midpointFourierPayoff k (ε (r l))) φ z ∂rootedSignedLaw b (n+3) p (rates (r l))))
        atTop (𝓝 ((2:ℂ)⁻¹ * ((((B : ℝ)^(n+3))⁻¹ : ℝ) • ∑ i, ∑ t : WalkCellPort (n+3) B,
          ∫ z, star (w (.inl (walkCellState 0 t)) z) *
            ((ψ i z.1 : ℂ) * star (zeroObservedAffineCoreCoefficient (B := B) L M K h
              (walkCellState 0 t) i (H₀ (walkCellState 0 t) i) z.2 : ℂ)) ∂ν)))) := by
  obtain ⟨b,hodd,hb,hb',s,hs,witness⟩ := exists_odd_momentFullBoxWitnessBound n
  have hb₀ : 3 ≤ b := by
    have := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))
    omega
  obtain ⟨hη,hCov⟩ := fullBoxCovarianceScale_eventually n b 2 s (by norm_num) hs hb'
  refine ⟨b,hodd,hb,hb',s,hs,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num),witness,hCov,
    fullBoxJumpScale_eventually (n+3) b (by omega),
    sourceRootedCurrents_with_jumpSquare_of_witness n b hb hb' s hs witness,
    sourceZeroWalk_displacement_bound_of_witness n b hb hb' s hs witness,
    sourceFluxDepartureArrivalFourthMoment_eventually n b hb s witness]
      with p hp hW hC hGeom hSource hDisp hMom
  intro hB hb'
  intro B L K M h
  obtain ⟨hZeroMom,hmiss,hCurrent,_⟩ := @hSource hB hb'
  refine ⟨fun a top => @hW a top hB,hZeroMom,hmiss,@hDisp hB hb',?_⟩
  intro rank hr
  have hp' : 0 < p := hp.1
  obtain ⟨A,hA,hMom⟩ := @hMom hB hb'
  obtain ⟨hK,hslope,hface,_⟩ := hC
  have hcap : 2*(K : ℝ) < B := by
    obtain ⟨hBlarge,hKlarge,_⟩ := hGeom
    change 24*(n+3) ≤ B at hBlarge
    change 12*(lineMarkQuota p+1)*K ≤ B at hKlarge
    have hK' : 12*K ≤ B := by
      exact (Nat.mul_le_mul_right K (by omega : 12 ≤ 12*(lineMarkQuota p+1))).trans hKlarge
    exact_mod_cast (show 2*K < B by omega)
  have hsize : (K : ℝ)+1 < B := by
    have hBlarge : 24*(n+3) ≤ B := hGeom.1
    have hcap' : 2*K < B := by exact_mod_cast hcap
    exact_mod_cast (show K+1 < B by omega)
  have hh : 0 < h := by
    change 2*((n+3 : ℕ) : ℝ) < h at hslope
    exact lt_trans (by positivity) hslope
  have hρ : ENNReal.ofReal (p^2) ≤ 1/2 := by
    rw [← show ENNReal.ofReal (1/2 : ℝ) = (1/2 : ℝ≥0∞) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [pow_le_pow_left₀ hp.1.le hp.2.le (2:ℕ)]
  have hblock : LatticeBlockMeanConclusions (zeroObservedLaw b (n+3) p rank) (shiftZeroObserved (B := B)) := by
    apply observedZero_blockMeans p rank hr
    intro E hE hInv
    let axis := transverseAxis (show 2 ≤ n+3 by omega)
    exact observedZero_invariant_aeconst (B := B) p h 0 hb₀ L K M hK hslope hface hη
      axis (transverseAxis_ne (show 2 ≤ n+3 by omega)) hmiss rank hr E hE hInv
  obtain ⟨order,coeff,clip,J₀,hClip,h₀,_,δ,hδ,hJ⟩ := hCurrent rank hr
  obtain ⟨H₀,hPull,_,_⟩ := stationaryZeroCurrent_of_rooted_limit (B := B)
    L M K h rank hr p (by omega : 1 < b) order coeff clip hClip J₀ h₀
  have hH₀ (a i) : H₀ a i ∘ observeZeroSigns rank =ᵐ[rootedZeroSignedLaw b (n+3) p] J₀ a i := by
    rw [← hPull a i]
    exact (Lp.coeFn_compMeasurePreserving _ (observeZeroSigns_preserves p rank hr)).symm
  refine ⟨hblock,order,coeff,clip,J₀,h₀,H₀,hH₀,?_⟩
  intro rates ε hε hrate hlim k ref V hV hVf Z hZ hZb τ ν
  have hpRate (l : ℕ) : 0 < (rates l : ℝ) := by rw [hrate]; exact pow_pos (hε l) _
  choose J hResolve hJwin using fun l a i => hJ (rates l) (hpRate l) a i
  obtain ⟨S₀,hS₀⟩ := exists_fluxRankWindows rank hr
  obtain ⟨H,hH,hExtract⟩ := exists_physicalFlux_commonExtraction_of_resolvent (B := B) hb₀ L K M h p
    hcap hsize hh (ENNReal.ofReal (p^2)) hρ (fun a t => @hW a t hB)
    rank hr hmiss hblock rates ε hε hrate hlim k ref S₀ hS₀ order coeff clip hClip δ hδ J₀ J h₀
    (fun l m a i => hJwin l a i m) hResolve hZeroMom A hA.ne
    (fun l a i => hMom (rates l) (hpRate l) rank hr a i) V hV hVf Z hZ hZb
  have hEq : H = H₀ := by
    funext a i
    let hf := observeZeroSigns_preserves (b := b) p rank hr
    apply (Lp.compMeasurePreservingₗᵢ ℝ _ hf).injective
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (H a i) hf,
      Lp.coeFn_compMeasurePreserving (H₀ a i) hf,hH a i,hH₀ a i] with z hz hz₀ hj hj₀
    exact hz.trans (hj.trans (hj₀.symm.trans hz₀.symm))
  simpa only [hEq] using hExtract

end LorentzMirror.Homogenization
