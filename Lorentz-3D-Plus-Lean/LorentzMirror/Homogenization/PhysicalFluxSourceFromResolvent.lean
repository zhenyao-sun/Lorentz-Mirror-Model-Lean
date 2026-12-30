import LorentzMirror.Homogenization.PhysicalFluxSourceCommon
import LorentzMirror.Homogenization.PhysicalFluxZeroCurrentData

open MeasureTheory Filter Set
open scoped Classical BigOperators ENNReal NNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B n : ℕ} [NeZero b] [NeZero B]

/-- Joint physical slope and tested flux from the source resolvent
approximation on one fixed original hierarchy. -/
theorem exists_physicalFlux_commonExtraction_of_resolvent
    (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ)
    (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hslope : 0 < h)
    (ρ : ℝ≥0∞) (hρ : ρ ≤ 1/2)
    (hw : ∀ (a : Site (n+3)) (m : ℕ), FullBoxWitnessBound a B b m p L K M h ρ)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (hmiss : ∀ a : State (n+3), ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (hblock : LatticeBlockMeanConclusions (zeroObservedLaw b (n+3) p rank) (shiftZeroObserved (B := B)))
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hrate : ∀ l, (rates l : ℝ) = (ε l)^2)
    (hlim : Tendsto ε atTop (𝓝 0)) (k : Space (n+3)) (ref : Port (n+3))
    (S₀ : ℕ → Finset (State (n+3))) (hS₀ : ∀ q, ∀ᶠ l in atTop, q ∈ S₀ l)
    (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ) (hClip : ∀ l, 0 ≤ clip l)
    (δ : ℕ → ℝ≥0∞) (hδ : Tendsto δ atTop (𝓝 0))
    (J₀ : State (n+3) → Fin (n+3) → Lp ℝ 2 (rootedZeroSignedLaw b (n+3) p))
    (J : (l : ℕ) → State (n+3) → Fin (n+3) → Lp ℝ 2 (rootedSignedLaw b (n+3) p (rates l)))
    (h₀ : ∀ a i, Tendsto (fun l => eLpNorm ((clipIncidenceCurrent (clip l) ∘
      rootedZeroPolynomialAt (B := B) L M K h rank a i (order l) (coeff l)) - (J₀ a i : _ → ℝ))
        2 (rootedZeroSignedLaw b (n+3) p)) atTop (𝓝 0))
    (hJ : ∀ l m a i, eLpNorm ((J l a i : _ → ℝ) - clipIncidenceCurrent (clip m) ∘
      rootedInfinitePolynomialAt (B := B) L M K h rank a i (order m) (coeff m))
        2 (rootedSignedLaw b (n+3) p (rates l)) ≤ δ m)
    (hResolve : ∀ l a i, Tendsto (fun top => (rootedFiniteResolventAt_memLp (B := B)
      (b := b) top L K M h rank hr a i p (rates l)).toLp _) atTop (𝓝 (J l a i)))
    (hD₀ : ∀ a j, (∫⁻ z, ENNReal.ofReal (|zeroGeometryDisplacement (B := B)
      L M K h a j z|^2) ∂(gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p)) < ∞)
    (A : ℝ≥0∞) (hA : A ≠ ∞)
    (hFourth : ∀ l (a : PhysicalDart (n+3)) j,
      (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a j 4 z)
        ∂rootedSignedLaw b (n+3) p (rates l)) ≤ A ∧
      (∫⁻ z, ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := B) L M K h rank a j 4 z)
        ∂rootedSignedLaw b (n+3) p (rates l)) ≤ A)
    (V : Set (Space (n+3))) (hV : MeasurableSet V) (hVf : (volume : Measure (Space (n+3))) V ≠ ⊤)
    (Z : ℕ → RootedSignedSample b (n+3) → ℂ) (hZ : ∀ l, Measurable (Z l)) (hZb : ∀ l z, ‖Z l z‖ ≤ 1) :
    let τ := (volume : Measure (Space (n+3))).restrict V
    let ν := τ.prod (zeroObservedLaw b (n+3) p rank)
    ∃ H₀ : State (n+3) → Fin (n+3) → Lp ℝ 2 (zeroObservedLaw b (n+3) p rank),
      (∀ a i, H₀ a i ∘ observeZeroSigns rank =ᵐ[rootedZeroSignedLaw b (n+3) p] J₀ a i) ∧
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
  intro τ ν
  have hb' : 1 < b := by omega
  have hp l : 0 < (rates l : ℝ) := by rw [hrate]; exact pow_pos (hε l) _
  have hrate' : Tendsto (fun l => (rates l : ℝ)) atTop (𝓝 0) := by
    simpa only [hrate,zero_pow (by decide : (2:ℕ) ≠ 0)] using hlim.pow 2
  obtain ⟨H₀,hPull₀,hcov₀,hApprox₀,U₀,hFin₀,hU₀⟩ :=
    exists_physicalFluxObservedZeroCurrentData (B := B) L M K h p rank hr hb' order coeff clip hClip J₀ h₀
  obtain ⟨H,hPull,hcov,hdiv,hanti,hTransport,U₁,hFin₁,hU₁⟩ :=
    exists_physicalFluxObservedCurrentData (B := B) L K M h p rank hr hb' ref rates hp hrate'
      order coeff clip hClip J δ hδ hJ hResolve
  exact ⟨H₀,hPull₀,exists_physicalFlux_commonSourceExtraction (B := B)
    hb L K M h p hcap hsize hslope ρ hρ hw rank hr hmiss hblock
    rates ε hε hrate hlim k ref S₀ hS₀ order coeff clip hClip δ hδ J₀ J h₀ hJ H₀ H hPull₀ hPull
    hcov hcov₀ hApprox₀ hD₀ A (U₀+U₁) hA (ENNReal.add_ne_top.mpr ⟨hFin₀,hFin₁⟩)
    hFourth (fun a i => (hU₀ a i).trans (le_add_right le_rfl))
    (fun l a i => (hU₁ l a i).2.trans (le_add_left le_rfl)) hdiv hanti hTransport
    V hV hVf Z hZ hZb⟩

end LorentzMirror.Homogenization
