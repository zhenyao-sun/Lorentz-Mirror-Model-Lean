import LorentzMirror.Homogenization.PhysicalFluxSourceCoreHead
import LorentzMirror.Homogenization.PhysicalFluxCommonLimit
import LorentzMirror.Homogenization.PhysicalFluxSourceLeading
import LorentzMirror.Homogenization.PhysicalFluxSourceError
import LorentzMirror.Homogenization.SpatialCommonActualSlope

open MeasureTheory Filter Set
open scoped Classical BigOperators ENNReal NNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B n : ℕ} [NeZero b] [NeZero B]

/-- Tested physical flux on the actually extracted common weak field.
Inputs are original witness, current, and moment facts. -/
theorem exists_physicalFlux_commonSourceExtraction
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
    (H₀ : State (n+3) → Fin (n+3) → Lp ℝ 2 (zeroObservedLaw b (n+3) p rank))
    (H : (l : ℕ) → State (n+3) → Fin (n+3) → Lp ℝ 2 (positiveObservedLaw b (n+3) p (rates l) rank))
    (hPull₀ : ∀ a i, H₀ a i ∘ observeZeroSigns rank =ᵐ[rootedZeroSignedLaw b (n+3) p] J₀ a i)
    (hPull : ∀ l a i, H l a i ∘ observePositiveSigns rank =ᵐ[rootedSignedLaw b (n+3) p (rates l)] J l a i)
    (hcov : ∀ l q a i, ∀ᵐ z ∂positiveObservedLaw b (n+3) p (rates l) rank,
      H l a i (shiftPositiveObserved (B := B) q z) = H l (shiftState (cellOffset B q) a) i z)
    (hcov₀ : ∀ q a i, ∀ᵐ z ∂zeroObservedLaw b (n+3) p rank,
      H₀ a i (shiftZeroObserved (B := B) q z) = H₀ (shiftState (cellOffset B q) a) i z)
    (hApprox₀ : ∀ a i, Tendsto (fun l => eLpNorm ((clipIncidenceCurrent (clip l) ∘
      observedZeroPolynomial (B := B) (b := b) L M K h a i (order l) (coeff l)) -
      (H₀ a i : _ → ℝ)) 2 (zeroObservedLaw b (n+3) p rank)) atTop (𝓝 0))
    (hD₀ : ∀ a j, (∫⁻ z, ENNReal.ofReal (|zeroGeometryDisplacement (B := B)
      L M K h a j z|^2) ∂(gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p)) < ∞)
    (A U : ℝ≥0∞) (hA : A ≠ ∞) (hU : U ≠ ∞)
    (hFourth : ∀ l (a : PhysicalDart (n+3)) j,
      (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a j 4 z)
        ∂rootedSignedLaw b (n+3) p (rates l)) ≤ A ∧
      (∫⁻ z, ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := B) L M K h rank a j 4 z)
        ∂rootedSignedLaw b (n+3) p (rates l)) ≤ A)
    (hU₀ : ∀ a i, eLpNorm (H₀ a i : _ → ℝ) 2 (zeroObservedLaw b (n+3) p rank) ≤ U)
    (hU₁ : ∀ l a i, eLpNorm (H l a i : _ → ℝ) 2 (positiveObservedLaw b (n+3) p (rates l) rank) ≤ U)
    (hdiv : ∀ l, ∀ᵐ z ∂rootedSignedLaw b (n+3) p (rates l),
      ∀ (P : RootedFluxPairing (B := B) L M K h rank z) x i,
        P.network.currentDivergence (P.edgeCurrent (fun a => H l a i (observePositiveSigns rank z))) (.inl x) =
          P.network.displacementIncidence (P.displacement i) (.inl x))
    (hanti : ∀ l, ∀ᵐ z ∂rootedSignedLaw b (n+3) p (rates l), ∀ a a' i,
      rootedFluxDart (B := B) L M K h z (.inl a) →
      rootedInfiniteArrowEnd (B := B) L M K h z (.inl a) = .inl a' →
        H l a i (observePositiveSigns rank z) + H l a' i (observePositiveSigns rank z) = 0)
    (hTransport : ∀ i, Tendsto (fun l => ∫⁻ z, ∑' q : Site (n+3),
      positiveObservedSourceTransport (B := B) L M K h (fun a z => ENNReal.ofReal ((H l a i z)^2)) 0 q z
        ∂positiveObservedLaw b (n+3) p (rates l) rank) atTop (𝓝 0))
    (V : Set (Space (n+3))) (hV : MeasurableSet V) (hVf : (volume : Measure (Space (n+3))) V ≠ ⊤)
    (Z : ℕ → RootedSignedSample b (n+3) → ℂ) (hZ : ∀ l, Measurable (Z l)) (hZb : ∀ l z, ‖Z l z‖ ≤ 1) :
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
  intro τ ν
  have hb' : 1 < b := by omega
  have hd : 2 ≤ n+3 := by omega
  have hε' (l : ℕ) : ε l ≤ 1 := by
    have hsq := (rates l).property.2
    rw [hrate] at hsq
    nlinarith only [hsq,sq_nonneg (ε l-1)]
  have hp l : 0 < (rates l : ℝ) := by rw [hrate]; exact pow_pos (hε l) _
  have hrate' : Tendsto (fun l => (rates l : ℝ)) atTop (𝓝 0) := by
    simpa only [hrate,zero_pow (by decide : (2:ℕ) ≠ 0)] using hlim.pow 2
  obtain ⟨g,Vg,extra,hextra,hsub,hg,hgE,hgP,hg₀⟩ := exists_physicalFluxSourceAffineTests (B := B)
    L M K h p rank hr hb' hmiss rates hp hrate' S₀ hS₀ order coeff clip hClip δ hδ
    J₀ J h₀ hJ H₀ H hPull₀ hPull A hA (fun l a i => (hFourth l (.inl a) i).1)
  obtain ⟨E,S,D,r,m,u,w,z₀,hExtra,hzero,hplus,hr',hm,hu,hz₀,hz,hnull,hweak,huweak,hfield,hslope'⟩ :=
    exists_commonActualSlope (B := B) hb L K M h p hcap hsize hslope rank hr hmiss ρ hρ hw
      extra hextra hsub rates ε hε hrate hlim V hV hVf k ref Z hZ hZb
  refine ⟨r,u,w,z₀,hr',hu,hz₀,hz,hfield,huweak,hslope',?_⟩
  intro φ hφ M₁ M₃ Q hM₁ hM₃ ψ hψ hψdiff hQ C₁ C₂ B₁ B₂ R hB₁ hB₂ hR
    hψLip hessianLip hψBound hessianBound hSupport hψV
  have hR' (x : Space (n+3)) (hx : x ∉ Metric.closedBall 0 R) := hSupport x hx
  choose W Qs hQs hW hQcorner hQC hCard hCardPort hCardCell using fun l =>
    exists_physicalFluxCommonWindow (B := B) (by omega : 0 < n+3) (hε (r l)) (hε' (r l)) hR
  let Cmax := 2 * (Fintype.card (Port (n+3)) : ℝ) * (2*R+5)^(n+3)
  have hCmax : 0 ≤ Cmax := by unfold Cmax; positivity
  have hOut (l : ℕ) (v : NamedCurrentVertex (n+3)) (hv : v ∉ fluxVertexWindow (W l)) :
      ε (r l) • RootedFluxPairing.vertexPosition v ∉ Metric.closedBall 0 R := by
    intro hx
    apply hv
    exact hW l v (by simpa only [Metric.mem_closedBall,dist_zero_right] using hx)
  have hOutCore (l : ℕ) (a : State (n+3)) (ha : a.1 ∉ W l) :
      ε (r l) • rootedDartPosition (.inl a) ∉ Metric.closedBall 0 R :=
    hOut l (.inl a.1) (by simpa only [fluxVertexWindow,Finset.inl_mem_disjSum] using ha)
  have hOutCell (l : ℕ) (a : State (n+3)) (ha : walkCellIndex B a.1 ∉ Qs l) :
      ε (r l) • rootedDartPosition (.inl a) ∉ Metric.closedBall 0 R := by
    intro hx
    exact ha (hQC l a (by simpa only [Metric.mem_closedBall,dist_zero_right] using hx))
  have hOutCorner (l : ℕ) (q : Site (n+3)) (hq : q ∉ Qs l) :
      ε (r l) • realSite (cellOffset B q) ∉ Metric.closedBall 0 R := by
    intro hx
    exact hq (hQcorner l q (by simpa only [Metric.mem_closedBall,dist_zero_right] using hx))
  let Csq := (Fintype.card (WalkCellPort (n+3) B) : ℝ≥0∞) * U^2 + U^2
  have hCsq : Csq ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top hU),ENNReal.pow_ne_top hU⟩
  have hMeas (l : ℕ) (i : Fin (n+3)) (a : State (n+3)) : Measurable (H l a i : _ → ℝ) :=
    (Lp.stronglyMeasurable (H l a i)).measurable
  have hCoreSq (l : ℕ) (i : Fin (n+3)) (a : State (n+3)) :
      (∫⁻ z, ENNReal.ofReal ((H l a i z)^2) ∂positiveObservedLaw b (n+3) p (rates l) rank) ≤ U^2 := by
    rw [lintegral_sq_ofReal_eq_eLpNorm_sq _ _ (hMeas l i a)]
    exact pow_le_pow_left' (hU₁ l a i) _
  have hTermSq (l : ℕ) (i : Fin (n+3)) (a : State (n+3)) :
      (∫⁻ z, positiveObservedTerminalCurrentSq (B := B) L M K h (fun x z => H l x i z) a z
        ∂positiveObservedLaw b (n+3) p (rates l) rank) ≤ Csq :=
    (positiveObservedTerminalCurrentSq_lintegral_le_core (B := B) L M K h p (rates l) (hp l)
      rank hr hb' ref (fun x z => H l x i z) (hMeas l i) (fun q x => hcov l q x i) _ (hCoreSq l i) a).trans
      (le_add_right le_rfl)
  have hCard' (l : ℕ) : ((fluxDartWindow (W l)).card : ℝ≥0∞)*
      (ENNReal.ofReal (ε (r l)))^(n+3) ≤ ENNReal.ofReal Cmax := by
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (hε (r l)).le,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hCard l)
  refine ⟨W,hW,?_⟩
  apply tendsto_rootedTestedTerminalMass_commonField (B := B) L M K h p rank (rates ∘ r) (ε ∘ r) k W φ ψ
    (fun l i a z => H (r l) a i z) (fun i a z => H₀ a i z) (Z ∘ r) (fun l => hZb (r l)) τ w
  · exact Eventually.of_forall fun l => ⟨integrable_rootedTestedTerminalMass_mul (B := B) L M K h p rank
      (rates (r l)) (W l) (ε (r l)) (midpointFourierPayoff k (ε (r l)))
      (fun a => (norm_midpointFourierPayoff k (ε (r l)) a).le) φ (Z (r l)) (hZ (r l)) (hZb (r l)),
      fun i a => (integrable_physicalFluxTestSlots (B := B) L M K h p rank hr hb' (rates (r l)) (hp (r l))
        (midpointFourierPayoff k (ε (r l))) ref (fun a => (norm_midpointFourierPayoff k (ε (r l)) a).le)
        (ε (r l)) (hε (r l)) (fun a z => H (r l) a i z) (hMeas (r l) i) (Z (r l)) (hZ (r l)) (hZb (r l))
        A Csq (lt_top_iff_ne_top.mpr hA) (lt_top_iff_ne_top.mpr hCsq)
        (fun a j => (hFourth (r l) a j).1) (fun a => (hCoreSq (r l) i a).trans (le_add_left le_rfl))
        (hTermSq (r l) i) i a).1,
      fun i j a => (integrable_physicalFluxTestSlots (B := B) L M K h p rank hr hb' (rates (r l)) (hp (r l))
        (midpointFourierPayoff k (ε (r l))) ref (fun a => (norm_midpointFourierPayoff k (ε (r l)) a).le)
        (ε (r l)) (hε (r l)) (fun a z => H (r l) a i z) (hMeas (r l) i) (Z (r l)) (hZ (r l)) (hZb (r l))
        A Csq (lt_top_iff_ne_top.mpr hA) (lt_top_iff_ne_top.mpr hCsq)
        (fun a j => (hFourth (r l) a j).1) (fun a => (hCoreSq (r l) i a).trans (le_add_left le_rfl))
        (hTermSq (r l) i) j a).2⟩
  · exact tendsto_physicalFluxRemainder_zero (B := B) L M K h p rank hr hb' hd (rates ∘ r) (ε ∘ r)
      (fun l => hε (r l)) (fun l => hrate (r l)) (hlim.comp hr'.tendsto_atTop) k ref W φ hφ
      M₁ M₃ Q hM₁ hM₃ ψ hψ hψdiff hQ (fun l v hv => (hR' _ (hOut l v hv)).1)
      (fun l v hv => (hR' _ (hOut l v hv)).2.1) (fun l i v hv j => (hR' _ (hOut l v hv)).2.2 i j)
      (fun l i a z => H (r l) a i z) (fun l => hMeas (r l)) (fun l => hdiv (r l)) (fun l => hanti (r l))
      A Csq (ENNReal.ofReal Cmax) hA hCsq ENNReal.ofReal_ne_top hCard' (fun l => hFourth (r l))
      (fun l i a => (hCoreSq (r l) i a).trans (le_add_left le_rfl)) (fun l => hTermSq (r l))
  · intro i
    exact physicalFluxSourceLeading_tendsto (B := B) D E L M K h p hplus hzero rank hr hb' hmiss
      rates ε hε hrate hlim r m hr' hm hnull V hV hVf k ref i Z hZ hZb
      (fun l a => H l a i) (fun a => H₀ a i) (fun l q a => hcov l q a i) U hU (fun l a => hU₁ l a i)
      A hA (fun l a j => (hFourth l a j).1) _ (hTransport i) (fun _ => le_rfl)
      W Qs (fun x => (ψ i x : ℂ)) C₁ (hψLip i) B₁ Cmax hB₁ hCmax (hψBound i) R
      (fun x hx => by exact_mod_cast (hR' x hx).2.1 i) (fun x hx => by exact_mod_cast hψV i x hx)
      (fun l a ha => by exact_mod_cast (hR' _ (hOutCore l a ha)).2.1 i)
      (fun l a ha => by exact_mod_cast (hR' _ (hOutCell l a ha)).2.1 i) hCardPort
      (fun t => g (i,t)) (fun t => Vg (i,t)) (fun t => hg (i,t)) (fun t l v _ => hExtra (hgE (i,t) l v))
      (fun t => hgP (i,t)) (fun t => hg₀ (i,t)) w hweak
  · intro i j
    exact physicalFluxSourceCoreHead_tendsto (B := B) hb L K M h p hcap hsize hslope ρ hρ hw rank hr hmiss hblock
      (rates ∘ r) (ε ∘ r) (fun l => hε (r l)) (fun l => hrate (r l)) (hlim.comp hr'.tendsto_atTop) k ref i j
      S₀ hS₀ order coeff clip hClip δ hδ (fun a => J₀ a i) (fun l a => J (r l) a i)
      (fun a => h₀ a i) (fun l m a => hJ (r l) m a i) (fun a => H₀ a i) (fun l a => H (r l) a i)
      (fun a => hPull₀ a i) (fun l a => hPull (r l) a i) (fun l q a => hcov (r l) q a i)
      (fun q a => hcov₀ q a i) (fun a => hApprox₀ a i) (fun a => hD₀ a j)
      A U hA hU (fun l a j => (hFourth (r l) a j).1) (fun a => hU₀ a i) (fun l a => hU₁ (r l) a i)
      W Qs (fun x => (fderiv ℝ (ψ i) x (PiLp.single 2 j 1) : ℂ)) C₂ (hessianLip i j) B₂ Cmax hB₂ hCmax
      (hessianBound i j) hCardCell
      (fun l a ha => by exact_mod_cast (hR' _ (hOutCore l a ha)).2.2 i j)
      (fun l a ha => by exact_mod_cast (hR' _ (hOutCell l a ha)).2.2 i j)
      (fun l q hq => by exact_mod_cast (hR' _ (hOutCorner l q hq)).2.2 i j)
      (Z ∘ r) (fun l => hZ (r l)) (fun l => hZb (r l))
  · intro i j
    exact tendsto_rootedTerminalHeadSum_zero (B := B) L M K h p rank hr hb' (rates ∘ r) (ε ∘ r)
      (fun l => hε (r l)) (fun l => hrate (r l)) (hlim.comp hr'.tendsto_atTop) k ref
      (fun l a z => H (r l) a i z) (fun l => hMeas (r l) i) (fun l q a => hcov (r l) q a i)
      j A hA (fun l a => (hFourth (r l) (.inr a) j).1)
      _ ((hTransport i).comp hr'.tendsto_atTop) (fun _ => le_rfl)
      (fun l => W l ×ˢ Finset.univ) B₂ Cmax hB₂ hCmax hCardPort
      (fun l a => (fderiv ℝ (ψ i) (ε (r l) • rootedDartPosition (.inr a)) (PiLp.single 2 j 1) : ℂ))
      (fun l a => hessianBound i j _) (Z ∘ r) (fun l => hZb (r l))

end LorentzMirror.Homogenization
