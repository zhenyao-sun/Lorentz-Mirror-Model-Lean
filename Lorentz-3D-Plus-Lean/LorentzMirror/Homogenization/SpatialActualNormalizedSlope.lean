import LorentzMirror.Homogenization.SpatialNormalizedAnchorSlope
import LorentzMirror.Homogenization.SpatialPhysicalSlopeIntegrable

open Filter MeasureTheory Set
open scoped Classical ENNReal NNReal Topology unitInterval BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B : ℕ} [NeZero b] [NeZero B]

/-- Use one potential choice for the common field at all spatial tests,
directions, and route heights. -/
noncomputable def commonPhysicalPotential {d : ℕ} (L M K h : ℝ) (ref : Port d)
    (v : RootedZeroSignedSample b d) (w : State d → ℂ) : Site d → ℂ :=
  if hv : ∀ C : PhysicalCycle d, C.presentReadout (B := B) L M K h v.1
        (fun a => zeroObservedOutgoing (B := B) L M K h a v) →
        (∑ l ∈ Finset.range C.length, C.sign l * w (C.slot l)) = 0 then
    (actualPotential_exists_of_physicalCycles (B := B) L M K h v w ref hv).choose
  else fun _ => 0

theorem commonPhysicalPotential_incidence {d : ℕ} (L M K h : ℝ) (ref : Port d)
    (v : RootedZeroSignedSample b d) (w : State d → ℂ)
    (hv : ∀ C : PhysicalCycle d, C.presentReadout (B := B) L M K h v.1
      (fun a => zeroObservedOutgoing (B := B) L M K h a v) →
      (∑ l ∈ Finset.range C.length, C.sign l * w (C.slot l)) = 0) :
    let F := commonPhysicalPotential (B := B) L M K h ref v w
    ∀ s t, zeroOutgoing (B := B) L M K h s v →
      observedZeroEndpoint (B := B) L M K h s v = some (.inl t) →
      w s = F t.1 - F s.1 := by
  simpa only [commonPhysicalPotential,dif_pos hv] using
    (actualPotential_exists_of_physicalCycles (B := B) L M K h v w ref hv).choose_spec

set_option maxHeartbeats 1000000 in
/-- Build the physical potential from the actual common field's
closed itineraries, pay for its true anchor increment, and identify
its normalized expectation with the common distributional derivative. -/
theorem spatial_actualNormalizedAnchorSlope {n : ℕ} (hb : 3 ≤ b)
    (L K M : ℕ) (h p : ℝ) (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (hmiss : ∀ a : State (n+3), ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (ρ : ℝ≥0∞) (hρ : ρ ≤ 1/2)
    (witness : ∀ (anchor : Site (n+3)) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h ρ)
    (E : ℕ → Set (RootedZeroSignedSample b (n+3))) (S : ℕ → Finset (State (n+3)))
    (D : ∀ j, DeparturePartition b (n+3) (S j) (Fin j → Bool))
    (hinclude : cappedAnchorWordCylinders (B := B) L M K h ⊆ Set.range E)
    (hflag : ∀ a : State (n+3), ∃ j : ℕ, E j = {z : RootedZeroSignedSample b (n+3) | z.2 a = true})
    (hzero : ∀ j (z : RootedZeroSignedSample b (n+3)) (l : Fin j),
      (D j).zero (B := B) L M K h z l = decide (zeroDepartureView (B := B) L M K h z ∈ E l))
    (hplus : ∀ j (z : RootedSignedSample b (n+3)) (l : Fin j),
      (D j).positive (B := B) L M K h z l =
        decide ((forgetRootedCuts z, fun a => positiveObservedOutgoing (B := B) L M K h a z) ∈ E l))
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2) (hlim : Tendsto ε atTop (𝓝 0))
    (r m : ℕ → ℕ) (hr' : StrictMono r) (hm : StrictMono m)
    (hnull : Tendsto (fun n => (D (m n)).discardedMass (B := B) L M K h rank p (rates (r n)))
      atTop (𝓝 0))
    (V : Set (Space (n+3))) (hV : MeasurableSet V) (hVfin : volume V ≠ ⊤)
    (k : Space (n+3)) (ref : Port (n+3)) (i : Fin (n+3))
    (Z : ℕ → RootedSignedSample b (n+3) → ℂ) (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1)
    (ψ Dψ : Space (n+3) → ℂ) {C : ℝ≥0} (hψ : LipschitzWith C ψ)
    (Mψ MD : ℝ) (hψb : ∀ x, ‖ψ x‖ ≤ Mψ) (hDψ : Measurable Dψ) (hDψb : ∀ x, ‖Dψ x‖ ≤ MD)
    (hderiv : ∀ x, HasDerivAt (fun t : ℝ => ψ (x - t • realSite (Port.displacement (i,true)))) (Dψ x) 0)
    (hs : ∀ x ∉ V, ψ x = 0)
    (hss : ∀ n x, x ∉ V → ψ (x - (ε (r n) * (B : ℝ)) • realSite (Port.displacement (i,true))) = 0) :
    let τ := (volume : Measure (Space (n+3))).restrict V
    let μ₀ := zeroObservedLaw b (n+3) p rank
    let μ := τ.prod μ₀
    let U j := spatialAnchorExpectation (B := B) L M K h rank (rootedSignedLaw b (n+3) p (rates (r j)))
      (midpointFourierPayoff k (ε (r j))) ref (ε (r j) * B) (Z (r j))
    let W a j := normalizedDepartureSlotField (B := B) (D (m j)) L M K h rank p
      (rates (r j)) (ε (r j)) k a (Z (r j))
    ∀ (u : Lp ℂ 2 τ) (w : PhysicalDart (n+3) → Lp ℂ 2 μ),
      (∀ g : Lp ℂ 2 τ, Tendsto (fun j => ∫ x, star (U j x) * g x ∂τ) atTop (𝓝 (inner ℂ u g))) →
      (∀ a (g : Lp ℂ 2 μ), Tendsto (fun j => ∫ v, star (W a j v) * g v ∂μ) atTop (𝓝 (inner ℂ (w a) g))) →
      (∀ a, ‖w a‖ ≤ Real.sqrt (2 * ((B : ℝ)^(n+3) * (4 * ((n+3 : ℕ) : ℝ)) + 1) * τ.real univ)) →
      (∀ᵐ v ∂μ, ∀ C : PhysicalCycle (n+3), C.presentReadout (B := B) L M K h v.2.1
        (fun a => zeroObservedOutgoing (B := B) L M K h a v.2) →
        (∑ l ∈ Finset.range C.length, C.sign l * w (.inl (C.slot l)) v) = 0) →
      let F (v : Space (n+3) × RootedZeroSignedSample b (n+3)) :=
        commonPhysicalPotential (B := B) L M K h ref v.2 (fun a => w (.inl a) v)
      (∀ᵐ v ∂μ, ∀ s t, zeroOutgoing (B := B) L M K h s v.2 →
        observedZeroEndpoint (B := B) L M K h s v.2 = some (.inl t) →
        w (.inl s) v = F v t.1 - F v s.1) ∧
      let Δ v := F v (zeroObservedAnchorSite (B := B) L M K h (Port.displacement (i,true)) v.2) -
        F v (zeroObservedAnchorSite (B := B) L M K h 0 v.2)
      Integrable Δ μ ∧
      (∫ v, ψ v.1 * star (Δ v / (B : ℂ)) ∂μ) = ∫ x, Dψ x * star (u x) ∂τ := by
  intro τ μ₀ μ U W u w hu hw henergy hc F
  let _ : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr hVfin
  have hF : ∀ᵐ v ∂μ, ∀ s t, zeroOutgoing (B := B) L M K h s v.2 →
      observedZeroEndpoint (B := B) L M K h s v.2 = some (.inl t) →
      w (.inl s) v = F v t.1 - F v s.1 := by
    filter_upwards [hc] with v hv
    exact commonPhysicalPotential_incidence (B := B) L M K h ref v.2 (fun a => w (.inl a) v) hv
  have hΔ := spatialActualAnchorDifference_integrable (B := B) hb L K M h p hcap hsize hpos rank hr hmiss ρ hρ
    witness i τ F w _ (Real.sqrt_nonneg _) henergy hF
  refine ⟨hF,hΔ,?_⟩
  exact spatial_normalizedAnchorSlope_eq (B := B) hb L K M h p hcap hsize hpos rank hr hmiss ρ hρ witness
    E S D hinclude hflag hzero hplus rates ε hε hrate hlim r m hr' hm hnull V hV hVfin k ref i Z hZ hZb
    ψ Dψ hψ Mψ MD hψb hDψ hDψb hderiv hs hss u w F hu hw hF hΔ

end LorentzMirror.Homogenization
