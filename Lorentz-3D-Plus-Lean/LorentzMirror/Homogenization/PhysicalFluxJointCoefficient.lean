import LorentzMirror.Homogenization.PhysicalFluxAffineCoreLimit
import LorentzMirror.Homogenization.PhysicalFluxRounding

open MeasureTheory Filter Set
open scoped Classical ENNReal NNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- Include every required physical coefficient cylinder in the
single family chosen before common weak extraction. The family can
contain all coordinates and all base cell ports simultaneously. -/
theorem exists_commonRoundedDepartureFamily {Q : Type*} [Countable Q]
    (L M K h p : ℝ) (rank : State d → ℕ) (rates : ℕ → I)
    (F : Q → ℕ → RootedSignedSample b d → ℝ) (F₀ : Q → RootedZeroSignedSample b d → ℝ)
    (hApprox : ∀ q (ρ : ℝ), 0 < ρ → ∃ C : RealDepartureCylinder b d,
      eLpNorm (F₀ q - C.zeroObserved (B := B) L M K h) 2
        (zeroObservedLaw b d p rank) ≤ ENNReal.ofReal ρ ∧
      ∀ᶠ n in atTop, eLpNorm (F q n - C.positiveObserved (B := B) L M K h) 2
        (positiveObservedLaw b d p (rates n) rank) ≤ ENNReal.ofReal ρ) :
    ∃ (g : Q → ℕ → RootedZeroSignedSample b d → ℤ) (S : Q → ℕ → Finset ℤ)
      (T : Set (Set (RootedZeroSignedSample b d))),
      T.Countable ∧ T ⊆ observedSignCylinders (b := b) (d := d) ∧
      (∀ q j z, g q j z ∈ S q j) ∧ (∀ q j v, {z | g q j z = v} ∈ T) ∧
      (∀ q (j : ℕ), ∀ᶠ n in atTop, eLpNorm (fun z => F q n z - (1/((j:ℝ)+1)) *
        (g q j (forgetRootedCuts z,fun a => positiveObservedOutgoing (B := B) L M K h a z) : ℝ))
        2 (positiveObservedLaw b d p (rates n) rank) ≤ ENNReal.ofReal (2 * (1/((j:ℝ)+1)))) ∧
      (∀ q (j : ℕ), eLpNorm (fun z => F₀ q z - (1/((j:ℝ)+1)) *
        (g q j (zeroDepartureView (B := B) L M K h z) : ℝ)) 2 (zeroObservedLaw b d p rank) ≤
        ENNReal.ofReal (2 * (1/((j:ℝ)+1)))) := by
  let ρ (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  have hρ (j : ℕ) : 0 < ρ j := by unfold ρ; positivity
  choose C hC₀ hC using fun q j => hApprox q (ρ j) (hρ j)
  choose g S E hEc hEs hg hT hP hO using fun q =>
    exists_roundedDepartureFamily (B := B) L M K h p rank rates (F q) (F₀ q) (C q) ρ hρ (hC q) (hC₀ q)
  let T := ⋃ q, E q
  refine ⟨g,S,T,Set.countable_iUnion hEc,?_,hg,?_,hP,hO⟩
  · intro t ht
    obtain ⟨q,hq⟩ := Set.mem_iUnion.mp ht
    exact hEs q hq
  · intro q j v
    exact Set.mem_iUnion.mpr ⟨q,hT q j v⟩

variable {P : ℕ → Finset (State d)}

/-- Evaluate all finite core-port affine limits along the common
field extracted using the joint family. The original test sees the
actual endpoint offset, with the precise volume normalization. -/
theorem physicalFlux_affineCore_ports_tendsto
    (D : ∀ j, DeparturePartition b d (P j) (Fin j → Bool))
    (E : ℕ → Set (RootedZeroSignedSample b d)) (L M K h p : ℝ)
    (hplus : ∀ j (z : RootedSignedSample b d) (l : Fin j),
      (D j).positive (B := B) L M K h z l =
        decide ((forgetRootedCuts z,fun a => positiveObservedOutgoing (B := B) L M K h a z) ∈ E l))
    (hzero : ∀ j (z : RootedZeroSignedSample b d) (l : Fin j),
      (D j).zero (B := B) L M K h z l =
        decide (zeroDepartureView (B := B) L M K h z ∈ E l))
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2) (hlim : Tendsto ε atTop (𝓝 0))
    (r m : ℕ → ℕ) (hr' : StrictMono r) (hm : StrictMono m)
    (hnull : Tendsto (fun n => (D (m n)).discardedMass (B := B) L M K h rank p (rates (r n)))
      atTop (𝓝 0))
    (V : Set (Space d)) (hV : MeasurableSet V) (hVf : (volume : Measure (Space d)) V ≠ ⊤)
    (k : Space d) (ref : Port d) (i : Fin d)
    (Z : ℕ → RootedSignedSample b d → ℂ) (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1)
    (H J : ℕ → State d → RootedSignedSample b d → ℝ)
    (H₀ : State d → RootedZeroSignedSample b d → ℝ)
    (hH : ∀ n a, Measurable (H n a)) (hH₀ : ∀ a, Measurable (H₀ a))
    (hHcov : ∀ n q a, ∀ᵐ z ∂positiveObservedLaw b d p (rates n) rank,
      H n a (shiftPositiveObserved (B := B) q z) = H n (shiftState (cellOffset B q) a) z)
    (hJ : ∀ n a, H n a ∘ observePositiveSigns rank =ᵐ[rootedSignedLaw b d p (rates n)] J n a)
    (Q : ℕ → Finset (Site d)) (ψ : Space d → ℂ) (C : ℝ≥0) (hψ : LipschitzWith C ψ)
    (Mψ : ℝ) (hMψ : 0 ≤ Mψ) (hψb : ∀ x, ‖ψ x‖ ≤ Mψ)
    (R : ℝ) (hR : ∀ x ∉ Metric.closedBall (0 : Space d) R, ψ x = 0)
    (hψV : ∀ x ∉ V, ψ x = 0)
    (hQ : ∀ (n : ℕ) (q : Site d) (t : WalkCellPort d B), q ∉ Q n →
      ψ (ε (r n) • rootedDartPosition (.inl (shiftState (cellOffset B q) (walkCellState 0 t)))) = 0) :
    let μ := (volume.restrict V).prod (zeroObservedLaw b d p rank)
    let F (t : WalkCellPort d B) n := observedAffineCoreCoefficient (B := B) L M K h
      (walkCellState 0 t) i (H n (walkCellState 0 t))
    let F₀ (t : WalkCellPort d B) := zeroObservedAffineCoreCoefficient (B := B) L M K h
      (walkCellState 0 t) i (H₀ (walkCellState 0 t))
    ∀ (U : ℝ), 0 ≤ U →
      (∀ t n, MemLp (F t n) 2 (positiveObservedLaw b d p (rates n) rank)) →
      (∀ t, MemLp (F₀ t) 2 (zeroObservedLaw b d p rank)) →
      (∀ t n, eLpNorm (F t n) 2 (positiveObservedLaw b d p (rates n) rank) ≤ ENNReal.ofReal U) →
      ∀ (g : WalkCellPort d B → ℕ → RootedZeroSignedSample b d → ℤ) (S : WalkCellPort d B → ℕ → Finset ℤ),
      (∀ t j z, g t j z ∈ S t j) → (∀ t j v, v ∈ S t j → {z | g t j z = v} ∈ Set.range E) →
      (∀ t (j : ℕ), ∀ᶠ n in atTop, eLpNorm (fun z => F t n z - (1/((j:ℝ)+1)) *
        (g t j (forgetRootedCuts z,fun a => positiveObservedOutgoing (B := B) L M K h a z) : ℝ))
        2 (positiveObservedLaw b d p (rates n) rank) ≤ ENNReal.ofReal (2 * (1/((j:ℝ)+1)))) →
      (∀ t (j : ℕ), eLpNorm (fun z => F₀ t z - (1/((j:ℝ)+1)) *
        (g t j (zeroDepartureView (B := B) L M K h z) : ℝ)) 2 (zeroObservedLaw b d p rank) ≤
        ENNReal.ofReal (2 * (1/((j:ℝ)+1)))) →
      ∀ (w : PhysicalDart d → Lp ℂ 2 μ),
      (∀ a (g : Lp ℂ 2 μ), Tendsto (fun n => ∫ z,
        star (normalizedDepartureSlotField (B := B) (D (m n)) L M K h rank p
          (rates (r n)) (ε (r n)) k a (Z (r n)) z) * g z ∂μ) atTop (𝓝 (inner ℂ (w a) g))) →
      ∀ t : WalkCellPort d B,
        Tendsto (fun n => ((ε (r n))^d : ℝ) • ∑ q ∈ Q n,
          let a := shiftState (cellOffset B q) (walkCellState 0 t)
          ψ (ε (r n) • rootedDartPosition (.inl a)) *
          star (∫ z, Z (r n) z *
            ((rootedCoreDepartureDisplacement (B := B) L M K h rank a i z + J (r n) a z : ℝ) : ℂ) *
            (rootedGroundedWalkGradient (B := B) L M K h rank (midpointFourierPayoff k (ε (r n)))
              (.inl a) z / (ε (r n) : ℂ)) ∂rootedSignedLaw b d p (rates (r n)))) atTop
          (𝓝 (((((B : ℝ)^d)⁻¹) : ℝ) •
            ∫ z, star (w (.inl (walkCellState 0 t)) z) * (ψ z.1 * star (F₀ t z.2 : ℂ)) ∂μ)) := by
  intro μ F F₀ U hU hFi hFi₀ hFlp g S hg hS hA hA₀ w hw t
  let τ := (volume : Measure (Space d)).restrict V
  let _ : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr hVf
  let a := walkCellState (B := B) 0 t
  let ρ (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  have hρ : Tendsto ρ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he : Tendsto (fun j => 2*ρ j) atTop (𝓝 0) := by simpa only [mul_zero] using hρ.const_mul 2
  have hmF (n : ℕ) : Measurable (F t n) :=
    (measurable_positiveObservedCoreDepartureDisplacement (B := B) L M K h a i).add (hH n a)
  have hmF₀ : Measurable (F₀ t) :=
    ((measurable_zeroCoreDepartureDisplacement (B := B) L M K h a i).comp
      (measurable_fst.prodMk (measurable_zeroObservedOutgoing (B := B) L M K h a))).add (hH₀ a)
  have hl := physicalFlux_commonCoefficientLimit (B := B) D E L M K h hplus hzero rank hr hb
    p rates ε hε hrate r m hr' hm hnull τ k (.inl a) Z hZ hZb (F t) (F₀ t) hmF hmF₀ (hFi t) (hFi₀ t)
    (g t) (S t) (hg t) (hS t) ρ (fun j => 2*ρ j) (fun j => by unfold ρ; positivity) he
    (hA t) (hA₀ t) (w (.inl a)) (hw (.inl a)) ψ hψ.continuous.measurable Mψ hMψ hψb
  have hnorm (n : ℕ) : Real.sqrt (∫ z, ‖(Complex.ofReal ∘ F t n) z‖^2
      ∂positiveObservedLaw b d p (rates n) rank) ≤ U := by
    rw [sqrt_integral_norm_sq_eq_toReal_eLpNorm _ _ (Complex.continuous_ofReal.measurable.comp (hmF n))
      (hFi t n).ofReal]
    rw [eLpNorm_congr_norm_ae (Complex.continuous_ofReal.measurable.comp (hmF n)).aestronglyMeasurable
      (hmF n).aestronglyMeasurable (Eventually.of_forall fun z => Complex.norm_real (F t n z))]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hFlp t n)).trans_eq (ENNReal.toReal_ofReal hU)
  exact physicalFlux_affineCoreSum_tendsto (B := B) L M K h p rank hr hb (rates ∘ r)
    (ε ∘ r) (fun n => hε (r n)) (fun n => hrate (r n)) (hlim.comp hr'.tendsto_atTop)
    k ref a i (Z ∘ r) (fun n => hZ (r n)) (fun n => hZb (r n)) (H ∘ r) (J ∘ r)
    (fun n => hH (r n)) (fun n => hHcov (r n)) (fun n => hJ (r n))
    Q ψ C hψ R hR (fun n q => hQ n q t) V hV hψV U hU _
    (fun n z => (F t (r n) z : ℂ)) (fun _ _ => rfl)
    (fun n => (hFi t (r n)).ofReal) (fun n => hnorm (r n)) hl

end LorentzMirror.Homogenization
