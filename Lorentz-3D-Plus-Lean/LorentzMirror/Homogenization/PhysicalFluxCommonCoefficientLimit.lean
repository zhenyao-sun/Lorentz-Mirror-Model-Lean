import LorentzMirror.Homogenization.PhysicalFluxRounding
import LorentzMirror.Homogenization.PhysicalFluxQuantizedTest
import LorentzMirror.Homogenization.PhysicalFluxWeakCoefficient

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b d B : ℕ} [NeZero b] [NeZero B]
variable {P : ℕ → Type*} [∀ j, Fintype (P j)]

private theorem sqrt_integral_realCoefficientError_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F G : Ω → ℝ) (hF : Measurable F) (hG : Measurable G)
    (hFi : MemLp F 2 μ) (e : ℝ) (he : 0 ≤ e) (herr : eLpNorm (F-G) 2 μ ≤ ENNReal.ofReal e) :
    MemLp G 2 μ ∧ Real.sqrt (∫ z, ‖((F z : ℝ) : ℂ) - (G z : ℂ)‖^2 ∂μ) ≤ e := by
  have hE : MemLp (F-G) 2 μ := lt_of_le_of_lt herr ENNReal.ofReal_lt_top
  have hGi : MemLp G 2 μ := by
    simpa only [sub_sub_cancel] using hFi.sub hE
  let W (z : Ω) : ℂ := ((F z : ℝ) : ℂ) - (G z : ℂ)
  have hw : Measurable W :=
    (Complex.continuous_ofReal.measurable.comp hF).sub (Complex.continuous_ofReal.measurable.comp hG)
  have hWi : MemLp W 2 μ := hFi.ofReal.sub hGi.ofReal
  have heq : eLpNorm W 2 μ = eLpNorm (F-G) 2 μ := by
    apply eLpNorm_congr_norm_ae hw.aestronglyMeasurable (hF.sub hG).aestronglyMeasurable
    exact Eventually.of_forall fun z => by simp [W,← Complex.ofReal_sub]
  refine ⟨hGi,?_⟩
  change Real.sqrt (∫ z, ‖W z‖^2 ∂μ) ≤ _
  rw [sqrt_integral_norm_sq_eq_toReal_eLpNorm μ W hw hWi,heq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top herr).trans_eq (ENNReal.toReal_ofReal he)

/-- The full coefficient passes to the same extracted weak slot
when its actual L² approximation sequence is read by the common
observations. This applies to the displacement plus current rule. -/
theorem physicalFlux_commonCoefficientLimit
    (D : ∀ j, DeparturePartition b d (P j) (Fin j → Bool))
    (E : ℕ → Set (RootedZeroSignedSample b d)) (L M K h : ℝ)
    (hplus : ∀ j (z : RootedSignedSample b d) (l : Fin j),
      (D j).positive (B := B) L M K h z l =
        decide ((forgetRootedCuts z,fun a => positiveObservedOutgoing (B := B) L M K h a z) ∈ E l))
    (hzero : ∀ j (z : RootedZeroSignedSample b d) (l : Fin j),
      (D j).zero (B := B) L M K h z l =
        decide (zeroDepartureView (B := B) L M K h z ∈ E l))
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2) (r m : ℕ → ℕ) (hr' : StrictMono r) (hm : StrictMono m)
    (hnull : Tendsto (fun n => (D (m n)).discardedMass (B := B) L M K h rank p (rates (r n)))
      atTop (𝓝 0))
    (τ : Measure (Space d)) [IsFiniteMeasure τ] (k : Space d) (a : PhysicalDart d)
    (Z : ℕ → RootedSignedSample b d → ℂ) (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1)
    (F : ℕ → RootedSignedSample b d → ℝ) (F₀ : RootedZeroSignedSample b d → ℝ)
    (hF : ∀ n, Measurable (F n)) (hF₀ : Measurable F₀)
    (hFi : ∀ n, MemLp (F n) 2 (positiveObservedLaw b d p (rates n) rank))
    (hFi₀ : MemLp F₀ 2 (zeroObservedLaw b d p rank))
    (g : ℕ → RootedZeroSignedSample b d → ℤ) (L₀ : ℕ → Finset ℤ)
    (hg : ∀ j z, g j z ∈ L₀ j) (hE : ∀ j v, v ∈ L₀ j → {z | g j z = v} ∈ Set.range E)
    (η e : ℕ → ℝ) (he₀ : ∀ j, 0 ≤ e j) (he : Tendsto e atTop (𝓝 0))
    (hApprox : ∀ j, ∀ᶠ n in atTop,
      eLpNorm (fun z => F n z - η j *
        (g j (forgetRootedCuts z,fun t => positiveObservedOutgoing (B := B) L M K h t z) : ℝ))
        2 (positiveObservedLaw b d p (rates n) rank) ≤ ENNReal.ofReal (e j))
    (hApprox₀ : ∀ j, eLpNorm (fun z => F₀ z - η j * (g j (zeroDepartureView (B := B) L M K h z) : ℝ))
        2 (zeroObservedLaw b d p rank) ≤ ENNReal.ofReal (e j)) :
    let ν := zeroObservedLaw b d p rank
    let W n := normalizedDepartureSlotField (B := B) (D (m n)) L M K h rank p
      (rates (r n)) (ε (r n)) k a (Z (r n))
    ∀ (w : Lp ℂ 2 (τ.prod ν)),
      (∀ t : Lp ℂ 2 (τ.prod ν), Tendsto (fun n => ∫ z, star (W n z) * t z ∂τ.prod ν)
        atTop (𝓝 (inner ℂ w t))) →
      ∀ (ψ : Space d → ℂ), Measurable ψ →
        ∀ Mψ : ℝ, 0 ≤ Mψ → (∀ x, ‖ψ x‖ ≤ Mψ) →
      Tendsto (fun n => fluxObservedSpatialPairing (B := B) L M K h rank p (rates (r n))
        (ε (r n)) k a (Z (r n)) (fun z => (F (r n) z : ℂ)) τ ψ) atTop
        (𝓝 (∫ z, star (w z) * (ψ z.1 * star (F₀ z.2 : ℂ)) ∂τ.prod ν)) := by
  intro ν W w hw ψ hψ Mψ hMψ hψb
  let μp (n : ℕ) := positiveObservedLaw b d p (rates (r n)) rank
  apply fluxObservedSpatialPairing_tendsto_of_L2_approximations (B := B) L M K h rank hr hb p
    (rates ∘ r) (ε ∘ r) (fun n => hε (r n)) (fun n => hrate (r n)) k a (Z ∘ r)
    (fun n => hZ (r n)) (fun n => hZb (r n)) (fun n z => (F (r n) z : ℂ))
    (fun n => Complex.continuous_ofReal.measurable.comp (hF (r n)))
    (fun n => (hFi (r n)).ofReal) (fun z => (F₀ z : ℂ))
    (Complex.continuous_ofReal.measurable.comp hF₀) hFi₀.ofReal τ ψ hψ Mψ hMψ hψb w
  intro δ hδ
  obtain ⟨j,hj⟩ := (he.eventually_lt_const hδ).exists
  let G (z : RootedSignedSample b d) := η j *
    (g j (forgetRootedCuts z,fun t => positiveObservedOutgoing (B := B) L M K h t z) : ℝ)
  let G₀ (z : RootedZeroSignedSample b d) := η j * (g j (zeroDepartureView (B := B) L M K h z) : ℝ)
  obtain ⟨u,c,hc,hcb⟩ := exists_coarse_cylinder_coefficient (g j) (L₀ j) (hg j) E (hE j) (η j)
  have hGc (z : RootedSignedSample b d) : (G z : ℂ) = c ((D u).positive (B := B) L M K h z) := by
    rw [show (D u).positive (B := B) L M K h z = (fun t : Fin u => decide
      ((forgetRootedCuts z,fun a => positiveObservedOutgoing (B := B) L M K h a z) ∈ E t))
      from funext (hplus u z)]
    exact (hc _).symm
  have hG₀c (z : RootedZeroSignedSample b d) : (G₀ z : ℂ) = c ((D u).zero (B := B) L M K h z) := by
    rw [show (D u).zero (B := B) L M K h z = (fun t : Fin u => decide
      (zeroDepartureView (B := B) L M K h z ∈ E t)) from funext (hzero u z)]
    exact (hc _).symm
  have hmG : Measurable G := by
    have h := (measurable_of_countable c).comp ((D u).measurable_positive (B := B) L M K h)
    simp only [Function.comp_def,← hGc] at h
    exact Complex.continuous_re.measurable.comp h
  have hmG₀ : Measurable G₀ := by
    have h := (measurable_of_countable c).comp ((D u).measurable_zero (B := B) L M K h)
    simp only [Function.comp_def,← hG₀c] at h
    exact Complex.continuous_re.measurable.comp h
  have hbG (z : RootedSignedSample b d) : ‖G z‖ ≤ ∑ t ∈ L₀ j, |η j * (t : ℝ)| := by
    rw [← Complex.norm_real,hGc]
    exact hcb _
  have hGcLp (n : ℕ) : MemLp G 2 (μp n) := by
    let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
    let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
    let _ : IsProbabilityMeasure (rootedSignedLaw b d p (rates (r n))) := by
      unfold rootedSignedLaw; infer_instance
    let _ : IsProbabilityMeasure (μp n) := ⟨by
      have hh := observePositiveSigns_preserves (b := b) p (rates (r n)) rank
      change (positiveObservedLaw b d p (rates (r n)) rank) Set.univ = 1
      rw [← hh.map_eq,Measure.map_apply hh.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
    exact MemLp.of_bound hmG.aestronglyMeasurable _ (Eventually.of_forall hbG)
  have hA₀ := sqrt_integral_realCoefficientError_le ν F₀ G₀ hF₀ hmG₀ hFi₀ (e j) (he₀ j) (hApprox₀ j)
  refine ⟨(fun _ z => (G z : ℂ)),(fun z => (G₀ z : ℂ)),(fun _ => Complex.continuous_ofReal.measurable.comp hmG),
    (fun n => (hGcLp n).ofReal),Complex.continuous_ofReal.measurable.comp hmG₀,hA₀.1.ofReal,?_,hA₀.2.trans hj.le,?_⟩
  · filter_upwards [(hr'.tendsto_atTop.eventually (hApprox j))] with n hn
    exact (sqrt_integral_realCoefficientError_le (μp n) (F (r n)) G (hF (r n)) hmG
      (hFi (r n)) (e j) (he₀ j) hn).2.trans hj.le
  · exact flux_quantizedSlot_tested_tendsto (B := B) D E L M K h hplus hzero rank hr hb p rates ε hε hrate
      r m hm hnull τ k a Z hZ hZb (g j) (L₀ j) (hg j) (hE j) (η j) w hw ψ hψ Mψ hψb

end LorentzMirror.Homogenization
